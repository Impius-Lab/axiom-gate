#![forbid(unsafe_code)]

//! Bare-Metal Safe-Rust Native Backend (`TargetTriple::NativeCdylib` & `TargetTriple::NativeBin`).
//!
//! Translates post-Perceus `WireModule` ASTs into standalone `#![forbid(unsafe_code)]` Rust 2021
//! source with `#[repr(C)]` structs and `pub extern "C" fn` entrypoints, invokes `rustc -C opt-level=3`
//! inside an isolated temporary directory, and emits C99 `.h` headers plus Python `ctypes` wrappers.

use crate::error::MlirError;
use crate::passes::wire_to_axiom::{
    is_builtin_intrinsic, is_extern_import_body, is_slice_type, is_wasm_mem_intrinsic,
    module_uses_multi_slices, module_uses_v70_collections, split_wasm_import_symbol,
};
use crate::targets::native_v70_runtime::{
    emit_v70_c_header_decls, emit_v70_ctypes_bindings, emit_v70_runtime_rust, insert_v70_exports,
};
use axiom_codec::v70::{
    is_cap_type, is_str_type, is_vec_type, parse_vec_type, strip_mut_and_region,
};
use axiom_codec::wire::ast::{split_generic_header, WireDecl, WireExpr, WireFunc, WireModule};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT_TEMP_ID: AtomicU64 = AtomicU64::new(1);

struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Platform shared-library extension (`"dll"`, `"so"`, or `"dylib"`).
pub fn native_cdylib_extension() -> &'static str {
    if cfg!(target_os = "windows") {
        "dll"
    } else if cfg!(target_os = "macos") {
        "dylib"
    } else {
        "so"
    }
}

/// Platform executable extension (`"exe"` on Windows, `""` on Unix).
pub fn native_bin_extension() -> &'static str {
    if cfg!(target_os = "windows") {
        "exe"
    } else {
        ""
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum NativeType {
    Unit,
    Bool,
    U8,
    U16,
    U32,
    U64,
    I8,
    I16,
    I32,
    I64,
    F32,
    F64,
    Struct(String),
}

impl NativeType {
    fn parse(raw: &str, type_defs: &BTreeMap<String, Vec<(String, String)>>) -> Self {
        if is_slice_type(raw) || is_vec_type(raw) || is_str_type(raw) || is_cap_type(raw) {
            return Self::U64;
        }
        let clean = strip_mut_and_region(raw)
            .trim_start_matches('&')
            .trim();
        match clean {
            "unit" | "()" => Self::Unit,
            "bool" => Self::Bool,
            "u8" => Self::U8,
            "u16" => Self::U16,
            "u32" => Self::U32,
            "u64" | "index" => Self::U64,
            "i8" => Self::I8,
            "i16" => Self::I16,
            "i32" => Self::I32,
            "i64" => Self::I64,
            "f32" => Self::F32,
            "f64" => Self::F64,
            other => {
                if type_defs.contains_key(other) {
                    Self::Struct(other.to_string())
                } else {
                    Self::I64
                }
            }
        }
    }

    fn is_int(&self) -> bool {
        matches!(
            self,
            Self::U8
                | Self::U16
                | Self::U32
                | Self::U64
                | Self::I8
                | Self::I16
                | Self::I32
                | Self::I64
        )
    }

    fn is_unsigned(&self) -> bool {
        matches!(self, Self::U8 | Self::U16 | Self::U32 | Self::U64)
    }

    fn is_signed(&self) -> bool {
        matches!(self, Self::I8 | Self::I16 | Self::I32 | Self::I64)
    }

    fn is_float(&self) -> bool {
        matches!(self, Self::F32 | Self::F64)
    }

    fn bitwidth(&self) -> u32 {
        match self {
            Self::Unit => 0,
            Self::Bool => 1,
            Self::U8 | Self::I8 => 8,
            Self::U16 | Self::I16 => 16,
            Self::U32 | Self::I32 | Self::F32 => 32,
            Self::U64 | Self::I64 | Self::F64 | Self::Struct(_) => 64,
        }
    }

    fn from_width(unsigned: bool, width: u32) -> Self {
        match (unsigned, width) {
            (true, 0..=8) => Self::U8,
            (true, 9..=16) => Self::U16,
            (true, 17..=32) => Self::U32,
            (true, _) => Self::U64,
            (false, 0..=8) => Self::I8,
            (false, 9..=16) => Self::I16,
            (false, 17..=32) => Self::I32,
            (false, _) => Self::I64,
        }
    }

    fn rust_type(&self) -> String {
        match self {
            Self::Unit => "()".to_string(),
            Self::Bool => "bool".to_string(),
            Self::U8 => "u8".to_string(),
            Self::U16 => "u16".to_string(),
            Self::U32 => "u32".to_string(),
            Self::U64 => "u64".to_string(),
            Self::I8 => "i8".to_string(),
            Self::I16 => "i16".to_string(),
            Self::I32 => "i32".to_string(),
            Self::I64 => "i64".to_string(),
            Self::F32 => "f32".to_string(),
            Self::F64 => "f64".to_string(),
            Self::Struct(s) => sanitize_rust_type_ident(s),
        }
    }

    fn c_type(&self) -> String {
        match self {
            Self::Unit => "void".to_string(),
            Self::Bool => "bool".to_string(),
            Self::U8 => "uint8_t".to_string(),
            Self::U16 => "uint16_t".to_string(),
            Self::U32 => "uint32_t".to_string(),
            Self::U64 => "uint64_t".to_string(),
            Self::I8 => "int8_t".to_string(),
            Self::I16 => "int16_t".to_string(),
            Self::I32 => "int32_t".to_string(),
            Self::I64 => "int64_t".to_string(),
            Self::F32 => "float".to_string(),
            Self::F64 => "double".to_string(),
            Self::Struct(s) => sanitize_c_ident(s),
        }
    }

    fn ctypes_type(&self) -> String {
        match self {
            Self::Unit => "None".to_string(),
            Self::Bool => "ctypes.c_bool".to_string(),
            Self::U8 => "ctypes.c_uint8".to_string(),
            Self::U16 => "ctypes.c_uint16".to_string(),
            Self::U32 => "ctypes.c_uint32".to_string(),
            Self::U64 => "ctypes.c_uint64".to_string(),
            Self::I8 => "ctypes.c_int8".to_string(),
            Self::I16 => "ctypes.c_int16".to_string(),
            Self::I32 => "ctypes.c_int32".to_string(),
            Self::I64 => "ctypes.c_int64".to_string(),
            Self::F32 => "ctypes.c_float".to_string(),
            Self::F64 => "ctypes.c_double".to_string(),
            Self::Struct(s) => sanitize_py_ident(s),
        }
    }

    fn default_rust_expr(&self) -> String {
        match self {
            Self::Unit => "()".to_string(),
            Self::Bool => "false".to_string(),
            Self::U8 => "0u8".to_string(),
            Self::U16 => "0u16".to_string(),
            Self::U32 => "0u32".to_string(),
            Self::U64 => "0u64".to_string(),
            Self::I8 => "0i8".to_string(),
            Self::I16 => "0i16".to_string(),
            Self::I32 => "0i32".to_string(),
            Self::I64 => "0i64".to_string(),
            Self::F32 => "0.0_f32".to_string(),
            Self::F64 => "0.0_f64".to_string(),
            Self::Struct(s) => format!("_ax_zero_{}()", sanitize_rust_type_ident(s)),
        }
    }
}

fn is_rust_keyword(s: &str) -> bool {
    matches!(
        s,
        "as" | "break"
            | "const"
            | "continue"
            | "crate"
            | "else"
            | "enum"
            | "extern"
            | "false"
            | "fn"
            | "for"
            | "if"
            | "impl"
            | "in"
            | "let"
            | "loop"
            | "match"
            | "mod"
            | "move"
            | "mut"
            | "pub"
            | "ref"
            | "return"
            | "self"
            | "Self"
            | "static"
            | "struct"
            | "super"
            | "trait"
            | "true"
            | "type"
            | "use"
            | "where"
            | "while"
            | "async"
            | "await"
            | "dyn"
            | "abstract"
            | "become"
            | "box"
            | "do"
            | "final"
            | "macro"
            | "override"
            | "priv"
            | "typeof"
            | "unsized"
            | "virtual"
            | "yield"
            | "try"
            | "gen"
            | "main"
    )
}

fn sanitize_ident_chars(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len().max(1));
    for (idx, ch) in raw.chars().enumerate() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            if idx == 0 && ch.is_ascii_digit() {
                out.push('_');
            }
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() {
        "_ax_ident".to_string()
    } else {
        out
    }
}

fn sanitize_rust_fn_ident(name: &str) -> String {
    let clean = sanitize_ident_chars(name);
    if is_rust_keyword(&clean) {
        format!("_ax_export_{clean}")
    } else {
        clean
    }
}

fn sanitize_rust_field_ident(name: &str) -> String {
    let clean = sanitize_ident_chars(name);
    if matches!(clean.as_str(), "self" | "Self" | "super" | "crate") {
        format!("_f_{clean}")
    } else if is_rust_keyword(&clean) {
        format!("r#{clean}")
    } else {
        clean
    }
}

fn sanitize_rust_type_ident(name: &str) -> String {
    let clean = sanitize_ident_chars(name);
    if is_rust_keyword(&clean) {
        format!("AxType_{clean}")
    } else {
        clean
    }
}

fn sanitize_c_ident(name: &str) -> String {
    let clean = sanitize_ident_chars(name);
    if matches!(
        clean.as_str(),
        "auto"
            | "break"
            | "case"
            | "char"
            | "const"
            | "continue"
            | "default"
            | "do"
            | "double"
            | "else"
            | "enum"
            | "extern"
            | "float"
            | "for"
            | "goto"
            | "if"
            | "inline"
            | "int"
            | "long"
            | "register"
            | "restrict"
            | "return"
            | "short"
            | "signed"
            | "sizeof"
            | "static"
            | "struct"
            | "switch"
            | "typedef"
            | "union"
            | "unsigned"
            | "void"
            | "volatile"
            | "while"
            | "bool"
    ) {
        format!("ax_{clean}")
    } else {
        clean
    }
}

fn sanitize_py_ident(name: &str) -> String {
    let clean = sanitize_ident_chars(name);
    if matches!(
        clean.as_str(),
        "False"
            | "None"
            | "True"
            | "and"
            | "as"
            | "assert"
            | "async"
            | "await"
            | "break"
            | "class"
            | "continue"
            | "def"
            | "del"
            | "elif"
            | "else"
            | "except"
            | "finally"
            | "for"
            | "from"
            | "global"
            | "if"
            | "import"
            | "in"
            | "is"
            | "lambda"
            | "nonlocal"
            | "not"
            | "or"
            | "pass"
            | "raise"
            | "return"
            | "try"
            | "while"
            | "with"
            | "yield"
    ) {
        format!("ax_{clean}")
    } else {
        clean
    }
}

#[derive(Clone)]
struct LoweredExpr {
    code: String,
    ty: NativeType,
    is_int_lit: bool,
}

struct ModuleCtx {
    type_defs: BTreeMap<String, Vec<(String, NativeType)>>,
    raw_type_defs: BTreeMap<String, Vec<(String, String)>>,
    func_sigs: HashMap<String, (Vec<NativeType>, NativeType)>,
    func_ret_vec_elem: HashMap<String, Option<NativeType>>,
    struct_vec_elems: BTreeSet<String>,
    defined_local_funcs: HashSet<String>,
}

struct LinkedModuleInfo {
    rust_mod_ident: String,
    defined_funcs: HashMap<String, (String, Vec<NativeType>, NativeType)>,
}

struct FuncEmitState<'a> {
    ctx: &'a ModuleCtx,
    linked_modules: Option<&'a HashMap<String, LinkedModuleInfo>>,
    in_submodule: bool,
    has_slice_ctx: bool,
    uses_v70: bool,
    vec_elem_by_ident: HashMap<String, NativeType>,
    ret_ty: NativeType,
    default_lit_int_ty: NativeType,
    next_var_id: u32,
}

impl<'a> FuncEmitState<'a> {
    fn alloc_id(&mut self) -> u32 {
        let id = self.next_var_id;
        self.next_var_id += 1;
        id
    }
}

fn format_exact_f64_rust_lit(bits: u64) -> String {
    let val = f64::from_bits(bits);
    if val.is_finite() && !(val == 0.0 && val.is_sign_negative()) {
        let s = format!("{val:?}");
        if s.parse::<f64>().map(f64::to_bits) == Ok(bits) {
            return if val.is_sign_negative() {
                format!("({s}_f64)")
            } else {
                format!("{s}_f64")
            };
        }
    }
    format!("f64::from_bits(0x{bits:016X}u64)")
}

fn format_exact_f32_rust_lit(bits: u32) -> String {
    let val = f32::from_bits(bits);
    if val.is_finite() && !(val == 0.0 && val.is_sign_negative()) {
        let s = format!("{val:?}");
        if s.parse::<f32>().map(f32::to_bits) == Ok(bits) {
            return if val.is_sign_negative() {
                format!("({s}_f32)")
            } else {
                format!("{s}_f32")
            };
        }
    }
    format!("f32::from_bits(0x{bits:08X}u32)")
}

fn is_float_lit_wire_expr(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::ConstF64(_) => true,
        WireExpr::Unary(op, inner) if op == "-" => is_float_lit_wire_expr(inner),
        WireExpr::Block(items) => items.last().is_some_and(is_float_lit_wire_expr),
        _ => false,
    }
}

fn coerce_expr(code: &str, actual: &NativeType, target: &NativeType) -> String {
    if actual == target {
        return code.to_string();
    }
    match (actual, target) {
        (_, NativeType::Unit) => format!("{{ let _ = {code}; }}"),
        (NativeType::Unit, t) => t.default_rust_expr(),
        (a, NativeType::Bool) if a.is_int() => format!("(({code}) != 0)"),
        (a, NativeType::Bool) if a.is_float() => {
            let zero = a.default_rust_expr();
            format!("(({code}) != {zero})")
        }
        (NativeType::Bool, t) if t.is_int() => {
            let tr = t.rust_type();
            format!("(if {code} {{ 1 as {tr} }} else {{ 0 as {tr} }})")
        }
        (NativeType::Bool, NativeType::F64) => {
            format!("(if {code} {{ 1.0_f64 }} else {{ 0.0_f64 }})")
        }
        (NativeType::Bool, NativeType::F32) => {
            format!("(if {code} {{ 1.0_f32 }} else {{ 0.0_f32 }})")
        }
        (a, t) if (a.is_int() || a.is_float()) && (t.is_int() || t.is_float()) => {
            let tr = t.rust_type();
            format!("(({code}) as {tr})")
        }
        _ => code.to_string(),
    }
}

fn unify_types(
    lhs: &LoweredExpr,
    rhs: &LoweredExpr,
    hint: Option<&NativeType>,
) -> NativeType {
    if lhs.ty == NativeType::F64 || rhs.ty == NativeType::F64 {
        return NativeType::F64;
    }
    if lhs.ty == NativeType::F32 || rhs.ty == NativeType::F32 {
        return NativeType::F32;
    }
    if lhs.is_int_lit && !rhs.is_int_lit && rhs.ty.is_int() {
        return rhs.ty.clone();
    }
    if rhs.is_int_lit && !lhs.is_int_lit && lhs.ty.is_int() {
        return lhs.ty.clone();
    }
    if lhs.is_int_lit && rhs.is_int_lit {
        if let Some(h) = hint {
            if h.is_int() {
                return h.clone();
            }
        }
    }
    if lhs.ty.is_int() && rhs.ty.is_int() {
        let w = lhs.ty.bitwidth().max(rhs.ty.bitwidth());
        let unsigned = lhs.ty.is_unsigned() || rhs.ty.is_unsigned();
        return NativeType::from_width(unsigned, w);
    }
    if lhs.ty == rhs.ty {
        return lhs.ty.clone();
    }
    lhs.ty.clone()
}

fn expr_uses_wasm_mem(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::Call(callee, args) => {
            is_wasm_mem_intrinsic(callee) || args.iter().any(expr_uses_wasm_mem)
        }
        WireExpr::Let(a, b) | WireExpr::LetMut(a, b) | WireExpr::AssignMut(_, a, b) => {
            expr_uses_wasm_mem(a) || expr_uses_wasm_mem(b)
        }
        WireExpr::Gamma(c, t, e) => {
            expr_uses_wasm_mem(c) || expr_uses_wasm_mem(t) || expr_uses_wasm_mem(e)
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => expr_uses_wasm_mem(l) || expr_uses_wasm_mem(r),
        WireExpr::Unary(_, inner)
        | WireExpr::Ret(inner)
        | WireExpr::FieldAccess(inner, _)
        | WireExpr::RegionScope(_, inner) => expr_uses_wasm_mem(inner),
        WireExpr::Block(items)
        | WireExpr::Reuse(_, _, items)
        | WireExpr::RegionAlloc(_, _, items) => items.iter().any(expr_uses_wasm_mem),
        WireExpr::DialectOp { args, .. } => args.iter().any(expr_uses_wasm_mem),
        _ => false,
    }
}

/// Returns `true` when `module` references any built-in linear-memory word or byte intrinsic.
pub fn module_uses_linear_mem(module: &WireModule) -> bool {
    module.decls.iter().any(|d| match d {
        WireDecl::Func(f) => {
            is_wasm_mem_intrinsic(&f.name)
                || (!is_extern_import_body(&f.body) && expr_uses_wasm_mem(&f.body))
                || f.requires.iter().any(expr_uses_wasm_mem)
                || f.ensures.iter().any(expr_uses_wasm_mem)
        }
        _ => false,
    })
}

fn emit_typed_call_expr(
    callee_expr_path: &str,
    args: &[WireExpr],
    param_tys: &[NativeType],
    ret_ty: NativeType,
    scope: &mut Vec<(String, NativeType)>,
    state: &mut FuncEmitState<'_>,
) -> Result<LoweredExpr, MlirError> {
    let mut block_prefix = String::new();
    let mut call_args = Vec::new();
    if state.has_slice_ctx {
        call_args.push("_ax_slices".to_string());
    }
    for (i, arg_e) in args.iter().enumerate() {
        let expected = param_tys.get(i);
        let lowered = emit_rust_expr(arg_e, scope, state, expected)?;
        if let Some(p_ty) = expected {
            if *p_ty == NativeType::Unit {
                write!(block_prefix, "let _ = {}; ", lowered.code).unwrap();
            } else {
                let arg_id = state.alloc_id();
                let arg_tmp = format!("_ax_ca{arg_id}");
                let coerced = coerce_expr(&lowered.code, &lowered.ty, p_ty);
                write!(
                    block_prefix,
                    "let {arg_tmp}: {} = {coerced}; ",
                    p_ty.rust_type()
                )
                .unwrap();
                call_args.push(arg_tmp);
            }
        } else {
            write!(block_prefix, "let _ = {}; ", lowered.code).unwrap();
        }
    }
    let call_str = format!("{callee_expr_path}({})", call_args.join(", "));
    let code = if block_prefix.is_empty() {
        call_str
    } else {
        format!("{{ {block_prefix}{call_str} }}")
    };
    Ok(LoweredExpr {
        code,
        ty: ret_ty,
        is_int_lit: false,
    })
}

fn infer_expr_vec_elem(
    expr: &WireExpr,
    scope: &[(String, NativeType)],
    state: &FuncEmitState<'_>,
) -> Option<NativeType> {
    match expr {
        WireExpr::Var(idx) | WireExpr::Dup(idx) => {
            let i = *idx as usize;
            let (ident, _) = scope.get(scope.len().checked_sub(1 + i)?)?;
            state.vec_elem_by_ident.get(ident).cloned()
        }
        WireExpr::Call(callee, _) => {
            let (base, targs) = split_generic_header(callee);
            if base == "vec_new" {
                let elem_str = targs.first().map(String::as_str).unwrap_or("u64");
                return Some(NativeType::parse(elem_str, &state.ctx.raw_type_defs));
            }
            state.ctx.func_ret_vec_elem.get(callee).cloned().flatten()
        }
        WireExpr::Block(items) => items
            .last()
            .and_then(|e| infer_expr_vec_elem(e, scope, state)),
        WireExpr::Gamma(_, t, e) => {
            infer_expr_vec_elem(t, scope, state).or_else(|| infer_expr_vec_elem(e, scope, state))
        }
        WireExpr::Ret(inner) | WireExpr::RegionScope(_, inner) => {
            infer_expr_vec_elem(inner, scope, state)
        }
        _ => None,
    }
}

fn emit_pack_elem_to_u64(val_expr: &str, elem_ty: &NativeType, mem_prefix: &str) -> String {
    match elem_ty {
        NativeType::U64 => format!("({val_expr})"),
        NativeType::U8 => format!("(({val_expr}) as u64 & 0xFFu64)"),
        NativeType::U16 | NativeType::U32 => format!("(({val_expr}) as u64)"),
        NativeType::I8 | NativeType::I16 | NativeType::I32 | NativeType::I64 => {
            format!("(({val_expr}) as i64 as u64)")
        }
        NativeType::Bool => format!("(if ({val_expr}) {{ 1u64 }} else {{ 0u64 }})"),
        NativeType::F32 => format!("(({val_expr}).to_bits() as u64)"),
        NativeType::F64 => format!("({val_expr}).to_bits()"),
        NativeType::Struct(s) => {
            let rs_s = sanitize_rust_type_ident(s);
            format!("{mem_prefix}__axiom_spool_push_{rs_s}({val_expr})")
        }
        NativeType::Unit => "0u64".to_string(),
    }
}

fn emit_unpack_u64_to_elem(bits_expr: &str, elem_ty: &NativeType, mem_prefix: &str) -> String {
    match elem_ty {
        NativeType::U64 => format!("({bits_expr})"),
        NativeType::U8 => format!("((({bits_expr}) & 0xFFu64) as u8)"),
        NativeType::U16 => format!("(({bits_expr}) as u16)"),
        NativeType::U32 => format!("(({bits_expr}) as u32)"),
        NativeType::I8 => format!("(({bits_expr}) as i8)"),
        NativeType::I16 => format!("(({bits_expr}) as i16)"),
        NativeType::I32 => format!("(({bits_expr}) as i32)"),
        NativeType::I64 => format!("(({bits_expr}) as i64)"),
        NativeType::Bool => format!("(({bits_expr}) != 0u64)"),
        NativeType::F32 => format!("f32::from_bits(({bits_expr}) as u32)"),
        NativeType::F64 => format!("f64::from_bits({bits_expr})"),
        NativeType::Struct(s) => {
            let rs_s = sanitize_rust_type_ident(s);
            format!("{mem_prefix}__axiom_spool_get_{rs_s}({bits_expr})")
        }
        NativeType::Unit => "()".to_string(),
    }
}

fn find_option_typedef(
    elem_ty_name: &str,
    ctx: &ModuleCtx,
) -> Option<(String, Vec<(String, NativeType)>)> {
    let cand = format!("Option__inst__{elem_ty_name}");
    if let Some(fields) = ctx.type_defs.get(&cand) {
        return Some((cand, fields.clone()));
    }
    if let Some(fields) = ctx.type_defs.get("Option") {
        return Some(("Option".to_string(), fields.clone()));
    }
    ctx.type_defs
        .iter()
        .find(|(k, _)| k.starts_with("Option__inst__") && k.ends_with(elem_ty_name))
        .map(|(k, v)| (k.clone(), v.clone()))
}

fn find_result_typedef(
    ok_ty_name: &str,
    err_ty_name: &str,
    ctx: &ModuleCtx,
) -> Option<(String, Vec<(String, NativeType)>)> {
    let cand = format!("Result__inst__{ok_ty_name}__{err_ty_name}");
    if let Some(fields) = ctx.type_defs.get(&cand) {
        return Some((cand, fields.clone()));
    }
    if let Some(fields) = ctx.type_defs.get("Result") {
        return Some(("Result".to_string(), fields.clone()));
    }
    ctx.type_defs
        .iter()
        .find(|(k, _)| {
            k.starts_with("Result__inst__") && k.contains(ok_ty_name) && k.ends_with(err_ty_name)
        })
        .map(|(k, v)| (k.clone(), v.clone()))
}

fn emit_option_ctor_from_pair(
    pair_expr: &str,
    elem_ty_name: &str,
    elem_ty: &NativeType,
    mem_prefix: &str,
    state: &mut FuncEmitState<'_>,
) -> LoweredExpr {
    let id = state.alloc_id();
    if let Some((td_name, fields)) = find_option_typedef(elem_ty_name, state.ctx) {
        let rs_td = sanitize_rust_type_ident(&td_name);
        let mut inits = Vec::with_capacity(fields.len());
        for (fname, fty) in &fields {
            let fi = sanitize_rust_field_ident(fname);
            let expr = if fname == "__axiom_enum_tag" {
                coerce_expr(
                    &format!("(if _ax_ok{id} {{ 1u64 }} else {{ 0u64 }})"),
                    &NativeType::U64,
                    fty,
                )
            } else if fname.starts_with("__variant__1__") || fname == "val" {
                let unpacked = emit_unpack_u64_to_elem(&format!("_ax_raw{id}"), elem_ty, mem_prefix);
                let coerced = coerce_expr(&unpacked, elem_ty, fty);
                format!("(if _ax_ok{id} {{ {coerced} }} else {{ {} }})", fty.default_rust_expr())
            } else {
                fty.default_rust_expr()
            };
            inits.push(format!("{fi}: {expr}"));
        }
        LoweredExpr {
            code: format!(
                "{{ let (_ax_ok{id}, _ax_raw{id}) = {pair_expr}; {rs_td} {{ {} }} }}",
                inits.join(", ")
            ),
            ty: NativeType::Struct(td_name),
            is_int_lit: false,
        }
    } else {
        LoweredExpr {
            code: format!(
                "{{ let (_ax_ok{id}, _ax_raw{id}) = {pair_expr}; if _ax_ok{id} {{ _ax_raw{id} }} else {{ 0u64 }} }}"
            ),
            ty: NativeType::U64,
            is_int_lit: false,
        }
    }
}

fn emit_result_ctor_from_pair(
    pair_expr: &str,
    ok_ty_name: &str,
    err_ty_name: &str,
    state: &mut FuncEmitState<'_>,
) -> LoweredExpr {
    let id = state.alloc_id();
    if let Some((td_name, fields)) = find_result_typedef(ok_ty_name, err_ty_name, state.ctx) {
        let rs_td = sanitize_rust_type_ident(&td_name);
        let mut inits = Vec::with_capacity(fields.len());
        for (fname, fty) in &fields {
            let fi = sanitize_rust_field_ident(fname);
            let expr = if fname == "__axiom_enum_tag" {
                coerce_expr(
                    &format!("(if _ax_ok{id} {{ 0u64 }} else {{ 1u64 }})"),
                    &NativeType::U64,
                    fty,
                )
            } else if fname.starts_with("__variant__0__") || fname == "val" {
                let c = coerce_expr(&format!("_ax_raw{id}"), &NativeType::U64, fty);
                format!("(if _ax_ok{id} {{ {c} }} else {{ {} }})", fty.default_rust_expr())
            } else if fname.starts_with("__variant__1__") || fname == "err" {
                let c = coerce_expr(&format!("_ax_raw{id}"), &NativeType::U64, fty);
                format!("(if _ax_ok{id} {{ {} }} else {{ {c} }})", fty.default_rust_expr())
            } else {
                fty.default_rust_expr()
            };
            inits.push(format!("{fi}: {expr}"));
        }
        LoweredExpr {
            code: format!(
                "{{ let (_ax_ok{id}, _ax_raw{id}) = {pair_expr}; {rs_td} {{ {} }} }}",
                inits.join(", ")
            ),
            ty: NativeType::Struct(td_name),
            is_int_lit: false,
        }
    } else {
        LoweredExpr {
            code: format!(
                "{{ let (_ax_ok{id}, _ax_raw{id}) = {pair_expr}; if _ax_ok{id} {{ _ax_raw{id} }} else {{ 0u64 }} }}"
            ),
            ty: NativeType::U64,
            is_int_lit: false,
        }
    }
}

fn native_type_label_for_option(ty: &NativeType) -> String {
    match ty {
        NativeType::U8 => "u8".into(),
        NativeType::U16 => "u16".into(),
        NativeType::U32 => "u32".into(),
        NativeType::U64 => "u64".into(),
        NativeType::I8 => "i8".into(),
        NativeType::I16 => "i16".into(),
        NativeType::I32 => "i32".into(),
        NativeType::I64 => "i64".into(),
        NativeType::F32 => "f32".into(),
        NativeType::F64 => "f64".into(),
        NativeType::Bool => "bool".into(),
        NativeType::Unit => "unit".into(),
        NativeType::Struct(s) => s.clone(),
    }
}

fn emit_rust_arg_as(
    args: &[WireExpr],
    idx: usize,
    target_ty: &NativeType,
    scope: &mut Vec<(String, NativeType)>,
    state: &mut FuncEmitState<'_>,
) -> Result<String, MlirError> {
    if let Some(arg_e) = args.get(idx) {
        let low = emit_rust_expr(arg_e, scope, state, Some(target_ty))?;
        Ok(coerce_expr(&low.code, &low.ty, target_ty))
    } else {
        Ok(target_ty.default_rust_expr())
    }
}

#[inline(never)]
fn try_emit_rust_builtin_call(
    callee: &str,
    args: &[WireExpr],
    mem_prefix: &str,
    scope: &mut Vec<(String, NativeType)>,
    state: &mut FuncEmitState<'_>,
) -> Result<Option<LoweredExpr>, MlirError> {
    let out = match callee {
        "abs_f64" | "floor_f64" => {
            let x = emit_rust_arg_as(args, 0, &NativeType::F64, scope, state)?;
            let m = if callee == "abs_f64" { "abs" } else { "floor" };
            LoweredExpr {
                code: format!("({x}).{m}()"),
                ty: NativeType::F64,
                is_int_lit: false,
            }
        }
        "min_f64" | "max_f64" => {
            let a = emit_rust_arg_as(args, 0, &NativeType::F64, scope, state)?;
            let b = emit_rust_arg_as(args, 1, &NativeType::F64, scope, state)?;
            let m = if callee == "min_f64" { "min" } else { "max" };
            LoweredExpr {
                code: format!("({a}).{m}({b})"),
                ty: NativeType::F64,
                is_int_lit: false,
            }
        }
        "sqrt_f64" => {
            let x = emit_rust_arg_as(args, 0, &NativeType::F64, scope, state)?;
            let id = state.alloc_id();
            LoweredExpr {
                code: format!(
                    "{{ let _ax_sq{id}: f64 = {x}; if _ax_sq{id} > 0.0_f64 {{ _ax_sq{id}.sqrt() }} else {{ 0.0_f64 }} }}"
                ),
                ty: NativeType::F64,
                is_int_lit: false,
            }
        }
        "rsqrt_f64" => {
            let x = emit_rust_arg_as(args, 0, &NativeType::F64, scope, state)?;
            let id = state.alloc_id();
            LoweredExpr {
                code: format!(
                    "{{ let _ax_rq{id}: f64 = {x}; let _ax_ep{id}: f64 = f64::from_bits(0x01A56E1FC2F8F359u64); 1.0_f64 / (if _ax_rq{id} > _ax_ep{id} {{ _ax_rq{id} }} else {{ _ax_ep{id} }}).sqrt() }}"
                ),
                ty: NativeType::F64,
                is_int_lit: false,
            }
        }
        "fma_f64" => {
            let a = emit_rust_arg_as(args, 0, &NativeType::F64, scope, state)?;
            let b = emit_rust_arg_as(args, 1, &NativeType::F64, scope, state)?;
            let c = emit_rust_arg_as(args, 2, &NativeType::F64, scope, state)?;
            let id = state.alloc_id();
            LoweredExpr {
                code: format!(
                    "{{ let _ax_fa{id}: f64 = {a}; let _ax_fb{id}: f64 = {b}; let _ax_fc{id}: f64 = {c}; _ax_fa{id}.mul_add(_ax_fb{id}, _ax_fc{id}) }}"
                ),
                ty: NativeType::F64,
                is_int_lit: false,
            }
        }
        "sin_f64" | "cos_f64" | "exp_f64" => {
            let x = emit_rust_arg_as(args, 0, &NativeType::F64, scope, state)?;
            LoweredExpr {
                code: format!("{mem_prefix}__axiom_{callee}({x})"),
                ty: NativeType::F64,
                is_int_lit: false,
            }
        }
        "abs_f32" | "floor_f32" => {
            let x = emit_rust_arg_as(args, 0, &NativeType::F32, scope, state)?;
            let m = if callee == "abs_f32" { "abs" } else { "floor" };
            LoweredExpr {
                code: format!("({x}).{m}()"),
                ty: NativeType::F32,
                is_int_lit: false,
            }
        }
        "min_f32" | "max_f32" => {
            let a = emit_rust_arg_as(args, 0, &NativeType::F32, scope, state)?;
            let b = emit_rust_arg_as(args, 1, &NativeType::F32, scope, state)?;
            let m = if callee == "min_f32" { "min" } else { "max" };
            LoweredExpr {
                code: format!("({a}).{m}({b})"),
                ty: NativeType::F32,
                is_int_lit: false,
            }
        }
        "sqrt_f32" => {
            let x = emit_rust_arg_as(args, 0, &NativeType::F32, scope, state)?;
            let id = state.alloc_id();
            LoweredExpr {
                code: format!(
                    "{{ let _ax_sq{id}: f32 = {x}; if _ax_sq{id} > 0.0_f32 {{ _ax_sq{id}.sqrt() }} else {{ 0.0_f32 }} }}"
                ),
                ty: NativeType::F32,
                is_int_lit: false,
            }
        }
        "rsqrt_f32" => {
            let x = emit_rust_arg_as(args, 0, &NativeType::F32, scope, state)?;
            let id = state.alloc_id();
            LoweredExpr {
                code: format!(
                    "{{ let _ax_rq{id}: f32 = {x}; let _ax_ep{id}: f32 = f32::from_bits(0x03C9F2CAu32); 1.0_f32 / (if _ax_rq{id} > _ax_ep{id} {{ _ax_rq{id} }} else {{ _ax_ep{id} }}).sqrt() }}"
                ),
                ty: NativeType::F32,
                is_int_lit: false,
            }
        }
        "fma_f32" => {
            let a = emit_rust_arg_as(args, 0, &NativeType::F32, scope, state)?;
            let b = emit_rust_arg_as(args, 1, &NativeType::F32, scope, state)?;
            let c = emit_rust_arg_as(args, 2, &NativeType::F32, scope, state)?;
            let id = state.alloc_id();
            LoweredExpr {
                code: format!(
                    "{{ let _ax_fa{id}: f32 = {a}; let _ax_fb{id}: f32 = {b}; let _ax_fc{id}: f32 = {c}; (((_ax_fa{id} as f64) * (_ax_fb{id} as f64) + (_ax_fc{id} as f64)) as f32) }}"
                ),
                ty: NativeType::F32,
                is_int_lit: false,
            }
        }
        "sin_f32" | "cos_f32" => {
            let x = emit_rust_arg_as(args, 0, &NativeType::F32, scope, state)?;
            let fn_d = if callee == "sin_f32" {
                "__axiom_sin_f64"
            } else {
                "__axiom_cos_f64"
            };
            LoweredExpr {
                code: format!("({mem_prefix}{fn_d}(({x}) as f64) as f32)"),
                ty: NativeType::F32,
                is_int_lit: false,
            }
        }
        "exp_f32" => {
            let x = emit_rust_arg_as(args, 0, &NativeType::F32, scope, state)?;
            let id = state.alloc_id();
            LoweredExpr {
                code: format!(
                    "{{ let _ax_ex{id}: f32 = {x}; let _ax_ec{id}: f32 = if _ax_ex{id}.is_nan() {{ 0.0_f32 }} else {{ _ax_ex{id}.clamp(-87.0_f32, 88.0_f32) }}; ({mem_prefix}__axiom_exp_f64(_ax_ec{id} as f64) as f32) }}"
                ),
                ty: NativeType::F32,
                is_int_lit: false,
            }
        }
        "f64_to_f32" => {
            let x = emit_rust_arg_as(args, 0, &NativeType::F64, scope, state)?;
            LoweredExpr {
                code: format!("(({x}) as f32)"),
                ty: NativeType::F32,
                is_int_lit: false,
            }
        }
        "f32_to_f64" => {
            let x = emit_rust_arg_as(args, 0, &NativeType::F32, scope, state)?;
            LoweredExpr {
                code: format!("(({x}) as f64)"),
                ty: NativeType::F64,
                is_int_lit: false,
            }
        }
        "i64_to_f64" => {
            let x = emit_rust_arg_as(args, 0, &NativeType::I64, scope, state)?;
            LoweredExpr {
                code: format!("(({x}) as f64)"),
                ty: NativeType::F64,
                is_int_lit: false,
            }
        }
        "u32_to_f32" => {
            let x = emit_rust_arg_as(args, 0, &NativeType::U32, scope, state)?;
            LoweredExpr {
                code: format!("(({x}) as f32)"),
                ty: NativeType::F32,
                is_int_lit: false,
            }
        }
        "u64_to_f32" => {
            let x = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            LoweredExpr {
                code: format!("(({x}) as f32)"),
                ty: NativeType::F32,
                is_int_lit: false,
            }
        }
        "f32_to_u32_sat" => {
            let x = emit_rust_arg_as(args, 0, &NativeType::F32, scope, state)?;
            LoweredExpr {
                code: format!("(({x}) as u32)"),
                ty: NativeType::U32,
                is_int_lit: false,
            }
        }
        "f32_to_u64_sat" => {
            let x = emit_rust_arg_as(args, 0, &NativeType::F32, scope, state)?;
            LoweredExpr {
                code: format!("(({x}) as u64)"),
                ty: NativeType::U64,
                is_int_lit: false,
            }
        }
        "pack_bgra8_f32" => {
            let r = emit_rust_arg_as(args, 0, &NativeType::F32, scope, state)?;
            let g = emit_rust_arg_as(args, 1, &NativeType::F32, scope, state)?;
            let b = emit_rust_arg_as(args, 2, &NativeType::F32, scope, state)?;
            let a = emit_rust_arg_as(args, 3, &NativeType::F32, scope, state)?;
            let id = state.alloc_id();
            LoweredExpr {
                code: format!(
                    "{{ let _ax_pr{id}: f32 = {r}; let _ax_pg{id}: f32 = {g}; let _ax_pb{id}: f32 = {b}; let _ax_pa{id}: f32 = {a}; {mem_prefix}__axiom_pack_bgra8_f32(_ax_pr{id}, _ax_pg{id}, _ax_pb{id}, _ax_pa{id}) }}"
                ),
                ty: NativeType::U32,
                is_int_lit: false,
            }
        }
        "mem_load_f64" => {
            let idx = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            LoweredExpr {
                code: format!("{mem_prefix}__axiom_mem_load_f64({idx})"),
                ty: NativeType::F64,
                is_int_lit: false,
            }
        }
        "mem_store_f64" => {
            let idx = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            let val = emit_rust_arg_as(args, 1, &NativeType::F64, scope, state)?;
            let id = state.alloc_id();
            LoweredExpr {
                code: format!(
                    "{{ let _ax_mi{id}: u64 = {idx}; let _ax_mv{id}: f64 = {val}; {mem_prefix}__axiom_mem_store_f64(_ax_mi{id}, _ax_mv{id}) }}"
                ),
                ty: NativeType::F64,
                is_int_lit: false,
            }
        }
        "mem_load_f32" => {
            let idx = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            LoweredExpr {
                code: format!("{mem_prefix}__axiom_mem_load_f32({idx})"),
                ty: NativeType::F32,
                is_int_lit: false,
            }
        }
        "mem_store_f32" => {
            let idx = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            let val = emit_rust_arg_as(args, 1, &NativeType::F32, scope, state)?;
            let id = state.alloc_id();
            LoweredExpr {
                code: format!(
                    "{{ let _ax_mi{id}: u64 = {idx}; let _ax_mv{id}: f32 = {val}; {mem_prefix}__axiom_mem_store_f32(_ax_mi{id}, _ax_mv{id}) }}"
                ),
                ty: NativeType::F32,
                is_int_lit: false,
            }
        }
        "slice_load_f32" => {
            let idx = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            let len = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
            let id = state.alloc_id();
            LoweredExpr {
                code: format!(
                    "{{ let _ax_si{id}: u64 = {idx}; let _ax_sl{id}: u64 = {len}; {mem_prefix}__axiom_slice_load_f32(_ax_si{id}, _ax_sl{id}) }}"
                ),
                ty: NativeType::F32,
                is_int_lit: false,
            }
        }
        "slice_load_f64" => {
            let idx = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            let len = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
            let id = state.alloc_id();
            LoweredExpr {
                code: format!(
                    "{{ let _ax_si{id}: u64 = {idx}; let _ax_sl{id}: u64 = {len}; {mem_prefix}__axiom_slice_load_f64(_ax_si{id}, _ax_sl{id}) }}"
                ),
                ty: NativeType::F64,
                is_int_lit: false,
            }
        }
        "slice_len" => {
            let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            let id = state.alloc_id();
            LoweredExpr {
                code: format!("{{ let _ax_sh{id}: u64 = {h}; (_ax_sh{id} & 0xFFFF_FFFFu64) }}"),
                ty: NativeType::U64,
                is_int_lit: false,
            }
        }
        "slice_get_u64" => {
            let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            let idx = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
            let id = state.alloc_id();
            let rd_call = if state.has_slice_ctx {
                format!("{mem_prefix}__axiom_fast_slice_read(_ax_slices, _ax_sh{id}, _ax_si{id})")
            } else {
                format!("{mem_prefix}axiom_slice_read_u64(_ax_sh{id}, _ax_si{id})")
            };
            LoweredExpr {
                code: format!("{{ let _ax_sh{id}: u64 = {h}; let _ax_si{id}: u64 = {idx}; {rd_call} }}"),
                ty: NativeType::U64,
                is_int_lit: false,
            }
        }
        "slice_get_i64" => {
            let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            let idx = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
            let id = state.alloc_id();
            let rd_call = if state.has_slice_ctx {
                format!("{mem_prefix}__axiom_fast_slice_read(_ax_slices, _ax_sh{id}, _ax_si{id})")
            } else {
                format!("{mem_prefix}axiom_slice_read_u64(_ax_sh{id}, _ax_si{id})")
            };
            LoweredExpr {
                code: format!("{{ let _ax_sh{id}: u64 = {h}; let _ax_si{id}: u64 = {idx}; ({rd_call} as i64) }}"),
                ty: NativeType::I64,
                is_int_lit: false,
            }
        }
        "slice_get_f64" => {
            let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            let idx = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
            let id = state.alloc_id();
            let rd_call = if state.has_slice_ctx {
                format!("{mem_prefix}__axiom_fast_slice_read(_ax_slices, _ax_sh{id}, _ax_si{id})")
            } else {
                format!("{mem_prefix}axiom_slice_read_u64(_ax_sh{id}, _ax_si{id})")
            };
            LoweredExpr {
                code: format!("{{ let _ax_sh{id}: u64 = {h}; let _ax_si{id}: u64 = {idx}; f64::from_bits({rd_call}) }}"),
                ty: NativeType::F64,
                is_int_lit: false,
            }
        }
        "slice_get_f32" => {
            let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            let idx = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
            let id = state.alloc_id();
            let rd_call = if state.has_slice_ctx {
                format!("{mem_prefix}__axiom_fast_slice_read(_ax_slices, _ax_sh{id}, _ax_si{id})")
            } else {
                format!("{mem_prefix}axiom_slice_read_u64(_ax_sh{id}, _ax_si{id})")
            };
            LoweredExpr {
                code: format!("{{ let _ax_sh{id}: u64 = {h}; let _ax_si{id}: u64 = {idx}; f32::from_bits({rd_call} as u32) }}"),
                ty: NativeType::F32,
                is_int_lit: false,
            }
        }
        "slice_get_u8" => {
            let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            let idx = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
            let id = state.alloc_id();
            let rd_call = if state.has_slice_ctx {
                format!("{mem_prefix}__axiom_fast_slice_read(_ax_slices, _ax_sh{id}, _ax_si{id})")
            } else {
                format!("{mem_prefix}axiom_slice_read_u64(_ax_sh{id}, _ax_si{id})")
            };
            LoweredExpr {
                code: format!("{{ let _ax_sh{id}: u64 = {h}; let _ax_si{id}: u64 = {idx}; ({rd_call} & 0xFFu64) }}"),
                ty: NativeType::U64,
                is_int_lit: false,
            }
        }
        "slice_set_u64" => {
            let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            let idx = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
            let val = emit_rust_arg_as(args, 2, &NativeType::U64, scope, state)?;
            let id = state.alloc_id();
            let wr_call = if state.has_slice_ctx {
                format!("{mem_prefix}__axiom_fast_slice_write(_ax_slices, _ax_sh{id}, _ax_si{id}, _ax_sv{id})")
            } else {
                format!("{mem_prefix}axiom_slice_write_u64(_ax_sh{id}, _ax_si{id}, _ax_sv{id})")
            };
            LoweredExpr {
                code: format!(
                    "{{ let _ax_sh{id}: u64 = {h}; let _ax_si{id}: u64 = {idx}; let _ax_sv{id}: u64 = {val}; {wr_call}; _ax_sv{id} }}"
                ),
                ty: NativeType::U64,
                is_int_lit: false,
            }
        }
        "slice_set_i64" => {
            let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            let idx = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
            let val = emit_rust_arg_as(args, 2, &NativeType::I64, scope, state)?;
            let id = state.alloc_id();
            let wr_call = if state.has_slice_ctx {
                format!("{mem_prefix}__axiom_fast_slice_write(_ax_slices, _ax_sh{id}, _ax_si{id}, _ax_sv{id} as u64)")
            } else {
                format!("{mem_prefix}axiom_slice_write_u64(_ax_sh{id}, _ax_si{id}, _ax_sv{id} as u64)")
            };
            LoweredExpr {
                code: format!(
                    "{{ let _ax_sh{id}: u64 = {h}; let _ax_si{id}: u64 = {idx}; let _ax_sv{id}: i64 = {val}; {wr_call}; _ax_sv{id} }}"
                ),
                ty: NativeType::I64,
                is_int_lit: false,
            }
        }
        "slice_set_f64" => {
            let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            let idx = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
            let val = emit_rust_arg_as(args, 2, &NativeType::F64, scope, state)?;
            let id = state.alloc_id();
            let wr_call = if state.has_slice_ctx {
                format!("{mem_prefix}__axiom_fast_slice_write(_ax_slices, _ax_sh{id}, _ax_si{id}, _ax_sv{id}.to_bits())")
            } else {
                format!("{mem_prefix}axiom_slice_write_u64(_ax_sh{id}, _ax_si{id}, _ax_sv{id}.to_bits())")
            };
            LoweredExpr {
                code: format!(
                    "{{ let _ax_sh{id}: u64 = {h}; let _ax_si{id}: u64 = {idx}; let _ax_sv{id}: f64 = {val}; {wr_call}; _ax_sv{id} }}"
                ),
                ty: NativeType::F64,
                is_int_lit: false,
            }
        }
        "slice_set_f32" => {
            let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            let idx = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
            let val = emit_rust_arg_as(args, 2, &NativeType::F32, scope, state)?;
            let id = state.alloc_id();
            let wr_call = if state.has_slice_ctx {
                format!("{mem_prefix}__axiom_fast_slice_write(_ax_slices, _ax_sh{id}, _ax_si{id}, _ax_sv{id}.to_bits() as u64)")
            } else {
                format!("{mem_prefix}axiom_slice_write_u64(_ax_sh{id}, _ax_si{id}, _ax_sv{id}.to_bits() as u64)")
            };
            LoweredExpr {
                code: format!(
                    "{{ let _ax_sh{id}: u64 = {h}; let _ax_si{id}: u64 = {idx}; let _ax_sv{id}: f32 = {val}; {wr_call}; _ax_sv{id} }}"
                ),
                ty: NativeType::F32,
                is_int_lit: false,
            }
        }
        "slice_set_u8" => {
            let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
            let idx = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
            let val = emit_rust_arg_as(args, 2, &NativeType::U64, scope, state)?;
            let id = state.alloc_id();
            let wr_call = if state.has_slice_ctx {
                format!("{mem_prefix}__axiom_fast_slice_write(_ax_slices, _ax_sh{id}, _ax_si{id}, _ax_sv{id})")
            } else {
                format!("{mem_prefix}axiom_slice_write_u64(_ax_sh{id}, _ax_si{id}, _ax_sv{id})")
            };
            LoweredExpr {
                code: format!(
                    "{{ let _ax_sh{id}: u64 = {h}; let _ax_si{id}: u64 = {idx}; let _ax_sv{id}: u64 = ({val}) & 0xFFu64; {wr_call}; _ax_sv{id} }}"
                ),
                ty: NativeType::U64,
                is_int_lit: false,
            }
        }
        // =====================================================================
        // AXIOM v7.0: 10 Owned `Vec<T>`, 10 `Str`, & 7 WASI 0.2 Intrinsics
        // =====================================================================
        other if axiom_codec::v70::is_v70_intrinsic(other) => {
            let (base_callee, _) = split_generic_header(other);
            match base_callee {
                "vec_new" => {
                    let cap = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    LoweredExpr {
                        code: format!("{mem_prefix}axiom_vec_alloc({cap})"),
                        ty: NativeType::U64,
                        is_int_lit: false,
                    }
                }
                "vec_len" => {
                    let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    LoweredExpr {
                        code: format!("{mem_prefix}axiom_vec_len({h})"),
                        ty: NativeType::U64,
                        is_int_lit: false,
                    }
                }
                "vec_cap" => {
                    let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    LoweredExpr {
                        code: format!("{mem_prefix}axiom_vec_cap({h})"),
                        ty: NativeType::U64,
                        is_int_lit: false,
                    }
                }
                "vec_push" => {
                    let elem_ty = args
                        .first()
                        .and_then(|a0| infer_expr_vec_elem(a0, scope, state))
                        .unwrap_or(NativeType::U64);
                    let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    let val = emit_rust_arg_as(args, 1, &elem_ty, scope, state)?;
                    let id = state.alloc_id();
                    let packed = emit_pack_elem_to_u64(&format!("_ax_vv{id}"), &elem_ty, mem_prefix);
                    LoweredExpr {
                        code: format!(
                            "{{ let _ax_vh{id}: u64 = {h}; let _ax_vv{id}: {} = {val}; {mem_prefix}axiom_vec_push_u64(_ax_vh{id}, {packed}) }}",
                            elem_ty.rust_type()
                        ),
                        ty: NativeType::U64,
                        is_int_lit: false,
                    }
                }
                "vec_pop" => {
                    let elem_ty = args
                        .first()
                        .and_then(|a0| infer_expr_vec_elem(a0, scope, state))
                        .unwrap_or(NativeType::U64);
                    let elem_label = native_type_label_for_option(&elem_ty);
                    let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    emit_option_ctor_from_pair(
                        &format!("{mem_prefix}__axiom_vec_pop_u64({h})"),
                        &elem_label,
                        &elem_ty,
                        mem_prefix,
                        state,
                    )
                }
                "vec_get" => {
                    let elem_ty = args
                        .first()
                        .and_then(|a0| infer_expr_vec_elem(a0, scope, state))
                        .unwrap_or(NativeType::U64);
                    let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    let idx = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
                    let id = state.alloc_id();
                    let unpacked = emit_unpack_u64_to_elem(
                        &format!("{mem_prefix}axiom_vec_get_u64(_ax_vh{id}, _ax_vi{id})"),
                        &elem_ty,
                        mem_prefix,
                    );
                    LoweredExpr {
                        code: format!(
                            "{{ let _ax_vh{id}: u64 = {h}; let _ax_vi{id}: u64 = {idx}; {unpacked} }}"
                        ),
                        ty: elem_ty,
                        is_int_lit: false,
                    }
                }
                "vec_set" => {
                    let elem_ty = args
                        .first()
                        .and_then(|a0| infer_expr_vec_elem(a0, scope, state))
                        .unwrap_or(NativeType::U64);
                    let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    let idx = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
                    let val = emit_rust_arg_as(args, 2, &elem_ty, scope, state)?;
                    let id = state.alloc_id();
                    let packed = emit_pack_elem_to_u64(&format!("_ax_vv{id}"), &elem_ty, mem_prefix);
                    LoweredExpr {
                        code: format!(
                            "{{ let _ax_vh{id}: u64 = {h}; let _ax_vi{id}: u64 = {idx}; let _ax_vv{id}: {} = {val}; {mem_prefix}axiom_vec_set_u64(_ax_vh{id}, _ax_vi{id}, {packed}) }}",
                            elem_ty.rust_type()
                        ),
                        ty: NativeType::U64,
                        is_int_lit: false,
                    }
                }
                "vec_clear" => {
                    let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    LoweredExpr {
                        code: format!("{mem_prefix}__axiom_vec_clear({h})"),
                        ty: NativeType::U64,
                        is_int_lit: false,
                    }
                }
                "vec_reserve" => {
                    let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    let extra = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
                    let id = state.alloc_id();
                    LoweredExpr {
                        code: format!(
                            "{{ let _ax_vh{id}: u64 = {h}; let _ax_ve{id}: u64 = {extra}; {mem_prefix}__axiom_vec_reserve(_ax_vh{id}, _ax_ve{id}) }}"
                        ),
                        ty: NativeType::U64,
                        is_int_lit: false,
                    }
                }
                "vec_as_slice" => {
                    let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    LoweredExpr {
                        code: format!("{mem_prefix}axiom_vec_as_slice({h})"),
                        ty: NativeType::U64,
                        is_int_lit: false,
                    }
                }
                "str_from_utf8" => {
                    let raw = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    emit_result_ctor_from_pair(
                        &format!("{mem_prefix}__axiom_str_from_utf8({raw})"),
                        "Str",
                        "u64",
                        state,
                    )
                }
                "str_len" => {
                    let s = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    LoweredExpr {
                        code: format!("{mem_prefix}axiom_str_len({s})"),
                        ty: NativeType::U64,
                        is_int_lit: false,
                    }
                }
                "str_byte_at" => {
                    let s = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    let idx = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
                    let id = state.alloc_id();
                    LoweredExpr {
                        code: format!(
                            "{{ let _ax_st{id}: u64 = {s}; let _ax_si{id}: u64 = {idx}; {mem_prefix}axiom_str_byte_at(_ax_st{id}, _ax_si{id}) }}"
                        ),
                        ty: NativeType::U64,
                        is_int_lit: false,
                    }
                }
                "str_eq" => {
                    let a = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    let b = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
                    let id = state.alloc_id();
                    LoweredExpr {
                        code: format!(
                            "{{ let _ax_sa{id}: u64 = {a}; let _ax_sb{id}: u64 = {b}; {mem_prefix}__axiom_str_eq(_ax_sa{id}, _ax_sb{id}) }}"
                        ),
                        ty: NativeType::Bool,
                        is_int_lit: false,
                    }
                }
                "str_concat" => {
                    let a = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    let b = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
                    let id = state.alloc_id();
                    LoweredExpr {
                        code: format!(
                            "{{ let _ax_sa{id}: u64 = {a}; let _ax_sb{id}: u64 = {b}; {mem_prefix}__axiom_str_concat(_ax_sa{id}, _ax_sb{id}) }}"
                        ),
                        ty: NativeType::U64,
                        is_int_lit: false,
                    }
                }
                "str_slice" => {
                    let s = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    let lo = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
                    let hi = emit_rust_arg_as(args, 2, &NativeType::U64, scope, state)?;
                    let id = state.alloc_id();
                    LoweredExpr {
                        code: format!(
                            "{{ let _ax_st{id}: u64 = {s}; let _ax_sl{id}: u64 = {lo}; let _ax_sh{id}: u64 = {hi}; {mem_prefix}__axiom_str_slice(_ax_st{id}, _ax_sl{id}, _ax_sh{id}) }}"
                        ),
                        ty: NativeType::U64,
                        is_int_lit: false,
                    }
                }
                "str_find" => {
                    let h = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    let n = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
                    let id = state.alloc_id();
                    emit_option_ctor_from_pair(
                        &format!(
                            "{{ let _ax_fh{id}: u64 = {h}; let _ax_fn{id}: u64 = {n}; {mem_prefix}__axiom_str_find(_ax_fh{id}, _ax_fn{id}) }}"
                        ),
                        "u64",
                        &NativeType::U64,
                        mem_prefix,
                        state,
                    )
                }
                "str_starts_with" => {
                    let s = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    let p = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
                    let id = state.alloc_id();
                    LoweredExpr {
                        code: format!(
                            "{{ let _ax_ss{id}: u64 = {s}; let _ax_sp{id}: u64 = {p}; {mem_prefix}__axiom_str_starts_with(_ax_ss{id}, _ax_sp{id}) }}"
                        ),
                        ty: NativeType::Bool,
                        is_int_lit: false,
                    }
                }
                "str_parse_u64" => {
                    let s = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    emit_result_ctor_from_pair(
                        &format!("{mem_prefix}__axiom_str_parse_u64({s})"),
                        "u64",
                        "u64",
                        state,
                    )
                }
                "str_from_u64" => {
                    let n = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    LoweredExpr {
                        code: format!("{mem_prefix}axiom_str_from_u64({n})"),
                        ty: NativeType::U64,
                        is_int_lit: false,
                    }
                }
                "clock_now_ms" => {
                    let cap = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    LoweredExpr {
                        code: format!("{mem_prefix}__axiom_wasi_clock_now_ms({cap})"),
                        ty: NativeType::U64,
                        is_int_lit: false,
                    }
                }
                "io_print" => {
                    let cap = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    let msg = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
                    let id = state.alloc_id();
                    LoweredExpr {
                        code: format!(
                            "{{ let _ax_wc{id}: u64 = {cap}; let _ax_wm{id}: u64 = {msg}; {mem_prefix}__axiom_wasi_io_print(_ax_wc{id}, _ax_wm{id}) }}"
                        ),
                        ty: NativeType::U64,
                        is_int_lit: false,
                    }
                }
                "io_read_line" => {
                    let cap = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    emit_result_ctor_from_pair(
                        &format!("{mem_prefix}__axiom_wasi_io_read_line({cap})"),
                        "Str",
                        "u64",
                        state,
                    )
                }
                "fs_read_str" => {
                    let cap = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    let path = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
                    let id = state.alloc_id();
                    emit_result_ctor_from_pair(
                        &format!(
                            "{{ let _ax_wc{id}: u64 = {cap}; let _ax_wp{id}: u64 = {path}; {mem_prefix}__axiom_wasi_fs_read_str(_ax_wc{id}, _ax_wp{id}) }}"
                        ),
                        "Str",
                        "u64",
                        state,
                    )
                }
                "fs_write_str" => {
                    let cap = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    let path = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
                    let data = emit_rust_arg_as(args, 2, &NativeType::U64, scope, state)?;
                    let id = state.alloc_id();
                    emit_result_ctor_from_pair(
                        &format!(
                            "{{ let _ax_wc{id}: u64 = {cap}; let _ax_wp{id}: u64 = {path}; let _ax_wd{id}: u64 = {data}; {mem_prefix}__axiom_wasi_fs_write_str(_ax_wc{id}, _ax_wp{id}, _ax_wd{id}) }}"
                        ),
                        "u64",
                        "u64",
                        state,
                    )
                }
                "http_get" => {
                    let cap = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    let url = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
                    let id = state.alloc_id();
                    emit_result_ctor_from_pair(
                        &format!(
                            "{{ let _ax_wc{id}: u64 = {cap}; let _ax_wu{id}: u64 = {url}; {mem_prefix}__axiom_wasi_http_get(_ax_wc{id}, _ax_wu{id}) }}"
                        ),
                        "Str",
                        "u64",
                        state,
                    )
                }
                "http_post" => {
                    let cap = emit_rust_arg_as(args, 0, &NativeType::U64, scope, state)?;
                    let url = emit_rust_arg_as(args, 1, &NativeType::U64, scope, state)?;
                    let body = emit_rust_arg_as(args, 2, &NativeType::U64, scope, state)?;
                    let id = state.alloc_id();
                    emit_result_ctor_from_pair(
                        &format!(
                            "{{ let _ax_wc{id}: u64 = {cap}; let _ax_wu{id}: u64 = {url}; let _ax_wb{id}: u64 = {body}; {mem_prefix}__axiom_wasi_http_post(_ax_wc{id}, _ax_wu{id}, _ax_wb{id}) }}"
                        ),
                        "Str",
                        "u64",
                        state,
                    )
                }
                _ => return Ok(None),
            }
        }
        _ => return Ok(None),
    };
    Ok(Some(out))
}

fn emit_struct_ctor(
    ctor_name: &str,
    args: &[WireExpr],
    scope: &mut Vec<(String, NativeType)>,
    state: &mut FuncEmitState<'_>,
) -> Result<LoweredExpr, MlirError> {
    emit_struct_ctor_with_attrs(ctor_name, args, &[], scope, state)
}

fn emit_struct_ctor_with_attrs(
    ctor_name: &str,
    args: &[WireExpr],
    attrs: &[(String, String)],
    scope: &mut Vec<(String, NativeType)>,
    state: &mut FuncEmitState<'_>,
) -> Result<LoweredExpr, MlirError> {
    if let Some(fields) = state.ctx.type_defs.get(ctor_name).cloned() {
        let struct_rs = sanitize_rust_type_ident(ctor_name);
        let mut out = String::from("{ ");
        let named_attrs = !attrs.is_empty()
            && attrs.len() == args.len()
            && attrs.iter().all(|(k, _)| k == "field");
        if named_attrs {
            let mut by_name: HashMap<String, String> = HashMap::with_capacity(args.len());
            for ((_, f_name), arg_e) in attrs.iter().zip(args.iter()) {
                if let Some((_, f_ty)) = fields.iter().find(|(n, _)| n == f_name) {
                    let tmp_id = state.alloc_id();
                    let tmp_name = format!("_ax_f{tmp_id}");
                    let lowered = emit_rust_expr(arg_e, scope, state, Some(f_ty))?;
                    let init_code = coerce_expr(&lowered.code, &lowered.ty, f_ty);
                    write!(out, "let {tmp_name}: {} = {init_code}; ", f_ty.rust_type()).unwrap();
                    by_name.insert(f_name.clone(), tmp_name);
                } else {
                    let lowered = emit_rust_expr(arg_e, scope, state, None)?;
                    write!(out, "let _ = {}; ", lowered.code).unwrap();
                }
            }
            let mut field_inits = Vec::with_capacity(fields.len());
            for (f_name, f_ty) in &fields {
                let expr_str = by_name
                    .remove(f_name)
                    .unwrap_or_else(|| f_ty.default_rust_expr());
                field_inits.push(format!("{}: {expr_str}", sanitize_rust_field_ident(f_name)));
            }
            write!(out, "{struct_rs} {{ {} }} }}", field_inits.join(", ")).unwrap();
            return Ok(LoweredExpr {
                code: out,
                ty: NativeType::Struct(ctor_name.to_string()),
                is_int_lit: false,
            });
        }
        let mut field_inits = Vec::with_capacity(fields.len());
        for (i, (f_name, f_ty)) in fields.iter().enumerate() {
            let tmp_id = state.alloc_id();
            let tmp_name = format!("_ax_f{tmp_id}");
            let init_code = if let Some(arg_e) = args.get(i) {
                let lowered = emit_rust_expr(arg_e, scope, state, Some(f_ty))?;
                coerce_expr(&lowered.code, &lowered.ty, f_ty)
            } else {
                f_ty.default_rust_expr()
            };
            let f_ty_rs = f_ty.rust_type();
            write!(out, "let {tmp_name}: {f_ty_rs} = {init_code}; ").unwrap();
            field_inits.push(format!("{}: {tmp_name}", sanitize_rust_field_ident(f_name)));
        }
        for extra in args.iter().skip(fields.len()) {
            let lowered = emit_rust_expr(extra, scope, state, None)?;
            write!(out, "let _ = {}; ", lowered.code).unwrap();
        }
        write!(out, "{struct_rs} {{ {} }} }}", field_inits.join(", ")).unwrap();
        Ok(LoweredExpr {
            code: out,
            ty: NativeType::Struct(ctor_name.to_string()),
            is_int_lit: false,
        })
    } else {
        let mut out = String::from("{ ");
        for arg_e in args {
            let lowered = emit_rust_expr(arg_e, scope, state, None)?;
            write!(out, "let _ = {}; ", lowered.code).unwrap();
        }
        out.push_str("0i64 }");
        Ok(LoweredExpr {
            code: out,
            ty: NativeType::I64,
            is_int_lit: false,
        })
    }
}

#[inline(never)]
fn emit_binary_op(
    op: &str,
    lhs_expr: &WireExpr,
    rhs_expr: &WireExpr,
    scope: &mut Vec<(String, NativeType)>,
    state: &mut FuncEmitState<'_>,
    hint: Option<&NativeType>,
) -> Result<LoweredExpr, MlirError> {
    if op == "&&" || op == "||" {
        let l = emit_rust_expr(lhs_expr, scope, state, Some(&NativeType::Bool))?;
        let r = emit_rust_expr(rhs_expr, scope, state, Some(&NativeType::Bool))?;
        let lc = coerce_expr(&l.code, &l.ty, &NativeType::Bool);
        let rc = coerce_expr(&r.code, &r.ty, &NativeType::Bool);
        return Ok(LoweredExpr {
            code: format!("(({lc}) {op} ({rc}))"),
            ty: NativeType::Bool,
            is_int_lit: false,
        });
    }

    if op == "<<" || op == ">>" {
        let l = emit_rust_expr(lhs_expr, scope, state, hint)?;
        let r = emit_rust_expr(rhs_expr, scope, state, Some(&NativeType::U32))?;
        let target_ty = if l.is_int_lit {
            hint.filter(|h| h.is_int())
                .cloned()
                .unwrap_or_else(|| l.ty.clone())
        } else if l.ty.is_int() {
            l.ty.clone()
        } else {
            NativeType::U64
        };
        let lc = coerce_expr(&l.code, &l.ty, &target_ty);
        let rc_u32 = coerce_expr(&r.code, &r.ty, &NativeType::U32);
        let method = if op == "<<" {
            "wrapping_shl"
        } else {
            "wrapping_shr"
        };
        return Ok(LoweredExpr {
            code: format!("({lc}).{method}({rc_u32})"),
            ty: target_ty,
            is_int_lit: false,
        });
    }

    let sub_hint = match op {
        "==" | "!=" | "<=" | "<" | ">=" | ">" => None,
        _ => hint,
    };
    let lhs_is_flit = is_float_lit_wire_expr(lhs_expr);
    let rhs_is_flit = is_float_lit_wire_expr(rhs_expr);
    let l = emit_rust_expr(lhs_expr, scope, state, sub_hint)?;
    let r_hint = if !l.is_int_lit && !lhs_is_flit && (l.ty.is_int() || l.ty.is_float()) {
        Some(&l.ty)
    } else {
        sub_hint
    };
    let r = emit_rust_expr(rhs_expr, scope, state, r_hint)?;
    let op_ty = if (lhs_is_flit && !rhs_is_flit && r.ty == NativeType::F32)
        || (rhs_is_flit && !lhs_is_flit && l.ty == NativeType::F32)
    {
        NativeType::F32
    } else {
        unify_types(&l, &r, sub_hint)
    };
    let lc = coerce_expr(&l.code, &l.ty, &op_ty);
    let rc = coerce_expr(&r.code, &r.ty, &op_ty);

    match op {
        "==" | "!=" | "<=" | "<" | ">=" | ">" => Ok(LoweredExpr {
            code: format!("(({lc}) {op} ({rc}))"),
            ty: NativeType::Bool,
            is_int_lit: false,
        }),
        "+" => {
            let code = if op_ty.is_float() {
                format!("(({lc}) + ({rc}))")
            } else {
                format!("({lc}).wrapping_add({rc})")
            };
            Ok(LoweredExpr {
                code,
                ty: op_ty,
                is_int_lit: false,
            })
        }
        "-" => {
            let code = if op_ty.is_float() {
                format!("(({lc}) - ({rc}))")
            } else {
                format!("({lc}).wrapping_sub({rc})")
            };
            Ok(LoweredExpr {
                code,
                ty: op_ty,
                is_int_lit: false,
            })
        }
        "*" => {
            let code = if op_ty.is_float() {
                format!("(({lc}) * ({rc}))")
            } else {
                format!("({lc}).wrapping_mul({rc})")
            };
            Ok(LoweredExpr {
                code,
                ty: op_ty,
                is_int_lit: false,
            })
        }
        "/" | "div" => {
            let code = if op_ty.is_float() {
                format!("(({lc}) / ({rc}))")
            } else {
                let d_id = state.alloc_id();
                let ty_rs = op_ty.rust_type();
                let zero = op_ty.default_rust_expr();
                format!(
                    "{{ let _ax_d{d_id}: {ty_rs} = {rc}; if _ax_d{d_id} == {zero} {{ {zero} }} else {{ ({lc}).wrapping_div(_ax_d{d_id}) }} }}"
                )
            };
            Ok(LoweredExpr {
                code,
                ty: op_ty,
                is_int_lit: false,
            })
        }
        "%" | "mod" => {
            let code = if op_ty.is_float() {
                format!("(({lc}) % ({rc}))")
            } else {
                let d_id = state.alloc_id();
                let ty_rs = op_ty.rust_type();
                let zero = op_ty.default_rust_expr();
                format!(
                    "{{ let _ax_d{d_id}: {ty_rs} = {rc}; if _ax_d{d_id} == {zero} {{ {zero} }} else {{ ({lc}).wrapping_rem(_ax_d{d_id}) }} }}"
                )
            };
            Ok(LoweredExpr {
                code,
                ty: op_ty,
                is_int_lit: false,
            })
        }
        "&" | "|" | "^" => Ok(LoweredExpr {
            code: format!("(({lc}) {op} ({rc}))"),
            ty: op_ty,
            is_int_lit: false,
        }),
        other => Err(MlirError::Lowering(format!(
            "Unsupported binary operator in Native Rust backend: '{other}'"
        ))),
    }
}

fn emit_rust_expr(
    expr: &WireExpr,
    scope: &mut Vec<(String, NativeType)>,
    state: &mut FuncEmitState<'_>,
    hint: Option<&NativeType>,
) -> Result<LoweredExpr, MlirError> {
    match expr {
        WireExpr::Var(idx) => {
            let i = *idx as usize;
            if i >= scope.len() {
                return Err(MlirError::Lowering(format!(
                    "De Bruijn index {i} out of scope (len {})",
                    scope.len()
                )));
            }
            let (ident, ty) = &scope[scope.len() - 1 - i];
            Ok(LoweredExpr {
                code: ident.clone(),
                ty: ty.clone(),
                is_int_lit: false,
            })
        }
        WireExpr::FreeVar(name) => Ok(LoweredExpr {
            code: sanitize_rust_field_ident(name),
            ty: NativeType::I64,
            is_int_lit: false,
        }),
        WireExpr::ConstU64(v) => {
            let lit_ty = hint
                .filter(|h| h.is_int())
                .cloned()
                .unwrap_or_else(|| state.default_lit_int_ty.clone());
            let code = coerce_expr(&format!("{v}u64"), &NativeType::U64, &lit_ty);
            Ok(LoweredExpr {
                code,
                ty: lit_ty,
                is_int_lit: true,
            })
        }
        WireExpr::ConstI64(v) => {
            let base = if *v == i64::MIN {
                "i64::MIN".to_string()
            } else {
                format!("{v}i64")
            };
            let lit_ty = hint
                .filter(|h| h.is_int())
                .cloned()
                .unwrap_or(NativeType::I64);
            let code = coerce_expr(&base, &NativeType::I64, &lit_ty);
            Ok(LoweredExpr {
                code,
                ty: lit_ty,
                is_int_lit: true,
            })
        }
        WireExpr::ConstF64(bits) => {
            if hint == Some(&NativeType::F32) {
                let f32_bits = (f64::from_bits(*bits) as f32).to_bits();
                Ok(LoweredExpr {
                    code: format_exact_f32_rust_lit(f32_bits),
                    ty: NativeType::F32,
                    is_int_lit: false,
                })
            } else {
                Ok(LoweredExpr {
                    code: format_exact_f64_rust_lit(*bits),
                    ty: NativeType::F64,
                    is_int_lit: false,
                })
            }
        }
        WireExpr::ConstBool(b) => Ok(LoweredExpr {
            code: if *b {
                "true".to_string()
            } else {
                "false".to_string()
            },
            ty: NativeType::Bool,
            is_int_lit: false,
        }),
        WireExpr::ConstUnit => Ok(LoweredExpr {
            code: "()".to_string(),
            ty: NativeType::Unit,
            is_int_lit: false,
        }),
        WireExpr::StringLit(s) => {
            if state.uses_v70 {
                let mem_prefix = if state.in_submodule { "super::" } else { "" };
                Ok(LoweredExpr {
                    code: format!("{mem_prefix}__axiom_str_from_lit({s:?})"),
                    ty: NativeType::U64,
                    is_int_lit: false,
                })
            } else {
                Ok(LoweredExpr {
                    code: "0i64".to_string(),
                    ty: NativeType::I64,
                    is_int_lit: false,
                })
            }
        }
        WireExpr::Let(val_e, body_e) | WireExpr::LetMut(val_e, body_e) => {
            let elem_opt = infer_expr_vec_elem(val_e, scope, state);
            let v = emit_rust_expr(val_e, scope, state, None)?;
            let id = state.alloc_id();
            let var_name = format!("_ax_v{id}");
            let ty_rs = v.ty.rust_type();
            let v_ty = v.ty.clone();
            if let Some(et) = elem_opt {
                state.vec_elem_by_ident.insert(var_name.clone(), et);
            }
            scope.push((var_name.clone(), v_ty));
            let body = emit_rust_expr(body_e, scope, state, hint);
            scope.pop();
            let body = body?;
            Ok(LoweredExpr {
                code: format!(
                    "{{ let mut {var_name}: {ty_rs} = {}; {} }}",
                    v.code, body.code
                ),
                ty: body.ty,
                is_int_lit: false,
            })
        }
        WireExpr::AssignMut(idx, new_val_e, body_e) => {
            let i = *idx as usize;
            if i >= scope.len() {
                return Err(MlirError::Lowering(format!(
                    "AssignMut index {i} out of scope"
                )));
            }
            let (slot_name, slot_ty) = scope[scope.len() - 1 - i].clone();
            let nv = emit_rust_expr(new_val_e, scope, state, Some(&slot_ty))?;
            let nv_code = coerce_expr(&nv.code, &nv.ty, &slot_ty);
            let body = emit_rust_expr(body_e, scope, state, hint)?;
            Ok(LoweredExpr {
                code: format!("{{ {slot_name} = {nv_code}; {} }}", body.code),
                ty: body.ty,
                is_int_lit: false,
            })
        }
        WireExpr::Gamma(cond_e, then_e, else_e) => {
            let c = emit_rust_expr(cond_e, scope, state, Some(&NativeType::Bool))?;
            let c_bool = coerce_expr(&c.code, &c.ty, &NativeType::Bool);
            let then_is_flit = is_float_lit_wire_expr(then_e);
            let else_is_flit = is_float_lit_wire_expr(else_e);
            let t = emit_rust_expr(then_e, scope, state, hint)?;
            let e_hint = if !t.is_int_lit && !then_is_flit && t.ty != NativeType::Unit {
                Some(&t.ty)
            } else {
                hint
            };
            let e = emit_rust_expr(else_e, scope, state, e_hint)?;
            let res_ty = if (then_is_flit && !else_is_flit && e.ty == NativeType::F32)
                || (else_is_flit && !then_is_flit && t.ty == NativeType::F32)
            {
                NativeType::F32
            } else {
                unify_types(&t, &e, hint)
            };
            let tc = coerce_expr(&t.code, &t.ty, &res_ty);
            let ec = coerce_expr(&e.code, &e.ty, &res_ty);
            Ok(LoweredExpr {
                code: format!("(if {c_bool} {{ {tc} }} else {{ {ec} }})"),
                ty: res_ty,
                is_int_lit: false,
            })
        }
        WireExpr::Add(l, r) => emit_binary_op("+", l, r, scope, state, hint),
        WireExpr::Sub(l, r) => emit_binary_op("-", l, r, scope, state, hint),
        WireExpr::Mul(l, r) => emit_binary_op("*", l, r, scope, state, hint),
        WireExpr::Le(l, r) => emit_binary_op("<=", l, r, scope, state, hint),
        WireExpr::Eq(l, r) => emit_binary_op("==", l, r, scope, state, hint),
        WireExpr::Binary(op, l, r) => emit_binary_op(op, l, r, scope, state, hint),
        WireExpr::Unary(op, inner) => {
            let v = emit_rust_expr(inner, scope, state, hint)?;
            match op.as_str() {
                "-" => {
                    if v.ty.is_float() {
                        Ok(LoweredExpr {
                            code: format!("(-({}))", v.code),
                            ty: v.ty,
                            is_int_lit: false,
                        })
                    } else {
                        let target_ty = if v.is_int_lit {
                            hint.filter(|h| h.is_int())
                                .cloned()
                                .unwrap_or(NativeType::I64)
                        } else {
                            v.ty.clone()
                        };
                        let vc = coerce_expr(&v.code, &v.ty, &target_ty);
                        Ok(LoweredExpr {
                            code: format!("({vc}).wrapping_neg()"),
                            ty: target_ty,
                            is_int_lit: false,
                        })
                    }
                }
                "!" => {
                    let b = coerce_expr(&v.code, &v.ty, &NativeType::Bool);
                    Ok(LoweredExpr {
                        code: format!("(!({b}))"),
                        ty: NativeType::Bool,
                        is_int_lit: false,
                    })
                }
                "~" => Ok(LoweredExpr {
                    code: format!("(!({}))", v.code),
                    ty: v.ty,
                    is_int_lit: false,
                }),
                other => Err(MlirError::Lowering(format!(
                    "Unsupported unary operator in Native Rust backend: '{other}'"
                ))),
            }
        }
        WireExpr::Block(items) => {
            if items.is_empty() {
                return Ok(LoweredExpr {
                    code: "()".to_string(),
                    ty: NativeType::Unit,
                    is_int_lit: false,
                });
            }
            let mut out = String::from("{ ");
            for stmt in &items[..items.len() - 1] {
                let s = emit_rust_expr(stmt, scope, state, None)?;
                write!(out, "let _ = {}; ", s.code).unwrap();
            }
            let last = emit_rust_expr(items.last().unwrap(), scope, state, hint)?;
            write!(out, "{} }}", last.code).unwrap();
            Ok(LoweredExpr {
                code: out,
                ty: last.ty,
                is_int_lit: last.is_int_lit,
            })
        }
        WireExpr::Ret(inner) => {
            let ret_ty = state.ret_ty.clone();
            let v = emit_rust_expr(inner, scope, state, Some(&ret_ty))?;
            let vc = coerce_expr(&v.code, &v.ty, &ret_ty);
            let out_ty = hint.cloned().unwrap_or(ret_ty);
            Ok(LoweredExpr {
                code: format!("(return {vc})"),
                ty: out_ty,
                is_int_lit: false,
            })
        }
        WireExpr::FieldAccess(target, field) => {
            let t = emit_rust_expr(target, scope, state, None)?;
            if let NativeType::Struct(ref s_name) = t.ty {
                if let Some(fields) = state.ctx.type_defs.get(s_name) {
                    if let Some((_, f_ty)) = fields.iter().find(|(n, _)| n == field) {
                        let f_ident = sanitize_rust_field_ident(field);
                        return Ok(LoweredExpr {
                            code: format!("({}).{f_ident}", t.code),
                            ty: f_ty.clone(),
                            is_int_lit: false,
                        });
                    }
                }
            }
            Ok(LoweredExpr {
                code: format!("{{ let _ = {}; 0i64 }}", t.code),
                ty: NativeType::I64,
                is_int_lit: false,
            })
        }
        WireExpr::Dup(idx) | WireExpr::Drop(idx) => {
            let i = *idx as usize;
            if i >= scope.len() {
                return Err(MlirError::Lowering(format!(
                    "Perceus index {i} out of scope"
                )));
            }
            let (ident, ty) = &scope[scope.len() - 1 - i];
            Ok(LoweredExpr {
                code: ident.clone(),
                ty: ty.clone(),
                is_int_lit: false,
            })
        }
        WireExpr::DropReuse(idx) => {
            let i = *idx as usize;
            if i >= scope.len() {
                return Err(MlirError::Lowering(format!(
                    "DropReuse index {i} out of scope"
                )));
            }
            let (ident, _) = &scope[scope.len() - 1 - i];
            Ok(LoweredExpr {
                code: format!("{{ let _ = {ident}; 0i64 }}"),
                ty: NativeType::I64,
                is_int_lit: false,
            })
        }
        WireExpr::Reuse(tok_idx, ctor, args) => {
            let i = *tok_idx as usize;
            if i >= scope.len() {
                return Err(MlirError::Lowering(format!("Reuse index {i} out of scope")));
            }
            let tok_ident = scope[scope.len() - 1 - i].0.clone();
            let constructed = emit_struct_ctor(ctor, args, scope, state)?;
            Ok(LoweredExpr {
                code: format!("{{ let _ = {tok_ident}; {} }}", constructed.code),
                ty: constructed.ty,
                is_int_lit: false,
            })
        }
        WireExpr::RegionScope(_, body) => emit_rust_expr(body, scope, state, hint),
        WireExpr::RegionAlloc(_, ctor, args) => emit_struct_ctor(ctor, args, scope, state),
        WireExpr::Call(callee, args) => {
            let mem_prefix = if state.in_submodule { "super::" } else { "" };
            if callee == "mem_load_u64" {
                let idx = if let Some(a0) = args.first() {
                    let l = emit_rust_expr(a0, scope, state, Some(&NativeType::U64))?;
                    coerce_expr(&l.code, &l.ty, &NativeType::U64)
                } else {
                    "0u64".to_string()
                };
                return Ok(LoweredExpr {
                    code: format!("{mem_prefix}__axiom_mem_load_u64({idx})"),
                    ty: NativeType::U64,
                    is_int_lit: false,
                });
            }
            if callee == "mem_store_u64" {
                let idx = if let Some(a0) = args.first() {
                    let l = emit_rust_expr(a0, scope, state, Some(&NativeType::U64))?;
                    coerce_expr(&l.code, &l.ty, &NativeType::U64)
                } else {
                    "0u64".to_string()
                };
                let val = if let Some(a1) = args.get(1) {
                    let l = emit_rust_expr(a1, scope, state, Some(&NativeType::U64))?;
                    coerce_expr(&l.code, &l.ty, &NativeType::U64)
                } else {
                    "0u64".to_string()
                };
                let tmp_id = state.alloc_id();
                return Ok(LoweredExpr {
                    code: format!(
                        "{{ let _ax_mi{tmp_id}: u64 = {idx}; let _ax_mv{tmp_id}: u64 = {val}; {mem_prefix}__axiom_mem_store_u64(_ax_mi{tmp_id}, _ax_mv{tmp_id}) }}"
                    ),
                    ty: NativeType::U64,
                    is_int_lit: false,
                });
            }
            if callee == "wasm_mem_load_u8" || callee == "mem_load_u8" {
                let addr = if let Some(a0) = args.first() {
                    let l = emit_rust_expr(a0, scope, state, Some(&NativeType::U64))?;
                    coerce_expr(&l.code, &l.ty, &NativeType::U64)
                } else {
                    "0u64".to_string()
                };
                return Ok(LoweredExpr {
                    code: format!("{mem_prefix}__axiom_mem_load_u8({addr})"),
                    ty: NativeType::U64,
                    is_int_lit: false,
                });
            }
            if callee == "wasm_mem_store_u8" || callee == "mem_store_u8" {
                let addr = if let Some(a0) = args.first() {
                    let l = emit_rust_expr(a0, scope, state, Some(&NativeType::U64))?;
                    coerce_expr(&l.code, &l.ty, &NativeType::U64)
                } else {
                    "0u64".to_string()
                };
                let byte = if let Some(a1) = args.get(1) {
                    let l = emit_rust_expr(a1, scope, state, Some(&NativeType::U64))?;
                    coerce_expr(&l.code, &l.ty, &NativeType::U64)
                } else {
                    "0u64".to_string()
                };
                let tmp_id = state.alloc_id();
                return Ok(LoweredExpr {
                    code: format!(
                        "{{ let _ax_ma{tmp_id}: u64 = {addr}; let _ax_mb{tmp_id}: u64 = {byte}; {mem_prefix}__axiom_mem_store_u8(_ax_ma{tmp_id}, _ax_mb{tmp_id}) }}"
                    ),
                    ty: NativeType::U64,
                    is_int_lit: false,
                });
            }
            if let Some(builtin_low) =
                try_emit_rust_builtin_call(callee, args, mem_prefix, scope, state)?
            {
                return Ok(builtin_low);
            }
            if state.ctx.type_defs.contains_key(callee) {
                return emit_struct_ctor(callee, args, scope, state);
            }
            if let Some(linked_map) = state.linked_modules {
                if !state.ctx.defined_local_funcs.contains(callee) {
                    if let Some((dep_mod, dep_fn)) = split_wasm_import_symbol(callee) {
                        let dep_info = linked_map.get(dep_mod).ok_or_else(|| {
                            MlirError::Lowering(format!(
                                "Linked module '{dep_mod}' not found for cross-module call '{callee}'"
                            ))
                        })?;
                        let (dep_rs_fn, param_tys, ret_ty) =
                            dep_info.defined_funcs.get(dep_fn).cloned().ok_or_else(|| {
                                MlirError::Lowering(format!(
                                    "Function '{dep_fn}' not defined in linked module '{dep_mod}' (called as '{callee}')"
                                ))
                            })?;
                        let path = format!("super::{}::{dep_rs_fn}", dep_info.rust_mod_ident);
                        return emit_typed_call_expr(
                            &path, args, &param_tys, ret_ty, scope, state,
                        );
                    }
                }
            }
            if let Some((param_tys, ret_ty)) = state.ctx.func_sigs.get(callee).cloned() {
                let target_fn = if state.in_submodule {
                    if state.ctx.defined_local_funcs.contains(callee) {
                        sanitize_rust_fn_ident(callee)
                    } else {
                        format!("_ax_stub_{}", sanitize_ident_chars(callee))
                    }
                } else {
                    format!("_ax_impl_{}", sanitize_ident_chars(callee))
                };
                return emit_typed_call_expr(
                    &target_fn, args, &param_tys, ret_ty, scope, state,
                );
            }

            let mut out = String::from("{ ");
            for arg_e in args {
                let lowered = emit_rust_expr(arg_e, scope, state, None)?;
                write!(out, "let _ = {}; ", lowered.code).unwrap();
            }
            let fallback_ty = hint.cloned().unwrap_or(NativeType::I64);
            write!(out, "{} }}", fallback_ty.default_rust_expr()).unwrap();
            Ok(LoweredExpr {
                code: out,
                ty: fallback_ty,
                is_int_lit: false,
            })
        }
        WireExpr::DialectOp {
            dialect,
            op,
            args,
            attrs,
        } => {
            if dialect == "core" && op == "theta" && args.len() >= 3 && attrs.is_empty() {
                let k = args.len() - 2;
                let loop_id = state.alloc_id();
                let mut out = String::from("{ ");
                let mut state_vars = Vec::with_capacity(k);

                for (j, init_e) in args[..k].iter().enumerate() {
                    let init_hint = if j + 1 == k { hint } else { None };
                    let init_low = emit_rust_expr(init_e, scope, state, init_hint)?;
                    let st_ty = if init_low.is_int_lit {
                        init_hint
                            .filter(|h| h.is_int())
                            .cloned()
                            .unwrap_or(init_low.ty.clone())
                    } else {
                        init_low.ty.clone()
                    };
                    let init_code = coerce_expr(&init_low.code, &init_low.ty, &st_ty);
                    let ls_name = format!("_ax_ls{loop_id}_{j}");
                    write!(
                        out,
                        "let mut {ls_name}: {} = {init_code}; ",
                        st_ty.rust_type()
                    )
                    .unwrap();
                    state_vars.push((ls_name, st_ty));
                }

                for (ls_name, st_ty) in &state_vars {
                    scope.push((ls_name.clone(), st_ty.clone()));
                }
                let cond_res = emit_rust_expr(&args[k], scope, state, Some(&NativeType::Bool));
                let step_updates_res: Result<Vec<(usize, String)>, MlirError> = match &args[k + 1] {
                    WireExpr::DialectOp {
                        dialect: sd,
                        op: sop,
                        args: tuple_args,
                        attrs: sattrs,
                    } if sd == "core"
                        && sop == "tuple"
                        && sattrs.is_empty()
                        && tuple_args.len() == k =>
                    {
                        let mut updates = Vec::with_capacity(k);
                        for (j, t_expr) in tuple_args.iter().enumerate() {
                            let target_ty = &state_vars[j].1;
                            let low = emit_rust_expr(t_expr, scope, state, Some(target_ty))?;
                            updates.push((j, coerce_expr(&low.code, &low.ty, target_ty)));
                        }
                        Ok(updates)
                    }
                    other => {
                        let last_idx = k - 1;
                        let last_ty = &state_vars[last_idx].1;
                        let low = emit_rust_expr(other, scope, state, Some(last_ty))?;
                        Ok(vec![(last_idx, coerce_expr(&low.code, &low.ty, last_ty))])
                    }
                };
                for _ in 0..k {
                    scope.pop();
                }

                let cond_low = cond_res?;
                let step_updates = step_updates_res?;
                let cond_bool = coerce_expr(&cond_low.code, &cond_low.ty, &NativeType::Bool);
                write!(out, "while {cond_bool} {{ ").unwrap();
                for (j, step_coerced) in &step_updates {
                    let st_ty = &state_vars[*j].1;
                    write!(
                        out,
                        "let _ax_nx{loop_id}_{j}: {} = {step_coerced}; ",
                        st_ty.rust_type()
                    )
                    .unwrap();
                }
                for (j, _) in &step_updates {
                    let ls_name = &state_vars[*j].0;
                    write!(out, "{ls_name} = _ax_nx{loop_id}_{j}; ").unwrap();
                }
                let (ret_ls, ret_ty) = state_vars[k - 1].clone();
                write!(out, "}} {ret_ls} }}").unwrap();
                return Ok(LoweredExpr {
                    code: out,
                    ty: ret_ty,
                    is_int_lit: false,
                });
            }

            if dialect == "core" && op == "tuple" && !args.is_empty() && attrs.is_empty() {
                let mut out = String::from("{ ");
                for elem in &args[..args.len() - 1] {
                    let low = emit_rust_expr(elem, scope, state, None)?;
                    write!(out, "let _ = {}; ", low.code).unwrap();
                }
                let last = emit_rust_expr(args.last().unwrap(), scope, state, hint)?;
                write!(out, "{} }}", last.code).unwrap();
                return Ok(LoweredExpr {
                    code: out,
                    ty: last.ty,
                    is_int_lit: last.is_int_lit,
                });
            }

            if dialect == "core" {
                if let Some(ctor_name) = op.strip_prefix("ctor_") {
                    return emit_struct_ctor_with_attrs(ctor_name, args, attrs, scope, state);
                }
            }

            let mut out = String::from("{ ");
            for arg_e in args {
                let lowered = emit_rust_expr(arg_e, scope, state, None)?;
                write!(out, "let _ = {}; ", lowered.code).unwrap();
            }
            let fallback_ty = hint.cloned().unwrap_or(NativeType::I64);
            write!(out, "{} }}", fallback_ty.default_rust_expr()).unwrap();
            Ok(LoweredExpr {
                code: out,
                ty: fallback_ty,
                is_int_lit: false,
            })
        }
    }
}

fn collect_struct_vec_elems_in_expr(
    expr: &WireExpr,
    raw_type_defs: &BTreeMap<String, Vec<(String, String)>>,
    out: &mut BTreeSet<String>,
) {
    match expr {
        WireExpr::Call(callee, args) => {
            let (base, targs) = split_generic_header(callee);
            if base == "vec_new" {
                if let Some(t) = targs.first() {
                    let clean = strip_mut_and_region(t);
                    if raw_type_defs.contains_key(clean) {
                        out.insert(clean.to_string());
                    }
                }
            }
            for a in args {
                collect_struct_vec_elems_in_expr(a, raw_type_defs, out);
            }
        }
        WireExpr::Let(a, b)
        | WireExpr::LetMut(a, b)
        | WireExpr::AssignMut(_, a, b)
        | WireExpr::Add(a, b)
        | WireExpr::Sub(a, b)
        | WireExpr::Mul(a, b)
        | WireExpr::Le(a, b)
        | WireExpr::Eq(a, b)
        | WireExpr::Binary(_, a, b) => {
            collect_struct_vec_elems_in_expr(a, raw_type_defs, out);
            collect_struct_vec_elems_in_expr(b, raw_type_defs, out);
        }
        WireExpr::Gamma(c, t, e) => {
            collect_struct_vec_elems_in_expr(c, raw_type_defs, out);
            collect_struct_vec_elems_in_expr(t, raw_type_defs, out);
            collect_struct_vec_elems_in_expr(e, raw_type_defs, out);
        }
        WireExpr::Unary(_, e)
        | WireExpr::Ret(e)
        | WireExpr::FieldAccess(e, _)
        | WireExpr::RegionScope(_, e) => collect_struct_vec_elems_in_expr(e, raw_type_defs, out),
        WireExpr::Block(items)
        | WireExpr::Reuse(_, _, items)
        | WireExpr::RegionAlloc(_, _, items)
        | WireExpr::DialectOp { args: items, .. } => {
            for item in items {
                collect_struct_vec_elems_in_expr(item, raw_type_defs, out);
            }
        }
        _ => {}
    }
}

fn emit_struct_vec_pools_rust(src: &mut String, struct_elems: &BTreeSet<String>) {
    for s_name in struct_elems {
        let rs_ty = sanitize_rust_type_ident(s_name);
        writeln!(
            src,
            "static _AX_SPOOL_{rs_ty}: std::sync::OnceLock<std::sync::Mutex<Vec<{rs_ty}>>> = std::sync::OnceLock::new();"
        )
        .unwrap();
        writeln!(
            src,
            "pub fn __axiom_spool_push_{rs_ty}(val: {rs_ty}) -> u64 {{"
        )
        .unwrap();
        writeln!(
            src,
            "    let mut pool = _AX_SPOOL_{rs_ty}.get_or_init(|| std::sync::Mutex::new(Vec::new())).lock().unwrap_or_else(|e| e.into_inner());"
        )
        .unwrap();
        writeln!(src, "    let idx = pool.len() as u64;").unwrap();
        writeln!(src, "    pool.push(val);").unwrap();
        writeln!(src, "    idx").unwrap();
        writeln!(src, "}}").unwrap();
        writeln!(
            src,
            "pub fn __axiom_spool_get_{rs_ty}(idx: u64) -> {rs_ty} {{"
        )
        .unwrap();
        writeln!(
            src,
            "    let pool = _AX_SPOOL_{rs_ty}.get_or_init(|| std::sync::Mutex::new(Vec::new())).lock().unwrap_or_else(|e| e.into_inner());"
        )
        .unwrap();
        writeln!(
            src,
            "    pool.get(idx as usize).copied().unwrap_or_else(_ax_zero_{rs_ty})"
        )
        .unwrap();
        writeln!(src, "}}").unwrap();
        writeln!(src).unwrap();
    }
}

fn build_module_ctx(module: &WireModule) -> ModuleCtx {
    let mut raw_type_defs = BTreeMap::new();
    for decl in &module.decls {
        if let WireDecl::TypeDef { name, fields } = decl {
            raw_type_defs.insert(name.clone(), fields.clone());
        }
    }

    let mut type_defs = BTreeMap::new();
    for decl in &module.decls {
        if let WireDecl::TypeDef { name, fields } = decl {
            let parsed_fields = fields
                .iter()
                .map(|(f_name, f_ty)| (f_name.clone(), NativeType::parse(f_ty, &raw_type_defs)))
                .collect();
            type_defs.insert(name.clone(), parsed_fields);
        }
    }

    let mut func_sigs = HashMap::new();
    let mut func_ret_vec_elem = HashMap::new();
    let mut struct_vec_elems = BTreeSet::new();
    let mut defined_local_funcs = HashSet::new();
    for decl in &module.decls {
        if let WireDecl::Func(func) = decl {
            for p in &func.params {
                if let Some((_, elem_ty)) = parse_vec_type(p) {
                    let clean = strip_mut_and_region(&elem_ty);
                    if raw_type_defs.contains_key(clean) {
                        struct_vec_elems.insert(clean.to_string());
                    }
                }
            }
            if let Some((_, elem_ty)) = parse_vec_type(&func.ret_type) {
                let clean = strip_mut_and_region(&elem_ty);
                if raw_type_defs.contains_key(clean) {
                    struct_vec_elems.insert(clean.to_string());
                }
                func_ret_vec_elem.insert(
                    func.name.clone(),
                    Some(NativeType::parse(&elem_ty, &raw_type_defs)),
                );
            } else {
                func_ret_vec_elem.insert(func.name.clone(), None);
            }
            collect_struct_vec_elems_in_expr(&func.body, &raw_type_defs, &mut struct_vec_elems);
            let params = func
                .params
                .iter()
                .map(|p| NativeType::parse(p, &raw_type_defs))
                .collect();
            let ret = NativeType::parse(&func.ret_type, &raw_type_defs);
            func_sigs.insert(func.name.clone(), (params, ret));
            if !is_extern_import_body(&func.body) {
                defined_local_funcs.insert(func.name.clone());
            }
        }
    }

    ModuleCtx {
        type_defs,
        raw_type_defs,
        func_sigs,
        func_ret_vec_elem,
        struct_vec_elems,
        defined_local_funcs,
    }
}

fn emit_linear_mem_runtime_rust(src: &mut String) {
    writeln!(
        src,
        "static AXIOM_LINEAR_MEM: std::sync::OnceLock<std::sync::Mutex<Vec<u64>>> = std::sync::OnceLock::new();"
    )
    .unwrap();
    writeln!(
        src,
        "static AXIOM_RO_SLICE_MEM: std::sync::OnceLock<std::sync::Mutex<Vec<u64>>> = std::sync::OnceLock::new();"
    )
    .unwrap();
    writeln!(src).unwrap();
    writeln!(src, "#[inline]").unwrap();
    writeln!(
        src,
        "fn __axiom_linear_mem() -> &'static std::sync::Mutex<Vec<u64>> {{"
    )
    .unwrap();
    writeln!(
        src,
        "    AXIOM_LINEAR_MEM.get_or_init(|| std::sync::Mutex::new(vec![0u64; 65_536]))"
    )
    .unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline]").unwrap();
    writeln!(
        src,
        "fn __axiom_ro_slice_mem() -> &'static std::sync::Mutex<Vec<u64>> {{"
    )
    .unwrap();
    writeln!(
        src,
        "    AXIOM_RO_SLICE_MEM.get_or_init(|| std::sync::Mutex::new(Vec::new()))"
    )
    .unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline]").unwrap();
    writeln!(src, "fn __axiom_mem_load_u64(idx: u64) -> u64 {{").unwrap();
    writeln!(
        src,
        "    let mem = __axiom_linear_mem().lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(src, "    mem[(idx as usize) & 65_535]").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline]").unwrap();
    writeln!(src, "fn __axiom_mem_store_u64(idx: u64, val: u64) -> u64 {{").unwrap();
    writeln!(
        src,
        "    let mut mem = __axiom_linear_mem().lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(src, "    mem[(idx as usize) & 65_535] = val;").unwrap();
    writeln!(src, "    val").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline]").unwrap();
    writeln!(src, "fn __axiom_mem_load_u8(addr: u64) -> u64 {{").unwrap();
    writeln!(src, "    let byte_idx = (addr as usize) & 524_287;").unwrap();
    writeln!(src, "    let word_idx = byte_idx >> 3;").unwrap();
    writeln!(src, "    let shift = ((byte_idx & 7) as u32) * 8;").unwrap();
    writeln!(
        src,
        "    let mem = __axiom_linear_mem().lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(src, "    (mem[word_idx] >> shift) & 0xFF").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline]").unwrap();
    writeln!(
        src,
        "fn __axiom_mem_store_u8(addr: u64, byte: u64) -> u64 {{"
    )
    .unwrap();
    writeln!(src, "    let b = byte & 0xFF;").unwrap();
    writeln!(src, "    let byte_idx = (addr as usize) & 524_287;").unwrap();
    writeln!(src, "    let word_idx = byte_idx >> 3;").unwrap();
    writeln!(src, "    let shift = ((byte_idx & 7) as u32) * 8;").unwrap();
    writeln!(src, "    let mask = !(0xFFu64 << shift);").unwrap();
    writeln!(
        src,
        "    let mut mem = __axiom_linear_mem().lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(
        src,
        "    mem[word_idx] = (mem[word_idx] & mask) | (b << shift);"
    )
    .unwrap();
    writeln!(src, "    b").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(
        src,
        "pub extern \"C\" fn axiom_mem_write_u64(idx: u64, val: u64) -> u64 {{"
    )
    .unwrap();
    writeln!(src, "    __axiom_mem_store_u64(idx, val)").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(src, "pub extern \"C\" fn axiom_mem_read_u64(idx: u64) -> u64 {{").unwrap();
    writeln!(src, "    __axiom_mem_load_u64(idx)").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline]").unwrap();
    writeln!(src, "fn __axiom_mem_load_f64(idx: u64) -> f64 {{").unwrap();
    writeln!(src, "    f64::from_bits(__axiom_mem_load_u64(idx))").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline]").unwrap();
    writeln!(src, "fn __axiom_mem_store_f64(idx: u64, val: f64) -> f64 {{").unwrap();
    writeln!(src, "    let _ = __axiom_mem_store_u64(idx, val.to_bits());").unwrap();
    writeln!(src, "    val").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline]").unwrap();
    writeln!(src, "fn __axiom_mem_load_f32(idx: u64) -> f32 {{").unwrap();
    writeln!(src, "    f32::from_bits(__axiom_mem_load_u64(idx) as u32)").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline]").unwrap();
    writeln!(src, "fn __axiom_mem_store_f32(idx: u64, val: f32) -> f32 {{").unwrap();
    writeln!(src, "    let _ = __axiom_mem_store_u64(idx, val.to_bits() as u64);").unwrap();
    writeln!(src, "    val").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline]").unwrap();
    writeln!(src, "fn __axiom_slice_load_f32(idx: u64, len: u64) -> f32 {{").unwrap();
    writeln!(src, "    if idx < len {{").unwrap();
    writeln!(src, "        {{").unwrap();
    writeln!(
        src,
        "            let ro = __axiom_ro_slice_mem().lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(src, "            if !ro.is_empty() {{").unwrap();
    writeln!(
        src,
        "                return match usize::try_from(idx) {{"
    )
    .unwrap();
    writeln!(
        src,
        "                    Ok(i) if i < ro.len() => f32::from_bits(ro[i] as u32),"
    )
    .unwrap();
    writeln!(src, "                    _ => 0.0_f32,").unwrap();
    writeln!(src, "                }};").unwrap();
    writeln!(src, "            }}").unwrap();
    writeln!(src, "        }}").unwrap();
    writeln!(src, "        __axiom_mem_load_f32(idx)").unwrap();
    writeln!(src, "    }} else {{").unwrap();
    writeln!(src, "        0.0_f32").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline]").unwrap();
    writeln!(src, "fn __axiom_slice_load_f64(idx: u64, len: u64) -> f64 {{").unwrap();
    writeln!(src, "    if idx < len {{").unwrap();
    writeln!(src, "        {{").unwrap();
    writeln!(
        src,
        "            let ro = __axiom_ro_slice_mem().lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(src, "            if !ro.is_empty() {{").unwrap();
    writeln!(
        src,
        "                return match usize::try_from(idx) {{"
    )
    .unwrap();
    writeln!(
        src,
        "                    Ok(i) if i < ro.len() => f64::from_bits(ro[i]),"
    )
    .unwrap();
    writeln!(src, "                    _ => 0.0_f64,").unwrap();
    writeln!(src, "                }};").unwrap();
    writeln!(src, "            }}").unwrap();
    writeln!(src, "        }}").unwrap();
    writeln!(src, "        __axiom_mem_load_f64(idx)").unwrap();
    writeln!(src, "    }} else {{").unwrap();
    writeln!(src, "        0.0_f64").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(src, "pub extern \"C\" fn axiom_ro_slice_resize(len: u64) -> u64 {{").unwrap();
    writeln!(src, "    let clamped = len.min(33_554_432);").unwrap();
    writeln!(src, "    let n = clamped as usize;").unwrap();
    writeln!(
        src,
        "    let mut ro = __axiom_ro_slice_mem().lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(src, "    ro.clear();").unwrap();
    writeln!(src, "    ro.resize(n, 0u64);").unwrap();
    writeln!(src, "    n as u64").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(
        src,
        "pub extern \"C\" fn axiom_ro_slice_write_u64(idx: u64, val: u64) -> u64 {{"
    )
    .unwrap();
    writeln!(
        src,
        "    let mut ro = __axiom_ro_slice_mem().lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(src, "    if let Ok(i) = usize::try_from(idx) {{").unwrap();
    writeln!(src, "        if i < ro.len() {{").unwrap();
    writeln!(src, "            ro[i] = val;").unwrap();
    writeln!(src, "        }}").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "    val").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(
        src,
        "pub extern \"C\" fn axiom_ro_slice_write_chunk8_u64(base_idx: u64, w0: u64, w1: u64, w2: u64, w3: u64, w4: u64, w5: u64, w6: u64, w7: u64) -> u64 {{"
    )
    .unwrap();
    writeln!(
        src,
        "    let mut ro = __axiom_ro_slice_mem().lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(src, "    let words = [w0, w1, w2, w3, w4, w5, w6, w7];").unwrap();
    writeln!(src, "    if let Ok(base) = usize::try_from(base_idx) {{").unwrap();
    writeln!(src, "        let len = ro.len();").unwrap();
    writeln!(src, "        if base < len {{").unwrap();
    writeln!(src, "            let count = (len - base).min(8);").unwrap();
    writeln!(
        src,
        "            ro[base..base + count].copy_from_slice(&words[..count]);"
    )
    .unwrap();
    writeln!(src, "            return count as u64;").unwrap();
    writeln!(src, "        }}").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "    0u64").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(src, "pub extern \"C\" fn axiom_ro_slice_clear() -> u64 {{").unwrap();
    writeln!(
        src,
        "    let mut ro = __axiom_ro_slice_mem().lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(src, "    ro.clear();").unwrap();
    writeln!(src, "    0u64").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(src, "pub extern \"C\" fn axiom_mem_reset() -> u64 {{").unwrap();
    writeln!(
        src,
        "    let mut mem = __axiom_linear_mem().lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(src, "    mem.fill(0u64);").unwrap();
    writeln!(src, "    0u64").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src).unwrap();
}

fn collect_expr_rust_math_helpers(expr: &WireExpr, used: &mut BTreeSet<&'static str>) {
    match expr {
        WireExpr::Call(callee, args) => {
            match callee.as_str() {
                "sin_f64" | "sin_f32" => {
                    used.insert("trig_poly");
                    used.insert("sin_f64");
                }
                "cos_f64" | "cos_f32" => {
                    used.insert("trig_poly");
                    used.insert("cos_f64");
                }
                "exp_f64" | "exp_f32" => {
                    used.insert("exp_f64");
                }
                "pack_bgra8_f32" => {
                    used.insert("pack_bgra8_f32");
                }
                _ => {}
            }
            for a in args {
                collect_expr_rust_math_helpers(a, used);
            }
        }
        WireExpr::Let(a, b) | WireExpr::LetMut(a, b) | WireExpr::AssignMut(_, a, b) => {
            collect_expr_rust_math_helpers(a, used);
            collect_expr_rust_math_helpers(b, used);
        }
        WireExpr::Gamma(c, t, e) => {
            collect_expr_rust_math_helpers(c, used);
            collect_expr_rust_math_helpers(t, used);
            collect_expr_rust_math_helpers(e, used);
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => {
            collect_expr_rust_math_helpers(l, used);
            collect_expr_rust_math_helpers(r, used);
        }
        WireExpr::Unary(_, inner)
        | WireExpr::Ret(inner)
        | WireExpr::FieldAccess(inner, _)
        | WireExpr::RegionScope(_, inner) => collect_expr_rust_math_helpers(inner, used),
        WireExpr::Block(items)
        | WireExpr::Reuse(_, _, items)
        | WireExpr::RegionAlloc(_, _, items) => {
            for item in items {
                collect_expr_rust_math_helpers(item, used);
            }
        }
        WireExpr::DialectOp { args, .. } => {
            for a in args {
                collect_expr_rust_math_helpers(a, used);
            }
        }
        _ => {}
    }
}

fn collect_module_rust_math_helpers(module: &WireModule, used: &mut BTreeSet<&'static str>) {
    for decl in &module.decls {
        if let WireDecl::Func(f) = decl {
            if !is_extern_import_body(&f.body) {
                collect_expr_rust_math_helpers(&f.body, used);
            }
        }
    }
}

fn emit_builtin_math_runtime_rust(src: &mut String, used: &BTreeSet<&'static str>) {
    if used.is_empty() {
        return;
    }
    if used.contains("trig_poly") {
        writeln!(src, "#[inline]").unwrap();
        writeln!(src, "fn __axiom_sin_poly_f64(r: f64) -> f64 {{").unwrap();
        writeln!(src, "    let r2 = r * r;").unwrap();
        writeln!(src, "    let mut p = f64::from_bits(0xBD6AE7F3E733B81Fu64) + r2 * f64::from_bits(0x3CE952C77030AD4Au64);").unwrap();
        writeln!(src, "    p = f64::from_bits(0x3DE6124613A86D09u64) + r2 * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0xBE5AE64567F544E4u64) + r2 * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0x3EC71DE3A556C734u64) + r2 * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0xBF2A01A01A01A01Au64) + r2 * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0x3F81111111111111u64) + r2 * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0xBFC5555555555555u64) + r2 * p;").unwrap();
        writeln!(src, "    r + r * (r2 * p)").unwrap();
        writeln!(src, "}}").unwrap();
        writeln!(src, "#[inline]").unwrap();
        writeln!(src, "fn __axiom_cos_poly_f64(r: f64) -> f64 {{").unwrap();
        writeln!(src, "    let r2 = r * r;").unwrap();
        writeln!(src, "    let r4 = r2 * r2;").unwrap();
        writeln!(src, "    let mut p = f64::from_bits(0x3D2AE7F3E733B81Fu64) + r2 * f64::from_bits(0xBCA6827863B97D97u64);").unwrap();
        writeln!(src, "    p = f64::from_bits(0xBDA93974A8C07C9Du64) + r2 * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0x3E21EED8EFF8D898u64) + r2 * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0xBE927E4FB7789F5Cu64) + r2 * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0x3EFA01A01A01A01Au64) + r2 * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0xBF56C16C16C16C17u64) + r2 * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0x3FA5555555555555u64) + r2 * p;").unwrap();
        writeln!(src, "    (1.0_f64 - 0.5_f64 * r2) + r4 * p").unwrap();
        writeln!(src, "}}").unwrap();
    }
    if used.contains("sin_f64") {
        writeln!(src, "#[inline]").unwrap();
        writeln!(src, "fn __axiom_sin_f64(x: f64) -> f64 {{").unwrap();
        writeln!(src, "    if x.is_nan() || x.abs() > 1.0e15_f64 {{ return 0.0_f64; }}").unwrap();
        writeln!(src, "    let kf = (x * f64::from_bits(0x3FE45F306DC9C883u64) + 0.5_f64).floor();").unwrap();
        writeln!(src, "    let q = (kf as i64) & 3;").unwrap();
        writeln!(src, "    let r = ((x - kf * f64::from_bits(0x3FF921FB54000000u64)) - kf * f64::from_bits(0x3E110B4610000000u64)) - kf * f64::from_bits(0x3C5A62633145C06Eu64);").unwrap();
        writeln!(src, "    match q {{ 0 => __axiom_sin_poly_f64(r), 1 => __axiom_cos_poly_f64(r), 2 => -__axiom_sin_poly_f64(r), _ => -__axiom_cos_poly_f64(r) }}").unwrap();
        writeln!(src, "}}").unwrap();
    }
    if used.contains("cos_f64") {
        writeln!(src, "#[inline]").unwrap();
        writeln!(src, "fn __axiom_cos_f64(x: f64) -> f64 {{").unwrap();
        writeln!(src, "    if x.is_nan() || x.abs() > 1.0e15_f64 {{ return 1.0_f64; }}").unwrap();
        writeln!(src, "    let kf = (x * f64::from_bits(0x3FE45F306DC9C883u64) + 0.5_f64).floor();").unwrap();
        writeln!(src, "    let q = (kf as i64) & 3;").unwrap();
        writeln!(src, "    let r = ((x - kf * f64::from_bits(0x3FF921FB54000000u64)) - kf * f64::from_bits(0x3E110B4610000000u64)) - kf * f64::from_bits(0x3C5A62633145C06Eu64);").unwrap();
        writeln!(src, "    match q {{ 0 => __axiom_cos_poly_f64(r), 1 => -__axiom_sin_poly_f64(r), 2 => -__axiom_cos_poly_f64(r), _ => __axiom_sin_poly_f64(r) }}").unwrap();
        writeln!(src, "}}").unwrap();
    }
    if used.contains("exp_f64") {
        writeln!(src, "#[inline]").unwrap();
        writeln!(src, "fn __axiom_exp_f64(x: f64) -> f64 {{").unwrap();
        writeln!(src, "    if x.is_nan() {{ return 1.0_f64; }}").unwrap();
        writeln!(src, "    if x < -708.0_f64 {{ return 0.0_f64; }}").unwrap();
        writeln!(src, "    let xc = if x > 709.0_f64 {{ 709.0_f64 }} else {{ x }};").unwrap();
        writeln!(src, "    let kf = (xc * f64::from_bits(0x3FF71547652B82FEu64) + 0.5_f64).floor();").unwrap();
        writeln!(src, "    let k = kf as i64;").unwrap();
        writeln!(src, "    let r = (xc - kf * f64::from_bits(0x3FE62E42FEFA0000u64)) - kf * f64::from_bits(0x3D7CF79ABC9E3B3Au64);").unwrap();
        writeln!(src, "    let r2 = r * r;").unwrap();
        writeln!(src, "    let mut p = f64::from_bits(0x3E21EED8EFF8D898u64) + r * f64::from_bits(0x3DE6124613A86D09u64);").unwrap();
        writeln!(src, "    p = f64::from_bits(0x3E5AE64567F544E4u64) + r * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0x3E927E4FB7789F5Cu64) + r * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0x3EC71DE3A556C734u64) + r * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0x3EFA01A01A01A01Au64) + r * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0x3F2A01A01A01A01Au64) + r * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0x3F56C16C16C16C17u64) + r * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0x3F81111111111111u64) + r * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0x3FA5555555555555u64) + r * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0x3FC5555555555555u64) + r * p;").unwrap();
        writeln!(src, "    p = f64::from_bits(0x3FE0000000000000u64) + r * p;").unwrap();
        writeln!(src, "    ((1.0_f64 + r) + r2 * p) * f64::from_bits(((k + 1023) as u64) << 52)").unwrap();
        writeln!(src, "}}").unwrap();
    }
    if used.contains("pack_bgra8_f32") {
        writeln!(src, "#[inline]").unwrap();
        writeln!(src, "fn __axiom_chan_u8(c: f32) -> u32 {{").unwrap();
        writeln!(src, "    let cl = if c > 0.0_f32 {{ if c < 1.0_f32 {{ c }} else {{ 1.0_f32 }} }} else {{ 0.0_f32 }};").unwrap();
        writeln!(src, "    let s = cl * 255.0_f32;").unwrap();
        writeln!(src, "    ((s + 8_388_608.0_f32) - 8_388_608.0_f32) as u32").unwrap();
        writeln!(src, "}}").unwrap();
        writeln!(src, "#[inline]").unwrap();
        writeln!(src, "fn __axiom_pack_bgra8_f32(r: f32, g: f32, b: f32, a: f32) -> u32 {{").unwrap();
        writeln!(src, "    (__axiom_chan_u8(a) << 24) | (__axiom_chan_u8(r) << 16) | (__axiom_chan_u8(g) << 8) | __axiom_chan_u8(b)").unwrap();
        writeln!(src, "}}").unwrap();
    }
    writeln!(src).unwrap();
}

fn emit_repr_c_struct_rust(src: &mut String, name: &str, fields: &[(String, NativeType)], indent: &str) {
    let rs_name = sanitize_rust_type_ident(name);
    writeln!(src, "{indent}#[repr(C)]").unwrap();
    writeln!(src, "{indent}#[derive(Clone, Copy, Debug, PartialEq)]").unwrap();
    writeln!(src, "{indent}pub struct {rs_name} {{").unwrap();
    if fields.is_empty() {
        writeln!(src, "{indent}    pub _pad: u8,").unwrap();
    } else {
        for (f_name, f_ty) in fields {
            writeln!(
                src,
                "{indent}    pub {}: {},",
                sanitize_rust_field_ident(f_name),
                f_ty.rust_type()
            )
            .unwrap();
        }
    }
    writeln!(src, "{indent}}}").unwrap();
    writeln!(src, "{indent}pub fn _ax_zero_{rs_name}() -> {rs_name} {{").unwrap();
    if fields.is_empty() {
        writeln!(src, "{indent}    {rs_name} {{ _pad: 0u8 }}").unwrap();
    } else {
        let inits: Vec<String> = fields
            .iter()
            .map(|(f_name, f_ty)| {
                format!(
                    "{}: {}",
                    sanitize_rust_field_ident(f_name),
                    f_ty.default_rust_expr()
                )
            })
            .collect();
        writeln!(src, "{indent}    {rs_name} {{ {} }}", inits.join(", ")).unwrap();
    }
    writeln!(src, "{indent}}}").unwrap();
    writeln!(src).unwrap();
}

fn emit_multi_slice_runtime_rust(src: &mut String) {
    writeln!(src, "pub struct AxiomSliceArena {{").unwrap();
    writeln!(src, "    pub active: usize,").unwrap();
    writeln!(src, "    pub slots: Vec<Vec<u64>>,").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "impl AxiomSliceArena {{").unwrap();
    writeln!(src, "    #[inline(always)]").unwrap();
    writeln!(src, "    pub fn active_slice(&self) -> &[Vec<u64>] {{").unwrap();
    writeln!(src, "        let n = self.active.min(self.slots.len());").unwrap();
    writeln!(src, "        &self.slots[..n]").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "    #[inline(always)]").unwrap();
    writeln!(src, "    pub fn active_mut(&mut self) -> &mut [Vec<u64>] {{").unwrap();
    writeln!(src, "        let n = self.active.min(self.slots.len());").unwrap();
    writeln!(src, "        &mut self.slots[..n]").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(
        src,
        "static AXIOM_SLICE_TABLE: std::sync::Mutex<AxiomSliceArena> = std::sync::Mutex::new(AxiomSliceArena {{ active: 0, slots: Vec::new() }});"
    )
    .unwrap();
    writeln!(src).unwrap();
    writeln!(src, "#[inline(always)]").unwrap();
    writeln!(
        src,
        "pub fn __axiom_fast_slice_read(slices: &[Vec<u64>], handle: u64, idx: u64) -> u64 {{"
    )
    .unwrap();
    writeln!(src, "    let slot_id = (handle >> 32) as usize;").unwrap();
    writeln!(src, "    let len = (handle & 0xFFFF_FFFF) as usize;").unwrap();
    writeln!(src, "    let i = idx as usize;").unwrap();
    writeln!(src, "    if i < len {{").unwrap();
    writeln!(src, "        if let Some(slot) = slices.get(slot_id) {{").unwrap();
    writeln!(src, "            if let Some(&v) = slot.get(i) {{").unwrap();
    writeln!(src, "                return v;").unwrap();
    writeln!(src, "            }}").unwrap();
    writeln!(src, "        }}").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "    0u64").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(always)]").unwrap();
    writeln!(
        src,
        "pub fn __axiom_fast_slice_write(slices: &mut [Vec<u64>], handle: u64, idx: u64, raw_bits: u64) {{"
    )
    .unwrap();
    writeln!(src, "    let slot_id = (handle >> 32) as usize;").unwrap();
    writeln!(src, "    let len = (handle & 0xFFFF_FFFF) as usize;").unwrap();
    writeln!(src, "    let i = idx as usize;").unwrap();
    writeln!(src, "    if i < len {{").unwrap();
    writeln!(src, "        if let Some(slot) = slices.get_mut(slot_id) {{").unwrap();
    writeln!(src, "            if let Some(dst) = slot.get_mut(i) {{").unwrap();
    writeln!(src, "                *dst = raw_bits;").unwrap();
    writeln!(src, "            }}").unwrap();
    writeln!(src, "        }}").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(src, "pub extern \"C\" fn axiom_slice_reset() {{").unwrap();
    writeln!(
        src,
        "    let mut tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(src, "    tbl.active = 0;").unwrap();
    writeln!(src, "    if tbl.slots.len() > 64 {{").unwrap();
    writeln!(src, "        tbl.slots.truncate(64);").unwrap();
    writeln!(src, "        tbl.slots.shrink_to(64);").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "    for s in &mut tbl.slots {{").unwrap();
    writeln!(src, "        if s.capacity() > 1_048_576 {{").unwrap();
    writeln!(src, "            s.clear();").unwrap();
    writeln!(src, "            s.shrink_to(65_536);").unwrap();
    writeln!(src, "        }}").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(src, "pub extern \"C\" fn axiom_slice_alloc(len: u64) -> u64 {{").unwrap();
    writeln!(src, "    let clamped = len.min(33_554_432);").unwrap();
    writeln!(src, "    let n = clamped as usize;").unwrap();
    writeln!(
        src,
        "    let mut tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(src, "    let slot_id = tbl.active;").unwrap();
    writeln!(src, "    if slot_id < tbl.slots.len() {{").unwrap();
    writeln!(src, "        let slot = &mut tbl.slots[slot_id];").unwrap();
    writeln!(src, "        slot.clear();").unwrap();
    writeln!(src, "        slot.resize(n, 0u64);").unwrap();
    writeln!(src, "    }} else {{").unwrap();
    writeln!(src, "        tbl.slots.push(vec![0u64; n]);").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "    tbl.active = slot_id + 1;").unwrap();
    writeln!(src, "    ((slot_id as u64) << 32) | (clamped & 0xFFFF_FFFF)").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(
        src,
        "pub extern \"C\" fn axiom_slice_write_u64(handle: u64, idx: u64, raw_bits: u64) {{"
    )
    .unwrap();
    writeln!(src, "    let mut tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());").unwrap();
    writeln!(src, "    __axiom_fast_slice_write(tbl.active_mut(), handle, idx, raw_bits);").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(
        src,
        "pub extern \"C\" fn axiom_slice_write_chunk8_u64(handle: u64, base_idx: u64, w0: u64, w1: u64, w2: u64, w3: u64, w4: u64, w5: u64, w6: u64, w7: u64) -> u64 {{"
    )
    .unwrap();
    writeln!(src, "    let slot_id = (handle >> 32) as usize;").unwrap();
    writeln!(src, "    let len = (handle & 0xFFFF_FFFF) as usize;").unwrap();
    writeln!(src, "    if let Ok(base) = usize::try_from(base_idx) {{").unwrap();
    writeln!(src, "        if base < len {{").unwrap();
    writeln!(
        src,
        "            let mut tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(src, "            if let Some(slot) = tbl.active_mut().get_mut(slot_id) {{").unwrap();
    writeln!(src, "                let eff_len = len.min(slot.len());").unwrap();
    writeln!(src, "                if base < eff_len {{").unwrap();
    writeln!(
        src,
        "                    let words = [w0, w1, w2, w3, w4, w5, w6, w7];"
    )
    .unwrap();
    writeln!(
        src,
        "                    let count = (eff_len - base).min(8);"
    )
    .unwrap();
    writeln!(
        src,
        "                    slot[base..base + count].copy_from_slice(&words[..count]);"
    )
    .unwrap();
    writeln!(src, "                    return count as u64;").unwrap();
    writeln!(src, "                }}").unwrap();
    writeln!(src, "            }}").unwrap();
    writeln!(src, "        }}").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "    0u64").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(
        src,
        "pub extern \"C\" fn axiom_slice_write_bytes4096_u8(handle: u64, base_idx: u64, block: &[u8; 4096], valid_len: u64) -> u64 {{"
    )
    .unwrap();
    writeln!(src, "    let slot_id = (handle >> 32) as usize;").unwrap();
    writeln!(src, "    let len = (handle & 0xFFFF_FFFF) as usize;").unwrap();
    writeln!(src, "    let req_valid = (valid_len as usize).min(4096);").unwrap();
    writeln!(src, "    if req_valid == 0 {{").unwrap();
    writeln!(src, "        return 0u64;").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "    if let Ok(base) = usize::try_from(base_idx) {{").unwrap();
    writeln!(src, "        if base < len {{").unwrap();
    writeln!(
        src,
        "            let mut tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(src, "            if let Some(slot) = tbl.active_mut().get_mut(slot_id) {{").unwrap();
    writeln!(src, "                let eff_len = len.min(slot.len());").unwrap();
    writeln!(src, "                if base < eff_len {{").unwrap();
    writeln!(
        src,
        "                    let count = (eff_len - base).min(req_valid);"
    )
    .unwrap();
    writeln!(
        src,
        "                    for (dst, &b) in slot[base..base + count].iter_mut().zip(block[..count].iter()) {{"
    )
    .unwrap();
    writeln!(src, "                        *dst = b as u64;").unwrap();
    writeln!(src, "                    }}").unwrap();
    writeln!(src, "                    return count as u64;").unwrap();
    writeln!(src, "                }}").unwrap();
    writeln!(src, "            }}").unwrap();
    writeln!(src, "        }}").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "    0u64").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(
        src,
        "pub extern \"C\" fn axiom_slice_write_block512_u64(handle: u64, base_idx: u64, block: &[u64; 512], valid_len: u64) -> u64 {{"
    )
    .unwrap();
    writeln!(src, "    let slot_id = (handle >> 32) as usize;").unwrap();
    writeln!(src, "    let len = (handle & 0xFFFF_FFFF) as usize;").unwrap();
    writeln!(src, "    let req_valid = (valid_len as usize).min(512);").unwrap();
    writeln!(src, "    if req_valid == 0 {{").unwrap();
    writeln!(src, "        return 0u64;").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "    if let Ok(base) = usize::try_from(base_idx) {{").unwrap();
    writeln!(src, "        if base < len {{").unwrap();
    writeln!(
        src,
        "            let mut tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(src, "            if let Some(slot) = tbl.active_mut().get_mut(slot_id) {{").unwrap();
    writeln!(src, "                let eff_len = len.min(slot.len());").unwrap();
    writeln!(src, "                if base < eff_len {{").unwrap();
    writeln!(
        src,
        "                    let count = (eff_len - base).min(req_valid);"
    )
    .unwrap();
    writeln!(
        src,
        "                    slot[base..base + count].copy_from_slice(&block[..count]);"
    )
    .unwrap();
    writeln!(src, "                    return count as u64;").unwrap();
    writeln!(src, "                }}").unwrap();
    writeln!(src, "            }}").unwrap();
    writeln!(src, "        }}").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "    0u64").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(
        src,
        "pub extern \"C\" fn axiom_slice_read_u64(handle: u64, idx: u64) -> u64 {{"
    )
    .unwrap();
    writeln!(src, "    let tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());").unwrap();
    writeln!(src, "    __axiom_fast_slice_read(tbl.active_slice(), handle, idx)").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(
        src,
        "pub extern \"C\" fn axiom_slice_read_block512_u64(handle: u64, base_idx: u64, out: &mut [u64; 512], valid_len: u64) -> u64 {{"
    )
    .unwrap();
    writeln!(src, "    let slot_id = (handle >> 32) as usize;").unwrap();
    writeln!(src, "    let len = (handle & 0xFFFF_FFFF) as usize;").unwrap();
    writeln!(src, "    let req_valid = (valid_len as usize).min(512);").unwrap();
    writeln!(src, "    if req_valid == 0 {{").unwrap();
    writeln!(src, "        return 0u64;").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "    if let Ok(base) = usize::try_from(base_idx) {{").unwrap();
    writeln!(src, "        if base < len {{").unwrap();
    writeln!(
        src,
        "            let tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());"
    )
    .unwrap();
    writeln!(src, "            if let Some(slot) = tbl.active_slice().get(slot_id) {{").unwrap();
    writeln!(src, "                let eff_len = len.min(slot.len());").unwrap();
    writeln!(src, "                if base < eff_len {{").unwrap();
    writeln!(
        src,
        "                    let count = (eff_len - base).min(req_valid);"
    )
    .unwrap();
    writeln!(
        src,
        "                    out[..count].copy_from_slice(&slot[base..base + count]);"
    )
    .unwrap();
    writeln!(src, "                    return count as u64;").unwrap();
    writeln!(src, "                }}").unwrap();
    writeln!(src, "            }}").unwrap();
    writeln!(src, "        }}").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "    0u64").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src).unwrap();
}

fn build_abi_metadata_json(
    root_module: &WireModule,
    all_modules: Option<&[(String, WireModule)]>,
) -> String {
    let mut seen_types = HashSet::new();
    let mut types_json = Vec::new();
    let mut push_typedefs = |m: &WireModule| {
        for decl in &m.decls {
            if let WireDecl::TypeDef { name, fields } = decl {
                if seen_types.insert(name.clone()) {
                    let f_arr: Vec<serde_json::Value> = fields
                        .iter()
                        .map(|(fnm, fty)| serde_json::json!([fnm, fty]))
                        .collect();
                    types_json.push(serde_json::json!({
                        "name": name,
                        "fields": f_arr,
                    }));
                }
            }
        }
    };
    if let Some(mods) = all_modules {
        for (_, m) in mods {
            push_typedefs(m);
        }
    }
    push_typedefs(root_module);

    let mut funcs_json = Vec::new();
    for decl in &root_module.decls {
        if let WireDecl::Func(func) = decl {
            if !is_extern_import_body(&func.body) {
                funcs_json.push(serde_json::json!({
                    "name": func.name,
                    "params": func.params,
                    "ret": func.ret_type,
                }));
            }
        }
    }
    serde_json::json!({
        "types": types_json,
        "functions": funcs_json,
    })
    .to_string()
}

fn emit_abi_metadata_exports_rust(src: &mut String, meta_json: &str) {
    writeln!(src, "static __AXIOM_ABI_META: &str = {meta_json:?};").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(src, "pub extern \"C\" fn __axiom_abi_meta_len() -> u64 {{").unwrap();
    writeln!(src, "    __AXIOM_ABI_META.len() as u64").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(
        src,
        "pub extern \"C\" fn __axiom_abi_meta_byte(idx: u64) -> u64 {{"
    )
    .unwrap();
    writeln!(src, "    match usize::try_from(idx) {{").unwrap();
    writeln!(
        src,
        "        Ok(i) => __AXIOM_ABI_META.as_bytes().get(i).copied().unwrap_or(0u8) as u64,"
    )
    .unwrap();
    writeln!(src, "        Err(_) => 0u64,").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src).unwrap();
}

/// Emits standalone `#![forbid(unsafe_code)]` Rust 2021 source for a post-Perceus `WireModule`.
pub fn emit_rust_source(module: &WireModule, is_bin: bool) -> Result<String, MlirError> {
    let ctx = build_module_ctx(module);
    let mut src = String::new();

    writeln!(src, "#![forbid(unsafe_code)]").unwrap();
    writeln!(
        src,
        "#![allow(unused_mut, unused_variables, unused_parens, dead_code, non_snake_case, non_camel_case_types, unreachable_code)]"
    )
    .unwrap();
    writeln!(src).unwrap();

    if module_uses_linear_mem(module) {
        emit_linear_mem_runtime_rust(&mut src);
    }
    let uses_multi_slices = module_uses_multi_slices(module);
    let uses_v70 = module_uses_v70_collections(module);
    if uses_multi_slices || uses_v70 {
        emit_multi_slice_runtime_rust(&mut src);
    }
    if uses_v70 {
        emit_v70_runtime_rust(&mut src);
    }
    let has_slice_ctx = uses_multi_slices && !uses_v70;
    if !is_bin {
        let meta_json = build_abi_metadata_json(module, None);
        emit_abi_metadata_exports_rust(&mut src, &meta_json);
    }
    let mut math_helpers = BTreeSet::new();
    collect_module_rust_math_helpers(module, &mut math_helpers);
    emit_builtin_math_runtime_rust(&mut src, &math_helpers);

    // Emit #[repr(C)] struct declarations in module topological order
    for decl in &module.decls {
        if let WireDecl::TypeDef { name, .. } = decl {
            if let Some(fields) = ctx.type_defs.get(name) {
                emit_repr_c_struct_rust(&mut src, name, fields, "");
            }
        }
    }
    if uses_v70 {
        emit_struct_vec_pools_rust(&mut src, &ctx.struct_vec_elems);
    }

    let mut zero_arg_entry: Option<(String, NativeType)> = None;

    for decl in &module.decls {
        if let WireDecl::Func(func) = decl {
            emit_rust_function(
                &mut src,
                func,
                &ctx,
                has_slice_ctx,
                uses_v70,
                &mut zero_arg_entry,
            )?;
        }
    }

    if is_bin {
        writeln!(src, "fn main() {{").unwrap();
        if let Some((impl_fn, ret_ty)) = zero_arg_entry {
            let bin_args = if has_slice_ctx { "&mut []" } else { "" };
            if ret_ty == NativeType::Unit {
                writeln!(src, "    {impl_fn}({bin_args});").unwrap();
            } else {
                writeln!(src, "    let res = {impl_fn}({bin_args});").unwrap();
                writeln!(src, "    println!(\"{{res:?}}\");").unwrap();
            }
        }
        writeln!(src, "}}").unwrap();
    }

    Ok(src)
}

/// Emits a single `#![forbid(unsafe_code)]` Rust 2021 crate linking multiple AXIOM modules
/// (`modules`) into internal `pub mod __axmod_<name>` submodules sharing one `AXIOM_LINEAR_MEM`
/// and exporting `root_module`'s public entrypoints as C-ABI functions.
pub fn emit_linked_rust_source(
    modules: &[(String, WireModule)],
    root_module: &str,
) -> Result<String, MlirError> {
    if modules.is_empty() {
        return Err(MlirError::Lowering(
            "emit_linked_rust_source requires at least one module".into(),
        ));
    }

    let mut seen_names = HashSet::new();
    let mut mod_ctxs: Vec<(String, &WireModule, ModuleCtx)> = Vec::with_capacity(modules.len());
    let mut linked_info_map: HashMap<String, LinkedModuleInfo> = HashMap::with_capacity(modules.len());

    for (mod_name, wire_mod) in modules {
        let trimmed = mod_name.trim();
        if trimmed.is_empty() {
            return Err(MlirError::Lowering(
                "Linked module name cannot be empty".into(),
            ));
        }
        if !seen_names.insert(trimmed.to_string()) {
            return Err(MlirError::Lowering(format!(
                "Duplicate module name '{trimmed}' in linked module set"
            )));
        }
        let ctx = build_module_ctx(wire_mod);
        let rust_mod_ident = format!("__axmod_{}", sanitize_ident_chars(trimmed));
        let mut defined_funcs = HashMap::new();
        for decl in &wire_mod.decls {
            if let WireDecl::Func(func) = decl {
                if !is_extern_import_body(&func.body) {
                    if let Some((params, ret)) = ctx.func_sigs.get(&func.name).cloned() {
                        defined_funcs.insert(
                            func.name.clone(),
                            (sanitize_rust_fn_ident(&func.name), params, ret),
                        );
                    }
                }
            }
        }
        linked_info_map.insert(
            trimmed.to_string(),
            LinkedModuleInfo {
                rust_mod_ident,
                defined_funcs,
            },
        );
        mod_ctxs.push((trimmed.to_string(), wire_mod, ctx));
    }

    let Some((_, root_wire, root_ctx)) = mod_ctxs
        .iter()
        .find(|(n, _, _)| n == root_module.trim())
        .map(|(n, w, c)| (n.as_str(), *w, c))
    else {
        return Err(MlirError::Lowering(format!(
            "Root module '{root_module}' not found in linked module list"
        )));
    };

    let any_uses_mem = modules.iter().any(|(_, m)| module_uses_linear_mem(m));
    let any_uses_slices = modules.iter().any(|(_, m)| module_uses_multi_slices(m));
    let any_uses_v70 = modules.iter().any(|(_, m)| module_uses_v70_collections(m));
    let linked_has_slice_ctx = any_uses_slices && !any_uses_v70;

    // Determine shared vs conflicting TypeDef layouts across linked modules
    let mut typedef_layouts: BTreeMap<String, Vec<(String, NativeType)>> = BTreeMap::new();
    let mut conflicting_typedefs: HashSet<String> = HashSet::new();
    let mut ordered_shared_typedefs: Vec<String> = Vec::new();
    for (_, wire_mod, ctx) in &mod_ctxs {
        for decl in &wire_mod.decls {
            if let WireDecl::TypeDef { name, .. } = decl {
                if let Some(fields) = ctx.type_defs.get(name) {
                    if let Some(existing) = typedef_layouts.get(name) {
                        if existing != fields {
                            conflicting_typedefs.insert(name.clone());
                        }
                    } else {
                        typedef_layouts.insert(name.clone(), fields.clone());
                        ordered_shared_typedefs.push(name.clone());
                    }
                }
            }
        }
    }

    let mut src = String::new();
    writeln!(src, "#![forbid(unsafe_code)]").unwrap();
    writeln!(
        src,
        "#![allow(unused_mut, unused_variables, unused_parens, dead_code, non_snake_case, non_camel_case_types, unreachable_code)]"
    )
    .unwrap();
    writeln!(src).unwrap();

    if any_uses_mem {
        emit_linear_mem_runtime_rust(&mut src);
    }
    if any_uses_slices || any_uses_v70 {
        emit_multi_slice_runtime_rust(&mut src);
    }
    if any_uses_v70 {
        emit_v70_runtime_rust(&mut src);
    }
    let meta_json = build_abi_metadata_json(root_wire, Some(modules));
    emit_abi_metadata_exports_rust(&mut src, &meta_json);
    let mut math_helpers = BTreeSet::new();
    for (_, m) in modules {
        collect_module_rust_math_helpers(m, &mut math_helpers);
    }
    emit_builtin_math_runtime_rust(&mut src, &math_helpers);

    for td_name in &ordered_shared_typedefs {
        if !conflicting_typedefs.contains(td_name) {
            if let Some(fields) = typedef_layouts.get(td_name) {
                emit_repr_c_struct_rust(&mut src, td_name, fields, "");
            }
        }
    }
    if any_uses_v70 {
        let mut shared_vec_structs = BTreeSet::new();
        for (_, _, ctx) in &mod_ctxs {
            for s in &ctx.struct_vec_elems {
                if !conflicting_typedefs.contains(s) {
                    shared_vec_structs.insert(s.clone());
                }
            }
        }
        emit_struct_vec_pools_rust(&mut src, &shared_vec_structs);
    }

    for (mod_name, wire_mod, ctx) in &mod_ctxs {
        let mod_ident = format!("__axmod_{}", sanitize_ident_chars(mod_name));
        writeln!(src, "pub mod {mod_ident} {{").unwrap();
        writeln!(src, "    #[allow(unused_imports)]").unwrap();
        writeln!(src, "    use super::*;").unwrap();
        writeln!(src).unwrap();

        for decl in &wire_mod.decls {
            if let WireDecl::TypeDef { name, .. } = decl {
                if conflicting_typedefs.contains(name) {
                    if let Some(fields) = ctx.type_defs.get(name) {
                        emit_repr_c_struct_rust(&mut src, name, fields, "    ");
                    }
                }
            }
        }

        for decl in &wire_mod.decls {
            if let WireDecl::Func(func) = decl {
                emit_linked_submodule_function(
                    &mut src,
                    func,
                    ctx,
                    &linked_info_map,
                    linked_has_slice_ctx,
                    any_uses_v70,
                )?;
            }
        }

        writeln!(src, "}}").unwrap();
        writeln!(src).unwrap();
    }

    // Re-export any root-specific conflicting structs if needed by root extern "C" signatures
    let root_mod_ident = format!("__axmod_{}", sanitize_ident_chars(root_module.trim()));
    for decl in &root_wire.decls {
        if let WireDecl::TypeDef { name, .. } = decl {
            if conflicting_typedefs.contains(name) {
                let rs_name = sanitize_rust_type_ident(name);
                writeln!(src, "pub use {root_mod_ident}::{rs_name};").unwrap();
            }
        }
    }

    // Emit C-ABI exports at crate root forwarding to `__axmod_<root>::<fn>`
    for decl in &root_wire.decls {
        if let WireDecl::Func(func) = decl {
            if is_extern_import_body(&func.body) {
                continue;
            }
            let (param_tys, ret_ty) = root_ctx
                .func_sigs
                .get(&func.name)
                .cloned()
                .unwrap_or_else(|| (Vec::new(), NativeType::I64));
            let non_unit_params: Vec<(String, NativeType)> = param_tys
                .iter()
                .enumerate()
                .filter(|(_, t)| **t != NativeType::Unit)
                .map(|(i, t)| (format!("_ax_p{i}"), t.clone()))
                .collect();
            let rs_export_name = sanitize_rust_fn_ident(&func.name);
            let wrapper_params: String = non_unit_params
                .iter()
                .map(|(n, t)| format!("{n}: {}", t.rust_type()))
                .collect::<Vec<_>>()
                .join(", ");
            let mut forward_vec: Vec<&str> = Vec::with_capacity(non_unit_params.len() + 1);
            if linked_has_slice_ctx {
                forward_vec.push("_ax_slices");
            }
            for (n, _) in &non_unit_params {
                forward_vec.push(n.as_str());
            }
            let forward_args = forward_vec.join(", ");
            let ret_sig_str = if ret_ty == NativeType::Unit {
                String::new()
            } else {
                format!(" -> {}", ret_ty.rust_type())
            };
            writeln!(src, "#[inline(never)]").unwrap();
            writeln!(
                src,
                "pub extern \"C\" fn {rs_export_name}({wrapper_params}){ret_sig_str} {{"
            )
            .unwrap();
            if linked_has_slice_ctx {
                writeln!(
                    src,
                    "    let mut _ax_tbl_guard = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());"
                )
                .unwrap();
                writeln!(src, "    let _ax_slices = _ax_tbl_guard.active_mut();").unwrap();
            }
            writeln!(src, "    {root_mod_ident}::{rs_export_name}({forward_args})").unwrap();
            writeln!(src, "}}").unwrap();
            writeln!(src).unwrap();
        }
    }

    Ok(src)
}

fn emit_linked_submodule_function(
    src: &mut String,
    func: &WireFunc,
    ctx: &ModuleCtx,
    linked_modules: &HashMap<String, LinkedModuleInfo>,
    has_slice_ctx: bool,
    uses_v70: bool,
) -> Result<(), MlirError> {
    let (param_tys, ret_ty) = ctx
        .func_sigs
        .get(&func.name)
        .cloned()
        .unwrap_or_else(|| (Vec::new(), NativeType::I64));

    let mut non_unit_params = Vec::new();
    let mut scope = Vec::with_capacity(param_tys.len());

    for (i, p_ty) in param_tys.iter().enumerate() {
        if *p_ty == NativeType::Unit {
            scope.push(("()".to_string(), NativeType::Unit));
        } else {
            let p_name = format!("_ax_p{i}");
            non_unit_params.push((p_name.clone(), p_ty.clone()));
            scope.push((p_name, p_ty.clone()));
        }
    }

    let mut sig_parts: Vec<String> = Vec::with_capacity(non_unit_params.len() + 1);
    if has_slice_ctx {
        sig_parts.push("_ax_slices: &mut [Vec<u64>]".to_string());
    }
    for (n, t) in &non_unit_params {
        sig_parts.push(format!("mut {n}: {}", t.rust_type()));
    }
    let param_sig_str = sig_parts.join(", ");

    let ret_sig_str = if ret_ty == NativeType::Unit {
        String::new()
    } else {
        format!(" -> {}", ret_ty.rust_type())
    };

    if is_extern_import_body(&func.body) {
        if is_wasm_mem_intrinsic(&func.name)
            || is_builtin_intrinsic(&func.name)
            || split_wasm_import_symbol(&func.name).is_some()
        {
            return Ok(());
        }
        let stub_name = format!("_ax_stub_{}", sanitize_ident_chars(&func.name));
        writeln!(src, "    #[inline]").unwrap();
        writeln!(src, "    fn {stub_name}({param_sig_str}){ret_sig_str} {{").unwrap();
        if ret_ty != NativeType::Unit {
            writeln!(src, "        {}", ret_ty.default_rust_expr()).unwrap();
        }
        writeln!(src, "    }}").unwrap();
        writeln!(src).unwrap();
        return Ok(());
    }

    let has_ui = func
        .params
        .iter()
        .zip(param_tys.iter())
        .any(|(raw, t)| !is_slice_type(raw) && t.is_unsigned())
        || ret_ty.is_unsigned();
    let has_si = param_tys.iter().any(NativeType::is_signed) || ret_ty.is_signed();
    let default_lit_int_ty = if has_si && !has_ui {
        NativeType::I64
    } else {
        NativeType::U64
    };

    let mut vec_elem_by_ident = HashMap::new();
    for (i, raw_p) in func.params.iter().enumerate() {
        if let Some((_, elem_ty)) = parse_vec_type(raw_p) {
            vec_elem_by_ident.insert(
                format!("_ax_p{i}"),
                NativeType::parse(&elem_ty, &ctx.raw_type_defs),
            );
        }
    }

    let mut state = FuncEmitState {
        ctx,
        linked_modules: Some(linked_modules),
        in_submodule: true,
        has_slice_ctx,
        uses_v70,
        vec_elem_by_ident,
        ret_ty: ret_ty.clone(),
        default_lit_int_ty,
        next_var_id: 0,
    };

    let body_low = emit_rust_expr(&func.body, &mut scope, &mut state, Some(&ret_ty))?;
    let body_final = coerce_expr(&body_low.code, &body_low.ty, &ret_ty);
    let rs_fn_name = sanitize_rust_fn_ident(&func.name);

    writeln!(src, "    #[inline]").unwrap();
    writeln!(src, "    pub fn {rs_fn_name}({param_sig_str}){ret_sig_str} {{").unwrap();
    writeln!(src, "        {body_final}").unwrap();
    writeln!(src, "    }}").unwrap();
    writeln!(src).unwrap();
    Ok(())
}

fn emit_rust_function(
    src: &mut String,
    func: &WireFunc,
    ctx: &ModuleCtx,
    has_slice_ctx: bool,
    uses_v70: bool,
    zero_arg_entry: &mut Option<(String, NativeType)>,
) -> Result<(), MlirError> {
    let (param_tys, ret_ty) = ctx
        .func_sigs
        .get(&func.name)
        .cloned()
        .unwrap_or_else(|| (Vec::new(), NativeType::I64));

    let impl_name = format!("_ax_impl_{}", sanitize_ident_chars(&func.name));
    let mut non_unit_params = Vec::new();
    let mut scope = Vec::with_capacity(param_tys.len());

    for (i, p_ty) in param_tys.iter().enumerate() {
        if *p_ty == NativeType::Unit {
            scope.push(("()".to_string(), NativeType::Unit));
        } else {
            let p_name = format!("_ax_p{i}");
            non_unit_params.push((p_name.clone(), p_ty.clone()));
            scope.push((p_name, p_ty.clone()));
        }
    }

    let mut sig_parts: Vec<String> = Vec::with_capacity(non_unit_params.len() + 1);
    if has_slice_ctx {
        sig_parts.push("_ax_slices: &mut [Vec<u64>]".to_string());
    }
    for (n, t) in &non_unit_params {
        sig_parts.push(format!("mut {n}: {}", t.rust_type()));
    }
    let param_sig_str = sig_parts.join(", ");

    let ret_sig_str = if ret_ty == NativeType::Unit {
        String::new()
    } else {
        format!(" -> {}", ret_ty.rust_type())
    };

    if is_extern_import_body(&func.body) {
        if is_wasm_mem_intrinsic(&func.name) || is_builtin_intrinsic(&func.name) {
            return Ok(());
        }
        writeln!(src, "#[inline]").unwrap();
        writeln!(src, "fn {impl_name}({param_sig_str}){ret_sig_str} {{").unwrap();
        if ret_ty != NativeType::Unit {
            writeln!(src, "    {}", ret_ty.default_rust_expr()).unwrap();
        }
        writeln!(src, "}}").unwrap();
        writeln!(src).unwrap();
        return Ok(());
    }

    if non_unit_params.is_empty()
        && (func.name == "main" || func.name == "entry" || zero_arg_entry.is_none())
    {
        *zero_arg_entry = Some((impl_name.clone(), ret_ty.clone()));
    }

    let has_ui = func
        .params
        .iter()
        .zip(param_tys.iter())
        .any(|(raw, t)| !is_slice_type(raw) && t.is_unsigned())
        || ret_ty.is_unsigned();
    let has_si = param_tys.iter().any(NativeType::is_signed) || ret_ty.is_signed();
    let default_lit_int_ty = if has_si && !has_ui {
        NativeType::I64
    } else {
        NativeType::U64
    };

    let mut vec_elem_by_ident = HashMap::new();
    for (i, raw_p) in func.params.iter().enumerate() {
        if let Some((_, elem_ty)) = parse_vec_type(raw_p) {
            vec_elem_by_ident.insert(
                format!("_ax_p{i}"),
                NativeType::parse(&elem_ty, &ctx.raw_type_defs),
            );
        }
    }

    let mut state = FuncEmitState {
        ctx,
        linked_modules: None,
        in_submodule: false,
        has_slice_ctx,
        uses_v70,
        vec_elem_by_ident,
        ret_ty: ret_ty.clone(),
        default_lit_int_ty,
        next_var_id: 0,
    };

    let body_low = emit_rust_expr(&func.body, &mut scope, &mut state, Some(&ret_ty))?;
    let body_final = coerce_expr(&body_low.code, &body_low.ty, &ret_ty);

    writeln!(src, "#[inline]").unwrap();
    writeln!(src, "fn {impl_name}({param_sig_str}){ret_sig_str} {{").unwrap();
    writeln!(src, "    {body_final}").unwrap();
    writeln!(src, "}}").unwrap();

    let rs_export_name = sanitize_rust_fn_ident(&func.name);
    let wrapper_params: String = non_unit_params
        .iter()
        .map(|(n, t)| format!("{n}: {}", t.rust_type()))
        .collect::<Vec<_>>()
        .join(", ");
    let mut forward_vec: Vec<&str> = Vec::with_capacity(non_unit_params.len() + 1);
    if has_slice_ctx {
        forward_vec.push("_ax_slices");
    }
    for (n, _) in &non_unit_params {
        forward_vec.push(n.as_str());
    }
    let forward_args = forward_vec.join(", ");

    writeln!(src, "#[inline(never)]").unwrap();
    writeln!(
        src,
        "pub extern \"C\" fn {rs_export_name}({wrapper_params}){ret_sig_str} {{"
    )
    .unwrap();
    if has_slice_ctx {
        writeln!(
            src,
            "    let mut _ax_tbl_guard = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());"
        )
        .unwrap();
        writeln!(src, "    let _ax_slices = _ax_tbl_guard.active_mut();").unwrap();
    }
    writeln!(src, "    {impl_name}({forward_args})").unwrap();
    writeln!(src, "}}").unwrap();
    writeln!(src).unwrap();

    Ok(())
}

/// Emits a standard C99/C11 header (`<stem>.h`) declaring all `TypeDef` structs and exported functions
/// (auto-including `axiom_mem_*` staging helpers when `module` uses linear memory).
pub fn emit_c_header(module: &WireModule) -> String {
    emit_c_header_with_mem(module, module_uses_linear_mem(module))
}

/// Emits a C99/C11 header (`<stem>.h`) for a multi-module linked DAG rooted at `root_module`.
pub fn emit_c_header_for_modules(
    modules: &[(String, WireModule)],
    root_module: &str,
) -> Result<String, MlirError> {
    let (_, root_wire) = modules
        .iter()
        .find(|(n, _)| n.trim() == root_module.trim())
        .ok_or_else(|| {
            MlirError::Lowering(format!(
                "Root module '{root_module}' not found in linked module list"
            ))
        })?;
    let include_mem = modules.iter().any(|(_, m)| module_uses_linear_mem(m));
    let include_v70 = modules.iter().any(|(_, m)| module_uses_v70_collections(m));
    let include_slices = modules.iter().any(|(_, m)| module_uses_multi_slices(m)) || include_v70;
    Ok(emit_c_header_with_options(
        root_wire,
        include_mem,
        include_slices,
        include_v70,
    ))
}

/// Emits a C99/C11 header (`<stem>.h`) with explicit control over `axiom_mem_*` staging declarations.
pub fn emit_c_header_with_mem(module: &WireModule, include_linear_mem: bool) -> String {
    let include_v70 = module_uses_v70_collections(module);
    emit_c_header_with_options(
        module,
        include_linear_mem,
        module_uses_multi_slices(module) || include_v70,
        include_v70,
    )
}

fn emit_c_header_with_options(
    module: &WireModule,
    include_linear_mem: bool,
    include_multi_slices: bool,
    include_v70: bool,
) -> String {
    let ctx = build_module_ctx(module);
    let hash_hex = blake3::Hash::from_bytes(module.hash).to_hex();
    let guard_suffix: String = hash_hex.as_str()[..16].to_ascii_uppercase();
    let guard = format!("AXIOM_NATIVE_{guard_suffix}_H");

    let mut h = String::new();
    writeln!(h, "/* Generated by AXIOM Native Backend Compiler v1.2.0 */").unwrap();
    writeln!(h, "#ifndef {guard}").unwrap();
    writeln!(h, "#define {guard}").unwrap();
    writeln!(h).unwrap();
    writeln!(h, "#include <stdint.h>").unwrap();
    writeln!(h, "#include <stdbool.h>").unwrap();
    writeln!(h).unwrap();
    writeln!(h, "#ifdef __cplusplus").unwrap();
    writeln!(h, "extern \"C\" {{").unwrap();
    writeln!(h, "#endif").unwrap();
    writeln!(h).unwrap();

    for decl in &module.decls {
        if let WireDecl::TypeDef { name, .. } = decl {
            if let Some(fields) = ctx.type_defs.get(name) {
                let c_name = sanitize_c_ident(name);
                writeln!(h, "typedef struct {c_name} {{").unwrap();
                if fields.is_empty() {
                    writeln!(h, "    uint8_t _pad;").unwrap();
                } else {
                    for (f_name, f_ty) in fields {
                        writeln!(h, "    {} {};", f_ty.c_type(), sanitize_c_ident(f_name)).unwrap();
                    }
                }
                writeln!(h, "}} {c_name};").unwrap();
                writeln!(h).unwrap();
            }
        }
    }

    for decl in &module.decls {
        if let WireDecl::Func(func) = decl {
            if is_extern_import_body(&func.body) {
                continue;
            }
            let (param_tys, ret_ty) = ctx
                .func_sigs
                .get(&func.name)
                .cloned()
                .unwrap_or_else(|| (Vec::new(), NativeType::I64));
            let c_params: Vec<String> = param_tys
                .iter()
                .enumerate()
                .filter(|(_, t)| **t != NativeType::Unit)
                .map(|(i, t)| format!("{} arg{i}", t.c_type()))
                .collect();
            let params_str = if c_params.is_empty() {
                "void".to_string()
            } else {
                c_params.join(", ")
            };
            writeln!(
                h,
                "/* @axiom.fn_sig {} params=[{}] ret={} */",
                func.name,
                func.params.join(";"),
                func.ret_type
            )
            .unwrap();
            writeln!(h, "{} {}({params_str});", ret_ty.c_type(), func.name).unwrap();
        }
    }

    if include_linear_mem {
        writeln!(h).unwrap();
        writeln!(h, "uint64_t axiom_mem_write_u64(uint64_t idx, uint64_t val);").unwrap();
        writeln!(h, "uint64_t axiom_mem_read_u64(uint64_t idx);").unwrap();
        writeln!(h, "uint64_t axiom_mem_reset(void);").unwrap();
        writeln!(h, "uint64_t axiom_ro_slice_resize(uint64_t len);").unwrap();
        writeln!(h, "uint64_t axiom_ro_slice_write_u64(uint64_t idx, uint64_t val);").unwrap();
        writeln!(
            h,
            "uint64_t axiom_ro_slice_write_chunk8_u64(uint64_t base_idx, uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3, uint64_t w4, uint64_t w5, uint64_t w6, uint64_t w7);"
        )
        .unwrap();
        writeln!(h, "uint64_t axiom_ro_slice_clear(void);").unwrap();
    }

    if include_multi_slices {
        writeln!(h).unwrap();
        writeln!(h, "void axiom_slice_reset(void);").unwrap();
        writeln!(h, "uint64_t axiom_slice_alloc(uint64_t len);").unwrap();
        writeln!(
            h,
            "void axiom_slice_write_u64(uint64_t handle, uint64_t idx, uint64_t raw_bits);"
        )
        .unwrap();
        writeln!(
            h,
            "uint64_t axiom_slice_write_chunk8_u64(uint64_t handle, uint64_t base_idx, uint64_t w0, uint64_t w1, uint64_t w2, uint64_t w3, uint64_t w4, uint64_t w5, uint64_t w6, uint64_t w7);"
        )
        .unwrap();
        writeln!(
            h,
            "uint64_t axiom_slice_write_bytes4096_u8(uint64_t handle, uint64_t base_idx, const uint8_t block[4096], uint64_t valid_len);"
        )
        .unwrap();
        writeln!(
            h,
            "uint64_t axiom_slice_write_block512_u64(uint64_t handle, uint64_t base_idx, const uint64_t block[512], uint64_t valid_len);"
        )
        .unwrap();
        writeln!(h, "uint64_t axiom_slice_read_u64(uint64_t handle, uint64_t idx);").unwrap();
        writeln!(
            h,
            "uint64_t axiom_slice_read_block512_u64(uint64_t handle, uint64_t base_idx, uint64_t out[512], uint64_t valid_len);"
        )
        .unwrap();
    }

    if include_v70 {
        emit_v70_c_header_decls(&mut h);
    }

    writeln!(h).unwrap();
    writeln!(h, "#ifdef __cplusplus").unwrap();
    writeln!(h, "}}").unwrap();
    writeln!(h, "#endif").unwrap();
    writeln!(h).unwrap();
    writeln!(h, "#endif /* {guard} */").unwrap();
    h
}

/// Emits a ready-to-import Python `ctypes.CDLL` wrapper (`<stem>_ctypes.py`) for `module`
/// (auto-binding `axiom_mem_*` and `upload_u64_buffer`/`download_u64_buffer` when linear memory is used).
pub fn emit_python_ctypes_wrapper(module: &WireModule, lib_filename: &str) -> String {
    emit_python_ctypes_wrapper_with_mem(module, lib_filename, module_uses_linear_mem(module))
}

/// Emits a Python `ctypes.CDLL` wrapper (`<stem>_ctypes.py`) for a multi-module linked DAG rooted at `root_module`.
pub fn emit_python_ctypes_wrapper_for_modules(
    modules: &[(String, WireModule)],
    root_module: &str,
    lib_filename: &str,
) -> Result<String, MlirError> {
    let (_, root_wire) = modules
        .iter()
        .find(|(n, _)| n.trim() == root_module.trim())
        .ok_or_else(|| {
            MlirError::Lowering(format!(
                "Root module '{root_module}' not found in linked module list"
            ))
        })?;
    let include_mem = modules.iter().any(|(_, m)| module_uses_linear_mem(m));
    let include_v70 = modules.iter().any(|(_, m)| module_uses_v70_collections(m));
    let include_slices = modules.iter().any(|(_, m)| module_uses_multi_slices(m)) || include_v70;
    Ok(emit_python_ctypes_wrapper_with_options(
        root_wire,
        lib_filename,
        include_mem,
        include_slices,
        include_v70,
    ))
}

/// Emits a Python `ctypes.CDLL` wrapper (`<stem>_ctypes.py`) with explicit control over linear-memory staging helpers.
pub fn emit_python_ctypes_wrapper_with_mem(
    module: &WireModule,
    lib_filename: &str,
    include_linear_mem: bool,
) -> String {
    let include_v70 = module_uses_v70_collections(module);
    emit_python_ctypes_wrapper_with_options(
        module,
        lib_filename,
        include_linear_mem,
        module_uses_multi_slices(module) || include_v70,
        include_v70,
    )
}

fn emit_python_ctypes_wrapper_with_options(
    module: &WireModule,
    lib_filename: &str,
    include_linear_mem: bool,
    include_multi_slices: bool,
    include_v70: bool,
) -> String {
    let ctx = build_module_ctx(module);
    let mut py = String::new();

    writeln!(
        py,
        "\"\"\"Auto-generated AXIOM v1.2.0 Python ctypes FFI bindings.\"\"\""
    )
    .unwrap();
    writeln!(py, "from __future__ import annotations").unwrap();
    writeln!(py).unwrap();
    writeln!(py, "import ctypes").unwrap();
    writeln!(py, "import os").unwrap();
    writeln!(py, "import struct").unwrap();
    writeln!(py, "from pathlib import Path").unwrap();
    writeln!(py).unwrap();
    writeln!(py, "DEFAULT_LIB_FILENAME = {lib_filename:?}").unwrap();
    writeln!(
        py,
        "HAS_LINEAR_MEMORY = {}",
        if include_linear_mem { "True" } else { "False" }
    )
    .unwrap();
    writeln!(
        py,
        "HAS_SLICE_TABLE = {}",
        if include_multi_slices { "True" } else { "False" }
    )
    .unwrap();
    writeln!(py, "_CACHED_LIB: ctypes.CDLL | None = None").unwrap();
    writeln!(py).unwrap();

    for decl in &module.decls {
        if let WireDecl::TypeDef { name, .. } = decl {
            if let Some(fields) = ctx.type_defs.get(name) {
                let py_name = sanitize_py_ident(name);
                writeln!(py, "class {py_name}(ctypes.Structure):").unwrap();
                writeln!(py, "    _fields_ = [").unwrap();
                if fields.is_empty() {
                    writeln!(py, "        (\"_pad\", ctypes.c_uint8),").unwrap();
                } else {
                    for (f_name, f_ty) in fields {
                        writeln!(py, "        ({f_name:?}, {}),", f_ty.ctypes_type()).unwrap();
                    }
                }
                writeln!(py, "    ]").unwrap();
                writeln!(py).unwrap();
            }
        }
    }

    let mut exported_names = Vec::new();
    writeln!(py, "FUNCTION_SIGNATURES: dict[str, tuple[list[str], str]] = {{").unwrap();
    for decl in &module.decls {
        if let WireDecl::Func(func) = decl {
            if !is_extern_import_body(&func.body) {
                exported_names.push(func.name.clone());
                writeln!(
                    py,
                    "    {:?}: ({:?}, {:?}),",
                    func.name, func.params, func.ret_type
                )
                .unwrap();
            }
        }
    }
    writeln!(py, "}}").unwrap();
    writeln!(py, "EXPORTED_FUNCTIONS = {exported_names:?}").unwrap();
    writeln!(py).unwrap();

    writeln!(
        py,
        "def load_library(lib_path: str | os.PathLike[str] | None = None) -> ctypes.CDLL:"
    )
    .unwrap();
    writeln!(py, "    global _CACHED_LIB").unwrap();
    writeln!(py, "    if lib_path is None:").unwrap();
    writeln!(
        py,
        "        resolved = Path(__file__).resolve().parent / DEFAULT_LIB_FILENAME"
    )
    .unwrap();
    writeln!(py, "    else:").unwrap();
    writeln!(py, "        resolved = Path(lib_path).resolve()").unwrap();
    writeln!(py, "    lib = ctypes.CDLL(str(resolved))").unwrap();

    for decl in &module.decls {
        if let WireDecl::Func(func) = decl {
            if is_extern_import_body(&func.body) {
                continue;
            }
            let (param_tys, ret_ty) = ctx
                .func_sigs
                .get(&func.name)
                .cloned()
                .unwrap_or_else(|| (Vec::new(), NativeType::I64));
            let arg_ctypes: Vec<String> = param_tys
                .iter()
                .filter(|t| **t != NativeType::Unit)
                .map(NativeType::ctypes_type)
                .collect();
            writeln!(py, "    _fn = getattr(lib, {:?})", func.name).unwrap();
            writeln!(py, "    _fn.argtypes = [{}]", arg_ctypes.join(", ")).unwrap();
            writeln!(py, "    _fn.restype = {}", ret_ty.ctypes_type()).unwrap();
        }
    }

    if include_linear_mem {
        writeln!(
            py,
            "    lib.axiom_mem_write_u64.argtypes = [ctypes.c_uint64, ctypes.c_uint64]"
        )
        .unwrap();
        writeln!(py, "    lib.axiom_mem_write_u64.restype = ctypes.c_uint64").unwrap();
        writeln!(
            py,
            "    lib.axiom_mem_read_u64.argtypes = [ctypes.c_uint64]"
        )
        .unwrap();
        writeln!(py, "    lib.axiom_mem_read_u64.restype = ctypes.c_uint64").unwrap();
        writeln!(py, "    lib.axiom_mem_reset.argtypes = []").unwrap();
        writeln!(py, "    lib.axiom_mem_reset.restype = ctypes.c_uint64").unwrap();
        writeln!(py, "    if hasattr(lib, 'axiom_ro_slice_resize'):").unwrap();
        writeln!(
            py,
            "        lib.axiom_ro_slice_resize.argtypes = [ctypes.c_uint64]"
        )
        .unwrap();
        writeln!(
            py,
            "        lib.axiom_ro_slice_resize.restype = ctypes.c_uint64"
        )
        .unwrap();
        writeln!(
            py,
            "        lib.axiom_ro_slice_write_u64.argtypes = [ctypes.c_uint64, ctypes.c_uint64]"
        )
        .unwrap();
        writeln!(
            py,
            "        lib.axiom_ro_slice_write_u64.restype = ctypes.c_uint64"
        )
        .unwrap();
        writeln!(
            py,
            "        lib.axiom_ro_slice_write_chunk8_u64.argtypes = [ctypes.c_uint64] * 9"
        )
        .unwrap();
        writeln!(
            py,
            "        lib.axiom_ro_slice_write_chunk8_u64.restype = ctypes.c_uint64"
        )
        .unwrap();
        writeln!(py, "        lib.axiom_ro_slice_clear.argtypes = []").unwrap();
        writeln!(
            py,
            "        lib.axiom_ro_slice_clear.restype = ctypes.c_uint64"
        )
        .unwrap();
    }

    if include_multi_slices {
        writeln!(py, "    if hasattr(lib, 'axiom_slice_reset'):").unwrap();
        writeln!(py, "        lib.axiom_slice_reset.argtypes = []").unwrap();
        writeln!(py, "        lib.axiom_slice_reset.restype = None").unwrap();
        writeln!(
            py,
            "        lib.axiom_slice_alloc.argtypes = [ctypes.c_uint64]"
        )
        .unwrap();
        writeln!(
            py,
            "        lib.axiom_slice_alloc.restype = ctypes.c_uint64"
        )
        .unwrap();
        writeln!(
            py,
            "        lib.axiom_slice_write_u64.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64]"
        )
        .unwrap();
        writeln!(py, "        lib.axiom_slice_write_u64.restype = None").unwrap();
        writeln!(
            py,
            "        lib.axiom_slice_read_u64.argtypes = [ctypes.c_uint64, ctypes.c_uint64]"
        )
        .unwrap();
        writeln!(
            py,
            "        lib.axiom_slice_read_u64.restype = ctypes.c_uint64"
        )
        .unwrap();
        writeln!(
            py,
            "        if hasattr(lib, 'axiom_slice_write_chunk8_u64'):"
        )
        .unwrap();
        writeln!(
            py,
            "            lib.axiom_slice_write_chunk8_u64.argtypes = [ctypes.c_uint64] * 10"
        )
        .unwrap();
        writeln!(
            py,
            "            lib.axiom_slice_write_chunk8_u64.restype = ctypes.c_uint64"
        )
        .unwrap();
        writeln!(
            py,
            "        if hasattr(lib, 'axiom_slice_write_bytes4096_u8'):"
        )
        .unwrap();
        writeln!(
            py,
            "            lib.axiom_slice_write_bytes4096_u8.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64]"
        )
        .unwrap();
        writeln!(
            py,
            "            lib.axiom_slice_write_bytes4096_u8.restype = ctypes.c_uint64"
        )
        .unwrap();
        writeln!(
            py,
            "        if hasattr(lib, 'axiom_slice_write_block512_u64'):"
        )
        .unwrap();
        writeln!(
            py,
            "            lib.axiom_slice_write_block512_u64.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64]"
        )
        .unwrap();
        writeln!(
            py,
            "            lib.axiom_slice_write_block512_u64.restype = ctypes.c_uint64"
        )
        .unwrap();
        writeln!(
            py,
            "        if hasattr(lib, 'axiom_slice_read_block512_u64'):"
        )
        .unwrap();
        writeln!(
            py,
            "            lib.axiom_slice_read_block512_u64.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64]"
        )
        .unwrap();
        writeln!(
            py,
            "            lib.axiom_slice_read_block512_u64.restype = ctypes.c_uint64"
        )
        .unwrap();
    }

    if include_v70 {
        emit_v70_ctypes_bindings(&mut py);
    }

    writeln!(py, "    _CACHED_LIB = lib").unwrap();
    writeln!(py, "    return lib").unwrap();
    writeln!(py).unwrap();

    writeln!(py, "def get_library() -> ctypes.CDLL:").unwrap();
    writeln!(py, "    global _CACHED_LIB").unwrap();
    writeln!(py, "    if _CACHED_LIB is None:").unwrap();
    writeln!(py, "        _CACHED_LIB = load_library()").unwrap();
    writeln!(py, "    return _CACHED_LIB").unwrap();
    writeln!(py).unwrap();

    for decl in &module.decls {
        if let WireDecl::Func(func) = decl {
            if is_extern_import_body(&func.body) {
                continue;
            }
            let (param_tys, _) = ctx
                .func_sigs
                .get(&func.name)
                .cloned()
                .unwrap_or_else(|| (Vec::new(), NativeType::I64));
            let py_fn_name = sanitize_py_ident(&func.name);
            let py_args: Vec<String> = param_tys
                .iter()
                .enumerate()
                .filter(|(_, t)| **t != NativeType::Unit)
                .map(|(i, _)| format!("arg{i}"))
                .collect();
            let args_joined = py_args.join(", ");
            writeln!(py, "def {py_fn_name}({args_joined}):").unwrap();
            writeln!(
                py,
                "    return getattr(get_library(), {:?})({args_joined})",
                func.name
            )
            .unwrap();
            writeln!(py).unwrap();
        }
    }

    if include_linear_mem {
        writeln!(py, "def axiom_mem_write_u64(idx: int, val: int) -> int:").unwrap();
        writeln!(
            py,
            "    return int(get_library().axiom_mem_write_u64(int(idx) & 0xFFFFFFFFFFFFFFFF, int(val) & 0xFFFFFFFFFFFFFFFF))"
        )
        .unwrap();
        writeln!(py).unwrap();
        writeln!(py, "def axiom_mem_read_u64(idx: int) -> int:").unwrap();
        writeln!(
            py,
            "    return int(get_library().axiom_mem_read_u64(int(idx) & 0xFFFFFFFFFFFFFFFF))"
        )
        .unwrap();
        writeln!(py).unwrap();
        writeln!(py, "def axiom_mem_reset() -> int:").unwrap();
        writeln!(py, "    return int(get_library().axiom_mem_reset())").unwrap();
        writeln!(py).unwrap();
        writeln!(py, "def upload_u64_buffer(offset: int, values) -> None:").unwrap();
        writeln!(py, "    lib = get_library()").unwrap();
        writeln!(py, "    write_fn = lib.axiom_mem_write_u64").unwrap();
        writeln!(py, "    base = int(offset)").unwrap();
        writeln!(py, "    for i, val in enumerate(values):").unwrap();
        writeln!(
            py,
            "        write_fn((base + i) & 0xFFFFFFFFFFFFFFFF, int(val) & 0xFFFFFFFFFFFFFFFF)"
        )
        .unwrap();
        writeln!(py).unwrap();
        writeln!(
            py,
            "def download_u64_buffer(offset: int, length: int) -> list[int]:"
        )
        .unwrap();
        writeln!(py, "    lib = get_library()").unwrap();
        writeln!(py, "    read_fn = lib.axiom_mem_read_u64").unwrap();
        writeln!(py, "    base = int(offset)").unwrap();
        writeln!(py, "    count = int(length)").unwrap();
        writeln!(
            py,
            "    return [int(read_fn((base + i) & 0xFFFFFFFFFFFFFFFF)) for i in range(count)]"
        )
        .unwrap();
        writeln!(py).unwrap();
        writeln!(py, "def axiom_ro_slice_resize(length: int) -> int:").unwrap();
        writeln!(
            py,
            "    return int(get_library().axiom_ro_slice_resize(int(length) & 0xFFFFFFFFFFFFFFFF))"
        )
        .unwrap();
        writeln!(py).unwrap();
        writeln!(py, "def axiom_ro_slice_write_u64(idx: int, val: int) -> int:").unwrap();
        writeln!(
            py,
            "    return int(get_library().axiom_ro_slice_write_u64(int(idx) & 0xFFFFFFFFFFFFFFFF, int(val) & 0xFFFFFFFFFFFFFFFF))"
        )
        .unwrap();
        writeln!(py).unwrap();
        writeln!(
            py,
            "def axiom_ro_slice_write_chunk8_u64(base_idx: int, w0: int, w1: int, w2: int, w3: int, w4: int, w5: int, w6: int, w7: int) -> int:"
        )
        .unwrap();
        writeln!(
            py,
            "    return int(get_library().axiom_ro_slice_write_chunk8_u64(int(base_idx) & 0xFFFFFFFFFFFFFFFF, int(w0) & 0xFFFFFFFFFFFFFFFF, int(w1) & 0xFFFFFFFFFFFFFFFF, int(w2) & 0xFFFFFFFFFFFFFFFF, int(w3) & 0xFFFFFFFFFFFFFFFF, int(w4) & 0xFFFFFFFFFFFFFFFF, int(w5) & 0xFFFFFFFFFFFFFFFF, int(w6) & 0xFFFFFFFFFFFFFFFF, int(w7) & 0xFFFFFFFFFFFFFFFF))"
        )
        .unwrap();
        writeln!(py).unwrap();
        writeln!(py, "def axiom_ro_slice_clear() -> int:").unwrap();
        writeln!(py, "    return int(get_library().axiom_ro_slice_clear())").unwrap();
        writeln!(py).unwrap();
        writeln!(py, "def upload_ro_slice_f64(values) -> int:").unwrap();
        writeln!(py, "    lib = get_library()").unwrap();
        writeln!(py, "    vals = list(values)").unwrap();
        writeln!(py, "    n = len(vals)").unwrap();
        writeln!(
            py,
            "    words = struct.unpack(f'<{{n}}Q', struct.pack(f'<{{n}}d', *vals)) if n > 0 else ()"
        )
        .unwrap();
        writeln!(py, "    actual = int(lib.axiom_ro_slice_resize(n))").unwrap();
        writeln!(py, "    chunk8 = lib.axiom_ro_slice_write_chunk8_u64").unwrap();
        writeln!(py, "    write1 = lib.axiom_ro_slice_write_u64").unwrap();
        writeln!(py, "    full = (actual // 8) * 8").unwrap();
        writeln!(py, "    for b in range(0, full, 8):").unwrap();
        writeln!(
            py,
            "        chunk8(b, words[b], words[b + 1], words[b + 2], words[b + 3], words[b + 4], words[b + 5], words[b + 6], words[b + 7])"
        )
        .unwrap();
        writeln!(py, "    for i in range(full, actual):").unwrap();
        writeln!(py, "        write1(i, words[i])").unwrap();
        writeln!(py, "    return actual").unwrap();
        writeln!(py).unwrap();
        writeln!(py, "def upload_ro_slice_f32(values) -> int:").unwrap();
        writeln!(py, "    lib = get_library()").unwrap();
        writeln!(py, "    vals = list(values)").unwrap();
        writeln!(py, "    n = len(vals)").unwrap();
        writeln!(
            py,
            "    words = struct.unpack(f'<{{n}}I', struct.pack(f'<{{n}}f', *vals)) if n > 0 else ()"
        )
        .unwrap();
        writeln!(py, "    actual = int(lib.axiom_ro_slice_resize(n))").unwrap();
        writeln!(py, "    chunk8 = lib.axiom_ro_slice_write_chunk8_u64").unwrap();
        writeln!(py, "    write1 = lib.axiom_ro_slice_write_u64").unwrap();
        writeln!(py, "    full = (actual // 8) * 8").unwrap();
        writeln!(py, "    for b in range(0, full, 8):").unwrap();
        writeln!(
            py,
            "        chunk8(b, words[b], words[b + 1], words[b + 2], words[b + 3], words[b + 4], words[b + 5], words[b + 6], words[b + 7])"
        )
        .unwrap();
        writeln!(py, "    for i in range(full, actual):").unwrap();
        writeln!(py, "        write1(i, words[i])").unwrap();
        writeln!(py, "    return actual").unwrap();
        writeln!(py).unwrap();
        writeln!(py, "def clear_ro_slice() -> None:").unwrap();
        writeln!(py, "    get_library().axiom_ro_slice_clear()").unwrap();
        writeln!(py).unwrap();
    }

    if include_multi_slices {
        writeln!(py, "def axiom_slice_reset() -> None:").unwrap();
        writeln!(py, "    get_library().axiom_slice_reset()").unwrap();
        writeln!(py).unwrap();
        writeln!(py, "def axiom_slice_alloc(length: int) -> int:").unwrap();
        writeln!(
            py,
            "    return int(get_library().axiom_slice_alloc(int(length) & 0xFFFFFFFFFFFFFFFF))"
        )
        .unwrap();
        writeln!(py).unwrap();
        writeln!(
            py,
            "def axiom_slice_write_u64(handle: int, idx: int, raw_bits: int) -> None:"
        )
        .unwrap();
        writeln!(
            py,
            "    get_library().axiom_slice_write_u64(int(handle) & 0xFFFFFFFFFFFFFFFF, int(idx) & 0xFFFFFFFFFFFFFFFF, int(raw_bits) & 0xFFFFFFFFFFFFFFFF)"
        )
        .unwrap();
        writeln!(py).unwrap();
        writeln!(
            py,
            "def axiom_slice_read_u64(handle: int, idx: int) -> int:"
        )
        .unwrap();
        writeln!(
            py,
            "    return int(get_library().axiom_slice_read_u64(int(handle) & 0xFFFFFFFFFFFFFFFF, int(idx) & 0xFFFFFFFFFFFFFFFF))"
        )
        .unwrap();
        writeln!(py).unwrap();
        writeln!(
            py,
            "def axiom_slice_write_bytes4096_u8(handle: int, base_idx: int, block_ptr, valid_len: int) -> int:"
        )
        .unwrap();
        writeln!(
            py,
            "    return int(get_library().axiom_slice_write_bytes4096_u8(int(handle) & 0xFFFFFFFFFFFFFFFF, int(base_idx) & 0xFFFFFFFFFFFFFFFF, block_ptr, int(valid_len) & 0xFFFFFFFFFFFFFFFF))"
        )
        .unwrap();
        writeln!(py).unwrap();
        writeln!(
            py,
            "def axiom_slice_write_block512_u64(handle: int, base_idx: int, block_ptr, valid_len: int) -> int:"
        )
        .unwrap();
        writeln!(
            py,
            "    return int(get_library().axiom_slice_write_block512_u64(int(handle) & 0xFFFFFFFFFFFFFFFF, int(base_idx) & 0xFFFFFFFFFFFFFFFF, block_ptr, int(valid_len) & 0xFFFFFFFFFFFFFFFF))"
        )
        .unwrap();
        writeln!(py).unwrap();
        writeln!(
            py,
            "def axiom_slice_read_block512_u64(handle: int, base_idx: int, out_ptr, valid_len: int) -> int:"
        )
        .unwrap();
        writeln!(
            py,
            "    return int(get_library().axiom_slice_read_block512_u64(int(handle) & 0xFFFFFFFFFFFFFFFF, int(base_idx) & 0xFFFFFFFFFFFFFFFF, out_ptr, int(valid_len) & 0xFFFFFFFFFFFFFFFF))"
        )
        .unwrap();
        writeln!(py).unwrap();
    }

    py
}

fn resolve_rustc_binary() -> (PathBuf, Option<PathBuf>) {
    if let Some(env_rustc) = std::env::var_os("RUSTC") {
        let p = PathBuf::from(env_rustc);
        if p.exists() {
            let parent = p.parent().map(Path::to_path_buf);
            return (p, parent);
        }
    }

    let home_dir = std::env::var_os("USERPROFILE").or_else(|| std::env::var_os("HOME"));
    if let Some(home) = home_dir {
        let cargo_bin = PathBuf::from(home).join(".cargo").join("bin");
        let candidate = if cfg!(target_os = "windows") {
            cargo_bin.join("rustc.exe")
        } else {
            cargo_bin.join("rustc")
        };
        if candidate.exists() {
            return (candidate, Some(cargo_bin));
        }
    }

    (PathBuf::from("rustc"), None)
}

fn build_rustc_command(rustc_bin: &Path, extra_path: Option<&Path>) -> Command {
    let mut cmd = Command::new(rustc_bin);
    if let Some(bin_dir) = extra_path {
        let current_path = std::env::var_os("PATH").unwrap_or_default();
        let mut paths = vec![bin_dir.to_path_buf()];
        paths.extend(std::env::split_paths(&current_path));
        if let Ok(joined) = std::env::join_paths(paths) {
            cmd.env("PATH", joined);
        }
    }
    cmd
}

fn create_unique_temp_dir(rust_src: &str) -> Result<TempDirGuard, MlirError> {
    let pid = std::process::id();
    let seq = NEXT_TEMP_ID.fetch_add(1, Ordering::Relaxed);
    let hash_hex = blake3::hash(rust_src.as_bytes()).to_hex();
    let dir = std::env::temp_dir().join(format!(
        "axiom_native_{pid}_{seq}_{}",
        &hash_hex.as_str()[..10]
    ));
    fs::create_dir_all(&dir).map_err(|e| {
        MlirError::Execution(format!(
            "Failed to create native build temp dir {}: {e}",
            dir.display()
        ))
    })?;
    Ok(TempDirGuard(dir))
}

fn parse_llvm_global_sym(after_at: &str) -> &str {
    if let Some(quoted) = after_at.strip_prefix('"') {
        quoted
            .split('"')
            .next()
            .unwrap_or("")
            .trim_start_matches("\\01")
    } else {
        after_at
            .split(|c: char| c == '(' || c.is_ascii_whitespace())
            .next()
            .unwrap_or("")
    }
}

fn matches_v0_crate_fn_symbol(sym: &str, crate_name: &str, rs_fn: &str) -> bool {
    let crate_seg = format!("_{}{crate_name}", crate_name.len());
    let Some(pos) = sym.find(&crate_seg) else {
        return false;
    };
    let rest = &sym[pos + crate_seg.len()..];
    let rest = rest.strip_prefix('_').unwrap_or(rest);
    let fn_seg = format!("{}{rs_fn}", rs_fn.len());
    let Some(suffix) = rest.strip_prefix(&fn_seg) else {
        return false;
    };
    suffix.is_empty() || (suffix.starts_with('B') && suffix.ends_with('_'))
}

fn extract_mangled_symbols_from_llvm_ir(
    ll_text: &str,
    crate_name: &str,
    rs_to_export: &HashMap<String, String>,
) -> Vec<(String, String)> {
    let mut pending_export: Option<String> = None;
    let mut discovered: BTreeMap<String, String> = BTreeMap::new();
    let mut all_defined_syms: Vec<String> = Vec::new();
    let prefix = format!("; {crate_name}::");

    for line in ll_text.lines() {
        let trimmed = line.trim();
        if let Some(rs_fn) = trimmed.strip_prefix(&prefix) {
            if let Some(orig_name) = rs_to_export.get(rs_fn.trim()) {
                pending_export = Some(orig_name.clone());
            } else {
                pending_export = None;
            }
            continue;
        }

        if trimmed.starts_with('@') && trimmed.contains(" alias ") {
            let sym = parse_llvm_global_sym(&trimmed[1..]);
            if !sym.is_empty() {
                all_defined_syms.push(sym.to_string());
            }
        } else if trimmed.starts_with("define ") {
            if let Some(at_pos) = trimmed.find('@') {
                let sym = parse_llvm_global_sym(&trimmed[at_pos + 1..]);
                if !sym.is_empty() {
                    all_defined_syms.push(sym.to_string());
                    if let Some(ref export_name) = pending_export {
                        discovered.insert(export_name.clone(), sym.to_string());
                    }
                }
            }
            pending_export = None;
        }
    }

    // Resolve any symbols merged by LLVM `MergeFunctions` (`@sym = hidden unnamed_addr alias ...`)
    for (rs_fn, export_name) in rs_to_export {
        if discovered.contains_key(export_name) {
            continue;
        }
        if let Some(sym) = all_defined_syms
            .iter()
            .find(|s| matches_v0_crate_fn_symbol(s, crate_name, rs_fn))
        {
            discovered.insert(export_name.clone(), sym.clone());
        }
    }

    discovered.into_iter().collect()
}

fn cdylib_output_filename(crate_name: &str) -> String {
    if cfg!(target_os = "windows") {
        format!("{crate_name}.dll")
    } else if cfg!(target_os = "macos") {
        format!("lib{crate_name}.dylib")
    } else {
        format!("lib{crate_name}.so")
    }
}

fn bin_output_filename(crate_name: &str) -> String {
    if cfg!(target_os = "windows") {
        format!("{crate_name}.exe")
    } else {
        crate_name.to_string()
    }
}

fn expr_has_perceus_ops(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::Dup(_) | WireExpr::Drop(_) | WireExpr::DropReuse(_) | WireExpr::Reuse(_, _, _) => {
            true
        }
        WireExpr::Let(a, b) | WireExpr::LetMut(a, b) | WireExpr::AssignMut(_, a, b) => {
            expr_has_perceus_ops(a) || expr_has_perceus_ops(b)
        }
        WireExpr::Gamma(c, t, e) => {
            expr_has_perceus_ops(c) || expr_has_perceus_ops(t) || expr_has_perceus_ops(e)
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => expr_has_perceus_ops(l) || expr_has_perceus_ops(r),
        WireExpr::Unary(_, inner)
        | WireExpr::Ret(inner)
        | WireExpr::FieldAccess(inner, _)
        | WireExpr::RegionScope(_, inner) => expr_has_perceus_ops(inner),
        WireExpr::Call(_, items)
        | WireExpr::Block(items)
        | WireExpr::RegionAlloc(_, _, items) => items.iter().any(expr_has_perceus_ops),
        WireExpr::DialectOp { args, .. } => args.iter().any(expr_has_perceus_ops),
        _ => false,
    }
}

fn prepare_module_for_native_codegen(module: &WireModule) -> Result<WireModule, MlirError> {
    let already_processed = module.decls.iter().any(|d| match d {
        WireDecl::Func(f) => !is_extern_import_body(&f.body) && expr_has_perceus_ops(&f.body),
        _ => false,
    });
    if already_processed {
        return Ok(module.clone());
    }

    let mut extern_stubs: Vec<(usize, WireDecl)> = Vec::new();
    let mut filtered_decls = Vec::with_capacity(module.decls.len());
    for (idx, decl) in module.decls.iter().enumerate() {
        if let WireDecl::Func(f) = decl {
            if is_extern_import_body(&f.body) {
                extern_stubs.push((idx, decl.clone()));
                continue;
            }
        }
        filtered_decls.push(decl.clone());
    }

    let mut working_module = WireModule {
        hash: module.hash,
        decls: filtered_decls,
    };
    axiom_perceus::pipeline::run_memory_passes(&mut working_module)
        .map_err(|e| MlirError::Memory(e.to_string()))?;

    for (idx, stub_decl) in extern_stubs {
        let insert_pos = idx.min(working_module.decls.len());
        working_module.decls.insert(insert_pos, stub_decl);
    }
    Ok(working_module)
}

fn insert_multi_slice_exports(rs_to_export: &mut HashMap<String, String>) {
    for sym in [
        "axiom_slice_reset",
        "axiom_slice_alloc",
        "axiom_slice_write_u64",
        "axiom_slice_write_chunk8_u64",
        "axiom_slice_write_bytes4096_u8",
        "axiom_slice_write_block512_u64",
        "axiom_slice_read_u64",
        "axiom_slice_read_block512_u64",
    ] {
        rs_to_export.insert(sym.to_string(), sym.to_string());
    }
}

fn insert_abi_meta_exports(rs_to_export: &mut HashMap<String, String>) {
    for sym in ["__axiom_abi_meta_len", "__axiom_abi_meta_byte"] {
        rs_to_export.insert(sym.to_string(), sym.to_string());
    }
}

fn insert_linear_mem_exports(rs_to_export: &mut HashMap<String, String>) {
    rs_to_export.insert(
        "axiom_mem_write_u64".to_string(),
        "axiom_mem_write_u64".to_string(),
    );
    rs_to_export.insert(
        "axiom_mem_read_u64".to_string(),
        "axiom_mem_read_u64".to_string(),
    );
    rs_to_export.insert("axiom_mem_reset".to_string(), "axiom_mem_reset".to_string());
    rs_to_export.insert(
        "axiom_ro_slice_resize".to_string(),
        "axiom_ro_slice_resize".to_string(),
    );
    rs_to_export.insert(
        "axiom_ro_slice_write_u64".to_string(),
        "axiom_ro_slice_write_u64".to_string(),
    );
    rs_to_export.insert(
        "axiom_ro_slice_write_chunk8_u64".to_string(),
        "axiom_ro_slice_write_chunk8_u64".to_string(),
    );
    rs_to_export.insert(
        "axiom_ro_slice_clear".to_string(),
        "axiom_ro_slice_clear".to_string(),
    );
}

fn compile_rust_cdylib_source(
    rust_src: &str,
    crate_name: &str,
    rs_to_export: &HashMap<String, String>,
) -> Result<Vec<u8>, MlirError> {
    let temp_guard = create_unique_temp_dir(rust_src)?;
    let dir = &temp_guard.0;

    let src_path = dir.join("lib.rs");
    fs::write(&src_path, rust_src).map_err(|e| {
        MlirError::Execution(format!("Failed to write temporary Rust source: {e}"))
    })?;

    let (rustc_bin, extra_path) = resolve_rustc_binary();
    let out_lib_path = dir.join(cdylib_output_filename(crate_name));

    if rs_to_export.is_empty() {
        let output = build_rustc_command(&rustc_bin, extra_path.as_deref())
            .arg("--edition=2021")
            .arg("--crate-name")
            .arg(crate_name)
            .arg("-C")
            .arg("opt-level=3")
            .arg("-C")
            .arg("panic=abort")
            .arg("--crate-type")
            .arg("cdylib")
            .arg(&src_path)
            .arg("-o")
            .arg(&out_lib_path)
            .output()
            .map_err(|e| MlirError::Execution(format!("Failed to invoke rustc: {e}")))?;

        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(MlirError::Execution(format!(
                "rustc cdylib compilation failed:\n{stderr}"
            )));
        }
    } else if cfg!(target_os = "windows") {
        let def_path = dir.join("exports.def");
        fs::write(&def_path, "EXPORTS\r\n").map_err(|e| {
            MlirError::Execution(format!("Failed to write initial exports.def: {e}"))
        })?;
        let def_link_arg = format!("link-arg=/DEF:{}", def_path.display());

        // Pass 1: Emit LLVM IR under identical cdylib flags to obtain exact v0 mangled symbol names
        let pass1 = build_rustc_command(&rustc_bin, extra_path.as_deref())
            .arg("--edition=2021")
            .arg("--crate-name")
            .arg(crate_name)
            .arg("-C")
            .arg("symbol-mangling-version=v0")
            .arg("-C")
            .arg("link-dead-code")
            .arg("-C")
            .arg("codegen-units=1")
            .arg("-C")
            .arg("opt-level=3")
            .arg("-C")
            .arg("panic=abort")
            .arg("--emit=llvm-ir,link")
            .arg("--crate-type")
            .arg("cdylib")
            .arg("-C")
            .arg(&def_link_arg)
            .arg(&src_path)
            .arg("--out-dir")
            .arg(dir)
            .output()
            .map_err(|e| MlirError::Execution(format!("Failed to invoke rustc (pass 1): {e}")))?;

        if !pass1.status.success() {
            let stderr = String::from_utf8_lossy(&pass1.stderr);
            return Err(MlirError::Execution(format!(
                "rustc cdylib pass 1 failed:\n{stderr}"
            )));
        }

        let ll_path = dir.join(format!("{crate_name}.ll"));
        let ll_text = fs::read_to_string(&ll_path).map_err(|e| {
            MlirError::Execution(format!("Failed to read emitted LLVM IR: {e}"))
        })?;
        let exports = extract_mangled_symbols_from_llvm_ir(&ll_text, crate_name, rs_to_export);

        let mut def_contents = String::from("EXPORTS\r\n");
        for (export_name, mangled_sym) in &exports {
            write!(def_contents, "  {export_name}={mangled_sym}\r\n").unwrap();
        }
        fs::write(&def_path, &def_contents).map_err(|e| {
            MlirError::Execution(format!("Failed to write populated exports.def: {e}"))
        })?;

        // Pass 2: Link final C-ABI DLL exporting every unmangled AXIOM function symbol
        let pass2 = build_rustc_command(&rustc_bin, extra_path.as_deref())
            .arg("--edition=2021")
            .arg("--crate-name")
            .arg(crate_name)
            .arg("-C")
            .arg("symbol-mangling-version=v0")
            .arg("-C")
            .arg("link-dead-code")
            .arg("-C")
            .arg("codegen-units=1")
            .arg("-C")
            .arg("opt-level=3")
            .arg("-C")
            .arg("panic=abort")
            .arg("--emit=llvm-ir,link")
            .arg("--crate-type")
            .arg("cdylib")
            .arg("-C")
            .arg(&def_link_arg)
            .arg(&src_path)
            .arg("--out-dir")
            .arg(dir)
            .output()
            .map_err(|e| MlirError::Execution(format!("Failed to invoke rustc (pass 2): {e}")))?;

        if !pass2.status.success() {
            let stderr = String::from_utf8_lossy(&pass2.stderr);
            return Err(MlirError::Execution(format!(
                "rustc cdylib pass 2 failed:\n{stderr}"
            )));
        }
    } else if cfg!(target_os = "macos") {
        let args_path = dir.join("linker.args");
        fs::write(&args_path, "").map_err(|e| {
            MlirError::Execution(format!("Failed to write initial linker.args: {e}"))
        })?;
        let link_arg = format!("link-arg=-Wl,@{}", args_path.display());

        let pass1 = build_rustc_command(&rustc_bin, extra_path.as_deref())
            .arg("--edition=2021")
            .arg("--crate-name")
            .arg(crate_name)
            .arg("-C")
            .arg("symbol-mangling-version=v0")
            .arg("-C")
            .arg("link-dead-code")
            .arg("-C")
            .arg("codegen-units=1")
            .arg("-C")
            .arg("opt-level=3")
            .arg("-C")
            .arg("panic=abort")
            .arg("--emit=llvm-ir,link")
            .arg("--crate-type")
            .arg("cdylib")
            .arg("-C")
            .arg(&link_arg)
            .arg(&src_path)
            .arg("--out-dir")
            .arg(dir)
            .output()
            .map_err(|e| MlirError::Execution(format!("Failed to invoke rustc (pass 1): {e}")))?;

        if !pass1.status.success() {
            let stderr = String::from_utf8_lossy(&pass1.stderr);
            return Err(MlirError::Execution(format!(
                "rustc cdylib pass 1 failed:\n{stderr}"
            )));
        }

        let ll_text = fs::read_to_string(dir.join(format!("{crate_name}.ll")))
            .map_err(|e| MlirError::Execution(format!("Failed to read emitted LLVM IR: {e}")))?;
        let exports = extract_mangled_symbols_from_llvm_ir(&ll_text, crate_name, rs_to_export);
        let mut alias_args = String::new();
        for (export_name, mangled_sym) in &exports {
            writeln!(alias_args, "-alias _{mangled_sym} _{export_name}").unwrap();
        }
        fs::write(&args_path, &alias_args).map_err(|e| {
            MlirError::Execution(format!("Failed to write populated linker.args: {e}"))
        })?;

        let pass2 = build_rustc_command(&rustc_bin, extra_path.as_deref())
            .arg("--edition=2021")
            .arg("--crate-name")
            .arg(crate_name)
            .arg("-C")
            .arg("symbol-mangling-version=v0")
            .arg("-C")
            .arg("link-dead-code")
            .arg("-C")
            .arg("codegen-units=1")
            .arg("-C")
            .arg("opt-level=3")
            .arg("-C")
            .arg("panic=abort")
            .arg("--emit=llvm-ir,link")
            .arg("--crate-type")
            .arg("cdylib")
            .arg("-C")
            .arg(&link_arg)
            .arg(&src_path)
            .arg("--out-dir")
            .arg(dir)
            .output()
            .map_err(|e| MlirError::Execution(format!("Failed to invoke rustc (pass 2): {e}")))?;

        if !pass2.status.success() {
            let stderr = String::from_utf8_lossy(&pass2.stderr);
            return Err(MlirError::Execution(format!(
                "rustc cdylib pass 2 failed:\n{stderr}"
            )));
        }
    } else {
        let lds_path = dir.join("exports.lds");
        fs::write(&lds_path, "").map_err(|e| {
            MlirError::Execution(format!("Failed to write initial exports.lds: {e}"))
        })?;
        let lds_arg = format!("link-arg=-Wl,{}", lds_path.display());

        let pass1 = build_rustc_command(&rustc_bin, extra_path.as_deref())
            .arg("--edition=2021")
            .arg("--crate-name")
            .arg(crate_name)
            .arg("-C")
            .arg("symbol-mangling-version=v0")
            .arg("-C")
            .arg("link-dead-code")
            .arg("-C")
            .arg("codegen-units=1")
            .arg("-C")
            .arg("opt-level=3")
            .arg("-C")
            .arg("panic=abort")
            .arg("--emit=llvm-ir,link")
            .arg("--crate-type")
            .arg("cdylib")
            .arg("-C")
            .arg(&lds_arg)
            .arg(&src_path)
            .arg("--out-dir")
            .arg(dir)
            .output()
            .map_err(|e| MlirError::Execution(format!("Failed to invoke rustc (pass 1): {e}")))?;

        if !pass1.status.success() {
            let stderr = String::from_utf8_lossy(&pass1.stderr);
            return Err(MlirError::Execution(format!(
                "rustc cdylib pass 1 failed:\n{stderr}"
            )));
        }

        let ll_text = fs::read_to_string(dir.join(format!("{crate_name}.ll")))
            .map_err(|e| MlirError::Execution(format!("Failed to read emitted LLVM IR: {e}")))?;
        let exports = extract_mangled_symbols_from_llvm_ir(&ll_text, crate_name, rs_to_export);
        let mut lds_contents = String::new();
        for (export_name, mangled_sym) in &exports {
            writeln!(lds_contents, "EXTERN({mangled_sym});").unwrap();
            writeln!(lds_contents, "{export_name} = {mangled_sym};").unwrap();
        }
        fs::write(&lds_path, &lds_contents).map_err(|e| {
            MlirError::Execution(format!("Failed to write populated exports.lds: {e}"))
        })?;

        let pass2 = build_rustc_command(&rustc_bin, extra_path.as_deref())
            .arg("--edition=2021")
            .arg("--crate-name")
            .arg(crate_name)
            .arg("-C")
            .arg("symbol-mangling-version=v0")
            .arg("-C")
            .arg("link-dead-code")
            .arg("-C")
            .arg("codegen-units=1")
            .arg("-C")
            .arg("opt-level=3")
            .arg("-C")
            .arg("panic=abort")
            .arg("--emit=llvm-ir,link")
            .arg("--crate-type")
            .arg("cdylib")
            .arg("-C")
            .arg(&lds_arg)
            .arg(&src_path)
            .arg("--out-dir")
            .arg(dir)
            .output()
            .map_err(|e| MlirError::Execution(format!("Failed to invoke rustc (pass 2): {e}")))?;

        if !pass2.status.success() {
            let stderr = String::from_utf8_lossy(&pass2.stderr);
            return Err(MlirError::Execution(format!(
                "rustc cdylib pass 2 failed:\n{stderr}"
            )));
        }
    }

    fs::read(&out_lib_path).map_err(|e| {
        MlirError::Execution(format!(
            "Failed to read compiled cdylib {}: {e}",
            out_lib_path.display()
        ))
    })
}

/// Compiles a post-Perceus `WireModule` into an optimized native shared library (`.dll`/`.so`/`.dylib`)
/// using `rustc --edition=2021 -C opt-level=3 -C panic=abort --crate-type cdylib`.
pub fn emit_native_cdylib(module: &WireModule) -> Result<(Vec<u8>, Option<String>), MlirError> {
    let rust_src = emit_rust_source(module, false)?;
    let mut rs_to_export = HashMap::new();
    for decl in &module.decls {
        if let WireDecl::Func(func) = decl {
            if !is_extern_import_body(&func.body) {
                rs_to_export.insert(sanitize_rust_fn_ident(&func.name), func.name.clone());
            }
        }
    }
    if module_uses_linear_mem(module) {
        insert_linear_mem_exports(&mut rs_to_export);
    }
    let uses_v70 = module_uses_v70_collections(module);
    if module_uses_multi_slices(module) || uses_v70 {
        insert_multi_slice_exports(&mut rs_to_export);
    }
    if uses_v70 {
        insert_v70_exports(&mut rs_to_export);
    }
    if !rs_to_export.is_empty() {
        insert_abi_meta_exports(&mut rs_to_export);
    }

    let bytes = compile_rust_cdylib_source(&rust_src, "axiom_native_mod", &rs_to_export)?;
    Ok((bytes, Some(rust_src)))
}

/// Compiles a multi-module AXIOM dependency DAG (`modules`) rooted at `root_module` into a single
/// `-O3` inlined native shared library (`.dll`/`.so`/`.dylib`) sharing one `#![forbid(unsafe_code)]`
/// `AXIOM_LINEAR_MEM` arena and exporting `root_module`'s public entrypoints.
pub fn compile_linked_native_cdylib(
    modules: &[(String, WireModule)],
    root_module: &str,
) -> Result<Vec<u8>, MlirError> {
    let mut prepared = Vec::with_capacity(modules.len());
    for (name, wire_mod) in modules {
        let ready = prepare_module_for_native_codegen(wire_mod)?;
        prepared.push((name.clone(), ready));
    }

    let rust_src = emit_linked_rust_source(&prepared, root_module)?;
    let (_, root_wire) = prepared
        .iter()
        .find(|(n, _)| n.trim() == root_module.trim())
        .ok_or_else(|| {
            MlirError::Lowering(format!(
                "Root module '{root_module}' not found in linked module list"
            ))
        })?;

    let mut rs_to_export = HashMap::new();
    for decl in &root_wire.decls {
        if let WireDecl::Func(func) = decl {
            if !is_extern_import_body(&func.body) {
                rs_to_export.insert(sanitize_rust_fn_ident(&func.name), func.name.clone());
            }
        }
    }
    if prepared.iter().any(|(_, m)| module_uses_linear_mem(m)) {
        insert_linear_mem_exports(&mut rs_to_export);
    }
    let any_v70 = prepared.iter().any(|(_, m)| module_uses_v70_collections(m));
    if prepared.iter().any(|(_, m)| module_uses_multi_slices(m)) || any_v70 {
        insert_multi_slice_exports(&mut rs_to_export);
    }
    if any_v70 {
        insert_v70_exports(&mut rs_to_export);
    }
    if !rs_to_export.is_empty() {
        insert_abi_meta_exports(&mut rs_to_export);
    }

    compile_rust_cdylib_source(&rust_src, "axiom_linked_mod", &rs_to_export)
}

/// Compiles a post-Perceus `WireModule` into an optimized native executable (`.exe`)
/// using `rustc --edition=2021 -C opt-level=3 -C panic=abort --crate-type bin`.
pub fn emit_native_bin(module: &WireModule) -> Result<(Vec<u8>, Option<String>), MlirError> {
    let rust_src = emit_rust_source(module, true)?;
    let temp_guard = create_unique_temp_dir(&rust_src)?;
    let dir = &temp_guard.0;

    let crate_name = "axiom_native_bin";
    let src_path = dir.join("main.rs");
    fs::write(&src_path, &rust_src).map_err(|e| {
        MlirError::Execution(format!("Failed to write temporary Rust source: {e}"))
    })?;

    let (rustc_bin, extra_path) = resolve_rustc_binary();
    let out_bin_path = dir.join(bin_output_filename(crate_name));

    let output = build_rustc_command(&rustc_bin, extra_path.as_deref())
        .arg("--edition=2021")
        .arg("--crate-name")
        .arg(crate_name)
        .arg("-C")
        .arg("opt-level=3")
        .arg("-C")
        .arg("panic=abort")
        .arg("--crate-type")
        .arg("bin")
        .arg(&src_path)
        .arg("-o")
        .arg(&out_bin_path)
        .output()
        .map_err(|e| MlirError::Execution(format!("Failed to invoke rustc for bin: {e}")))?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(MlirError::Execution(format!(
            "rustc bin compilation failed:\n{stderr}"
        )));
    }

    let bytes = fs::read(&out_bin_path).map_err(|e| {
        MlirError::Execution(format!(
            "Failed to read compiled binary {}: {e}",
            out_bin_path.display()
        ))
    })?;
    Ok((bytes, Some(rust_src)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use axiom_codec::isomorphism::debruijn::surface_to_wire;
    use axiom_codec::parser::parse_surface;

    #[test]
    fn test_v60_bulk_slice_abi_exports_forbid_unsafe_and_no_mangle() {
        let src = r#"mod bulk_slice_abi_unit
fn scan_and_flip(bytes_in: &[u8], words_io: &mut [u64]) -> u64 with [mem] {
  let nb = slice_len(bytes_in);
  let nw = slice_len(words_io);
  let b0 = if nb > 0 then { slice_get_u8(bytes_in, 0) } else { 0 };
  let _w = if nw > 0 then { slice_set_u64(words_io, 0, b0 + 7) } else { 0 };
  nb + nw
}
"#;
        let surf = parse_surface(src).expect("parse_surface must succeed");
        let wire = surface_to_wire(&surf).expect("surface_to_wire must succeed");
        let (dll_bytes, rust_src_opt) =
            emit_native_cdylib(&wire).expect("emit_native_cdylib must succeed");
        assert!(!dll_bytes.is_empty(), "compiled cdylib must not be empty");
        let rust_src = rust_src_opt.expect("emit_native_cdylib must return generated Rust source");
        assert!(rust_src.contains("#![forbid(unsafe_code)]"));
        assert!(
            !rust_src.contains("no_mangle"),
            "generated Rust cdylib must contain zero #[no_mangle] attributes"
        );
        let forbidden_kw = concat!("un", "safe");
        for tok in rust_src.split(|c: char| !c.is_ascii_alphanumeric() && c != '_') {
            assert_ne!(
                tok, forbidden_kw,
                "generated Rust cdylib must contain zero forbidden keyword tokens"
            );
        }
        for sym in [
            "axiom_slice_write_bytes4096_u8",
            "axiom_slice_write_block512_u64",
            "axiom_slice_read_block512_u64",
            "axiom_slice_write_chunk8_u64",
            "axiom_slice_read_u64",
        ] {
            assert!(rust_src.contains(sym), "missing {sym} in generated Rust");
        }
        let hdr = emit_c_header(&wire);
        let py_wrap = emit_python_ctypes_wrapper(&wire, "bulk_slice_abi_unit.dll");
        for sym in [
            "axiom_slice_write_bytes4096_u8",
            "axiom_slice_write_block512_u64",
            "axiom_slice_read_block512_u64",
        ] {
            assert!(hdr.contains(sym), "missing {sym} in C header");
            assert!(py_wrap.contains(sym), "missing {sym} in ctypes wrapper");
        }
    }
}
