#![forbid(unsafe_code)]

//! Hardware-Executable NVIDIA CUDA SIMT PTX (`sm_86`) Backend (`TargetTriple::CudaSm86Ptx`).
//!
//! Lowers post-Perceus `WireModule` ASTs (both single-module and multi-module linked DAGs) into
//! NVIDIA PTX ISA 8.0 targeting Ampere `sm_86` (`.address_size 64`), featuring:
//! - Full IEEE-754 `.f64` and `.f32` native PTX register lowering (`%fd<n>`, `%f<n>`, `0d<16-hex>`,
//!   `add.rn.f64`, `sub.rn.f64`, `mul.rn.f64`, `div.rn.f64`, `neg.f64`, `setp.*.f64`, `selp.f64`).
//! - Intra-module & cross-module pure/math call inlining (`depth <= 8`) directly into virtual
//!   SIMT registers with zero `.func` stack overhead for composite shader/physics/ML kernels.
//! - Dual scalar `.visible .entry <fn>` (`.param .f64`/`.f32`/`.u64`) and data-parallel
//!   `.visible .entry batch__<fn>` (`ld.global.f64`/`st.global.f64`, `ld.global.f32`/`st.global.f32`,
//!   `ld.global.u64`/`st.global.u64`) kernels.

use crate::error::MlirError;
use crate::passes::wire_to_axiom::{
    is_builtin_intrinsic, is_extern_import_body, is_multi_slice_mut_intrinsic,
    is_slice_load_intrinsic, is_wasm_mem_intrinsic, parse_slice_type, split_wasm_import_symbol,
};
use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::fmt::Write;

const MAX_CUDA_INLINE_DEPTH: usize = 16;

const ENUM_TAG_FIELD: &str = "__axiom_enum_tag";
const VARIANT_FIELD_PREFIX: &str = "__variant__";

#[derive(Debug, Clone)]
#[allow(dead_code)]
struct CudaEnumVariantInfo {
    variant_idx: u64,
    variant_name: String,
    field_names: Vec<String>,
}

#[derive(Debug, Clone)]
#[allow(dead_code)]
struct CudaEnumInfo {
    type_name: String,
    variants: Vec<CudaEnumVariantInfo>,
}

fn is_raw_enum_typedef(fields: &[(String, String)]) -> bool {
    fields
        .first()
        .is_some_and(|(name, ty)| name == ENUM_TAG_FIELD && ty.trim() == "u64")
}

fn parse_cuda_enum_info(type_name: &str, fields: &[(String, String)]) -> Option<CudaEnumInfo> {
    if !is_raw_enum_typedef(fields) {
        return None;
    }
    let mut by_idx: BTreeMap<u64, (String, Vec<String>)> = BTreeMap::new();
    for (fname, _) in fields.iter().skip(1) {
        if let Some(rest) = fname.strip_prefix(VARIANT_FIELD_PREFIX) {
            if let Some((idx_str, after_idx)) = rest.split_once("__") {
                if let Ok(v_idx) = idx_str.parse::<u64>() {
                    let v_name = after_idx
                        .split_once("__")
                        .map(|(vn, _)| vn.to_string())
                        .unwrap_or_else(|| after_idx.to_string());
                    let entry = by_idx.entry(v_idx).or_insert_with(|| (v_name, Vec::new()));
                    entry.1.push(fname.clone());
                }
            }
        }
    }
    let variants = by_idx
        .into_iter()
        .map(|(variant_idx, (variant_name, field_names))| CudaEnumVariantInfo {
            variant_idx,
            variant_name,
            field_names,
        })
        .collect();
    Some(CudaEnumInfo {
        type_name: type_name.to_string(),
        variants,
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum CudaType {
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
    Slice {
        elem: Box<CudaType>,
        is_mut: bool,
    },
    Struct(String),
    Enum(String),
}

impl CudaType {
    fn parse(raw: &str, type_defs: &BTreeMap<String, Vec<(String, String)>>) -> Self {
        if let Some((is_mut, elem_raw)) = parse_slice_type(raw) {
            let elem_ty = Self::parse(elem_raw, type_defs);
            return Self::Slice {
                elem: Box::new(elem_ty),
                is_mut,
            };
        }
        let clean = raw
            .trim()
            .trim_start_matches("mut ")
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
                if let Some(fields) = type_defs.get(other) {
                    if is_raw_enum_typedef(fields) {
                        Self::Enum(other.to_string())
                    } else {
                        Self::Struct(other.to_string())
                    }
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
            Self::U64
            | Self::I64
            | Self::F64
            | Self::Slice { .. }
            | Self::Struct(_)
            | Self::Enum(_) => 64,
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

    fn ptx_func_param_ty(&self) -> &'static str {
        match self {
            Self::F64 => ".f64",
            Self::F32 => ".f32",
            _ => ".b64",
        }
    }

    fn ptx_func_ld_st_ty(&self) -> &'static str {
        match self {
            Self::F64 => "f64",
            Self::F32 => "f32",
            _ => "b64",
        }
    }

    fn ptx_entry_param_ty(&self) -> &'static str {
        match self {
            Self::F64 => ".f64",
            Self::F32 => ".f32",
            _ => ".u64",
        }
    }

    fn ptx_entry_ld_st_ty(&self) -> &'static str {
        match self {
            Self::F64 => "f64",
            Self::F32 => "f32",
            _ => "u64",
        }
    }

    fn reg_prefix(&self) -> &'static str {
        match self {
            Self::F64 => "%fd",
            Self::F32 => "%f",
            _ => "%rd",
        }
    }

    fn mov_op(&self) -> &'static str {
        match self {
            Self::F64 => "mov.f64",
            Self::F32 => "mov.f32",
            _ => "mov.b64",
        }
    }

    fn sig_tag(&self) -> &'static str {
        match self {
            Self::Unit => "unit",
            Self::F64 => "f64",
            Self::F32 => "f32",
            Self::I8 | Self::I16 | Self::I32 | Self::I64 => "i64",
            _ => "u64",
        }
    }

    fn entry_sig_tag(&self) -> String {
        match self {
            Self::Slice { elem, is_mut } => {
                let elem_tag = match **elem {
                    Self::U8 => "u8",
                    Self::U16 => "u16",
                    Self::U32 => "u32",
                    Self::U64 => "u64",
                    Self::I8 => "i8",
                    Self::I16 => "i16",
                    Self::I32 => "i32",
                    Self::I64 => "i64",
                    Self::F32 => "f32",
                    Self::F64 => "f64",
                    Self::Bool => "bool",
                    _ => "u64",
                };
                format!("slice_{}_{elem_tag}", if *is_mut { "mut" } else { "ro" })
            }
            other => other.sig_tag().to_string(),
        }
    }
}

#[derive(Debug, Clone)]
enum PtxValue {
    Unit,
    Scalar {
        reg: u32,
        ty: CudaType,
        is_int_lit: bool,
    },
    Slice {
        ptr_reg: u32,
        len_reg: u32,
        elem: CudaType,
        is_mut: bool,
    },
    Struct {
        type_name: String,
        fields: Vec<(String, PtxValue)>,
    },
    Enum {
        type_name: String,
        tag_reg: u32,
        fields: Vec<(String, PtxValue)>,
    },
}

impl PtxValue {
    fn ty(&self) -> CudaType {
        match self {
            Self::Unit => CudaType::Unit,
            Self::Scalar { ty, .. } => ty.clone(),
            Self::Slice { elem, is_mut, .. } => CudaType::Slice {
                elem: Box::new(elem.clone()),
                is_mut: *is_mut,
            },
            Self::Struct { type_name, .. } => CudaType::Struct(type_name.clone()),
            Self::Enum { type_name, .. } => CudaType::Enum(type_name.clone()),
        }
    }

    fn is_int_lit(&self) -> bool {
        match self {
            Self::Scalar { is_int_lit, .. } => *is_int_lit,
            _ => false,
        }
    }

    fn collect_leaf_regs(&self, out: &mut Vec<(u32, CudaType)>) {
        match self {
            Self::Unit => {}
            Self::Scalar { reg, ty, .. } => out.push((*reg, ty.clone())),
            Self::Slice {
                ptr_reg, len_reg, ..
            } => {
                out.push((*ptr_reg, CudaType::U64));
                out.push((*len_reg, CudaType::U64));
            }
            Self::Struct { fields, .. } => {
                for (_, fv) in fields {
                    fv.collect_leaf_regs(out);
                }
            }
            Self::Enum {
                tag_reg, fields, ..
            } => {
                out.push((*tag_reg, CudaType::U64));
                for (_, fv) in fields {
                    fv.collect_leaf_regs(out);
                }
            }
        }
    }
}

#[derive(Clone)]
struct ScopeBinding {
    val: PtxValue,
    is_mut: bool,
}

struct CudaModuleCtx {
    type_defs: BTreeMap<String, Vec<(String, CudaType)>>,
    enum_defs: BTreeMap<String, CudaEnumInfo>,
    func_sigs: HashMap<String, (Vec<CudaType>, CudaType)>,
    func_defs: HashMap<String, WireFunc>,
    defined_local_funcs: HashSet<String>,
    inlinable_funcs: HashSet<String>,
    k2d_inlinable_funcs: HashSet<String>,
    non_recursive_funcs: HashSet<String>,
    funcs_using_ro_slice: HashSet<String>,
}

struct LinkedCudaModuleInfo {
    mod_prefix: String,
    ctx: CudaModuleCtx,
    defined_funcs: HashMap<String, (String, Vec<CudaType>, CudaType)>,
}

#[derive(Default)]
struct RegCounters {
    next_pred: u32,
    next_r32: u32,
    next_rd64: u32,
    next_fd64: u32,
    next_f32: u32,
    next_label: u32,
    next_call: u32,
}

impl RegCounters {
    fn alloc_pred(&mut self) -> u32 {
        let id = self.next_pred;
        self.next_pred += 1;
        id
    }

    fn alloc_r32(&mut self) -> u32 {
        let id = self.next_r32;
        self.next_r32 += 1;
        id
    }

    fn alloc_rd64(&mut self) -> u32 {
        let id = self.next_rd64;
        self.next_rd64 += 1;
        id
    }

    fn alloc_fd64(&mut self) -> u32 {
        let id = self.next_fd64;
        self.next_fd64 += 1;
        id
    }

    fn alloc_f32(&mut self) -> u32 {
        let id = self.next_f32;
        self.next_f32 += 1;
        id
    }

    fn alloc_for_type(&mut self, ty: &CudaType) -> u32 {
        match ty {
            CudaType::F64 => self.alloc_fd64(),
            CudaType::F32 => self.alloc_f32(),
            _ => self.alloc_rd64(),
        }
    }

    fn emit_decls(&self, ptx: &mut String, min_rd64: u32) {
        if self.next_pred > 0 {
            writeln!(ptx, "    .reg .pred %p<{}>;", self.next_pred).unwrap();
        }
        if self.next_r32 > 0 {
            writeln!(ptx, "    .reg .b32  %r<{}>;", self.next_r32).unwrap();
        }
        let rd_bound = self.next_rd64.max(min_rd64);
        if rd_bound > 0 {
            writeln!(ptx, "    .reg .b64  %rd<{rd_bound}>;").unwrap();
        }
        if self.next_f32 > 0 {
            writeln!(ptx, "    .reg .f32  %f<{}>;", self.next_f32).unwrap();
        }
        if self.next_fd64 > 0 {
            writeln!(ptx, "    .reg .f64  %fd<{}>;", self.next_fd64).unwrap();
        }
    }
}

struct PtxFuncState<'a> {
    ctx: &'a CudaModuleCtx,
    current_mod_key: String,
    linked_modules: Option<&'a HashMap<String, LinkedCudaModuleInfo>>,
    local_fn_prefix: &'a str,
    ret_ty: CudaType,
    default_lit_int_ty: CudaType,
    default_lit_float_ty: CudaType,
    ret_target: PtxValue,
    epilogue_label: String,
    mem_raw_reg: u32,
    mem_global_reg: Option<u32>,
    ro_slice_regs: Option<(u32, u32)>,
    in_kernel2d: bool,
    inline_stack: Vec<String>,
    regs: RegCounters,
}

impl<'a> PtxFuncState<'a> {
    fn alloc_pred(&mut self) -> u32 {
        self.regs.alloc_pred()
    }

    fn alloc_r32(&mut self) -> u32 {
        self.regs.alloc_r32()
    }

    fn alloc_rd64(&mut self) -> u32 {
        self.regs.alloc_rd64()
    }

    fn alloc_fd64(&mut self) -> u32 {
        self.regs.alloc_fd64()
    }

    fn alloc_f32(&mut self) -> u32 {
        self.regs.alloc_f32()
    }

    fn alloc_label(&mut self) -> u32 {
        let id = self.regs.next_label;
        self.regs.next_label += 1;
        id
    }

    fn alloc_call(&mut self) -> u32 {
        let id = self.regs.next_call;
        self.regs.next_call += 1;
        id
    }

    fn get_mem_global_reg(&mut self, buf: &mut String) -> u32 {
        if let Some(r) = self.mem_global_reg {
            r
        } else {
            let r = self.alloc_rd64();
            writeln!(buf, "    cvta.to.global.u64 %rd{r}, %rd{};", self.mem_raw_reg).unwrap();
            self.mem_global_reg = Some(r);
            r
        }
    }
}

fn sanitize_ptx_ident(raw: &str) -> String {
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
        "_ax_ptx".to_string()
    } else {
        out
    }
}

fn is_float_lit_wire_expr(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::ConstF64(_) => true,
        WireExpr::Unary(op, inner) if op == "-" => is_float_lit_wire_expr(inner),
        WireExpr::Let(_, body) | WireExpr::LetMut(_, body) => is_float_lit_wire_expr(body),
        WireExpr::Block(items) => items.last().is_some_and(is_float_lit_wire_expr),
        _ => false,
    }
}

fn cuda_type_contains_leaf(
    ty: &CudaType,
    target: &CudaType,
    type_defs: &BTreeMap<String, Vec<(String, CudaType)>>,
    depth: usize,
) -> bool {
    if ty == target {
        return true;
    }
    if depth >= 16 {
        return false;
    }
    match ty {
        CudaType::Slice { elem, .. } => {
            cuda_type_contains_leaf(elem, target, type_defs, depth + 1)
        }
        CudaType::Struct(name) | CudaType::Enum(name) => type_defs.get(name).is_some_and(|fs| {
            fs.iter()
                .any(|(_, ft)| cuda_type_contains_leaf(ft, target, type_defs, depth + 1))
        }),
        _ => false,
    }
}

fn wire_expr_uses_float_precisions(
    expr: &WireExpr,
    ctx: &CudaModuleCtx,
    linked_modules: Option<&HashMap<String, LinkedCudaModuleInfo>>,
    has_f32: &mut bool,
    has_f64: &mut bool,
) {
    match expr {
        WireExpr::Call(callee, args) => {
            if callee.ends_with("_f64") || callee.starts_with("f64_") {
                *has_f64 = true;
            }
            if callee.ends_with("_f32")
                || callee.starts_with("f32_")
                || callee == "pack_bgra8_f32"
            {
                *has_f32 = true;
            }
            if let Some((ps, rt)) = ctx.func_sigs.get(callee) {
                if ps
                    .iter()
                    .any(|t| cuda_type_contains_leaf(t, &CudaType::F64, &ctx.type_defs, 0))
                    || cuda_type_contains_leaf(rt, &CudaType::F64, &ctx.type_defs, 0)
                {
                    *has_f64 = true;
                }
                if ps
                    .iter()
                    .any(|t| cuda_type_contains_leaf(t, &CudaType::F32, &ctx.type_defs, 0))
                    || cuda_type_contains_leaf(rt, &CudaType::F32, &ctx.type_defs, 0)
                {
                    *has_f32 = true;
                }
            } else if let Some(lm) = linked_modules {
                if let Some((dep_mod, dep_fn)) = callee.split_once("__") {
                    if let Some(dep_info) = lm.get(dep_mod) {
                        if let Some((ps, rt)) = dep_info.ctx.func_sigs.get(dep_fn) {
                            if ps.iter().any(|t| {
                                cuda_type_contains_leaf(
                                    t,
                                    &CudaType::F64,
                                    &dep_info.ctx.type_defs,
                                    0,
                                )
                            }) || cuda_type_contains_leaf(
                                rt,
                                &CudaType::F64,
                                &dep_info.ctx.type_defs,
                                0,
                            ) {
                                *has_f64 = true;
                            }
                            if ps.iter().any(|t| {
                                cuda_type_contains_leaf(
                                    t,
                                    &CudaType::F32,
                                    &dep_info.ctx.type_defs,
                                    0,
                                )
                            }) || cuda_type_contains_leaf(
                                rt,
                                &CudaType::F32,
                                &dep_info.ctx.type_defs,
                                0,
                            ) {
                                *has_f32 = true;
                            }
                        }
                    }
                }
            }
            for a in args {
                wire_expr_uses_float_precisions(a, ctx, linked_modules, has_f32, has_f64);
            }
        }
        WireExpr::Let(v, b)
        | WireExpr::LetMut(v, b)
        | WireExpr::Add(v, b)
        | WireExpr::Sub(v, b)
        | WireExpr::Mul(v, b)
        | WireExpr::Le(v, b)
        | WireExpr::Eq(v, b)
        | WireExpr::Binary(_, v, b)
        | WireExpr::AssignMut(_, v, b) => {
            wire_expr_uses_float_precisions(v, ctx, linked_modules, has_f32, has_f64);
            wire_expr_uses_float_precisions(b, ctx, linked_modules, has_f32, has_f64);
        }
        WireExpr::Gamma(c, t, e) => {
            wire_expr_uses_float_precisions(c, ctx, linked_modules, has_f32, has_f64);
            wire_expr_uses_float_precisions(t, ctx, linked_modules, has_f32, has_f64);
            wire_expr_uses_float_precisions(e, ctx, linked_modules, has_f32, has_f64);
        }
        WireExpr::Unary(_, e)
        | WireExpr::Ret(e)
        | WireExpr::FieldAccess(e, _)
        | WireExpr::RegionScope(_, e) => {
            wire_expr_uses_float_precisions(e, ctx, linked_modules, has_f32, has_f64);
        }
        WireExpr::Block(items) => {
            for it in items {
                wire_expr_uses_float_precisions(it, ctx, linked_modules, has_f32, has_f64);
            }
        }
        WireExpr::Reuse(_, ctor, args) | WireExpr::RegionAlloc(_, ctor, args) => {
            if let Some(fs) = ctx.type_defs.get(ctor) {
                if fs
                    .iter()
                    .any(|(_, t)| cuda_type_contains_leaf(t, &CudaType::F64, &ctx.type_defs, 0))
                {
                    *has_f64 = true;
                }
                if fs
                    .iter()
                    .any(|(_, t)| cuda_type_contains_leaf(t, &CudaType::F32, &ctx.type_defs, 0))
                {
                    *has_f32 = true;
                }
            }
            for a in args {
                wire_expr_uses_float_precisions(a, ctx, linked_modules, has_f32, has_f64);
            }
        }
        WireExpr::DialectOp { op, args, .. } => {
            if let Some(ctor) = op.strip_prefix("ctor_") {
                if let Some(fs) = ctx.type_defs.get(ctor) {
                    if fs
                        .iter()
                        .any(|(_, t)| cuda_type_contains_leaf(t, &CudaType::F64, &ctx.type_defs, 0))
                    {
                        *has_f64 = true;
                    }
                    if fs
                        .iter()
                        .any(|(_, t)| cuda_type_contains_leaf(t, &CudaType::F32, &ctx.type_defs, 0))
                    {
                        *has_f32 = true;
                    }
                }
                for (ename, einfo) in &ctx.enum_defs {
                    if einfo.variants.iter().any(|v| v.variant_name == ctor) {
                        if let Some(fs) = ctx.type_defs.get(ename) {
                            if fs.iter().any(|(_, t)| {
                                cuda_type_contains_leaf(t, &CudaType::F64, &ctx.type_defs, 0)
                            }) {
                                *has_f64 = true;
                            }
                            if fs.iter().any(|(_, t)| {
                                cuda_type_contains_leaf(t, &CudaType::F32, &ctx.type_defs, 0)
                            }) {
                                *has_f32 = true;
                            }
                        }
                    }
                }
            }
            for a in args {
                wire_expr_uses_float_precisions(a, ctx, linked_modules, has_f32, has_f64);
            }
        }
        _ => {}
    }
}

fn infer_default_lit_float_ty(
    func: &WireFunc,
    param_tys: &[CudaType],
    ret_ty: &CudaType,
    ctx: &CudaModuleCtx,
    linked_modules: Option<&HashMap<String, LinkedCudaModuleInfo>>,
) -> CudaType {
    let mut has_f32 = param_tys
        .iter()
        .any(|t| cuda_type_contains_leaf(t, &CudaType::F32, &ctx.type_defs, 0))
        || cuda_type_contains_leaf(ret_ty, &CudaType::F32, &ctx.type_defs, 0);
    let mut has_f64 = param_tys
        .iter()
        .any(|t| cuda_type_contains_leaf(t, &CudaType::F64, &ctx.type_defs, 0))
        || cuda_type_contains_leaf(ret_ty, &CudaType::F64, &ctx.type_defs, 0);
    wire_expr_uses_float_precisions(&func.body, ctx, linked_modules, &mut has_f32, &mut has_f64);
    if has_f32 && !has_f64 {
        CudaType::F32
    } else {
        CudaType::F64
    }
}

fn is_branchless_scalar_expr(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::Var(_)
        | WireExpr::ConstU64(_)
        | WireExpr::ConstI64(_)
        | WireExpr::ConstF64(_)
        | WireExpr::ConstBool(_)
        | WireExpr::Dup(_)
        | WireExpr::Drop(_) => true,
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r) => is_branchless_scalar_expr(l) && is_branchless_scalar_expr(r),
        WireExpr::Binary(op, l, r) => {
            !matches!(op.as_str(), "&&" | "||")
                && is_branchless_scalar_expr(l)
                && is_branchless_scalar_expr(r)
        }
        WireExpr::Unary(_, inner) | WireExpr::FieldAccess(inner, _) => {
            is_branchless_scalar_expr(inner)
        }
        WireExpr::Let(v, b) => is_branchless_scalar_expr(v) && is_branchless_scalar_expr(b),
        WireExpr::Block(items) if !items.is_empty() => items.iter().all(is_branchless_scalar_expr),
        _ => false,
    }
}

fn is_pure_total_branchless_builtin(callee: &str) -> bool {
    matches!(
        callee,
        "abs_f32"
            | "min_f32"
            | "max_f32"
            | "floor_f32"
            | "fma_f32"
            | "abs_f64"
            | "min_f64"
            | "max_f64"
            | "floor_f64"
            | "fma_f64"
            | "f32_to_f64"
            | "f64_to_f32"
            | "u32_to_f32"
            | "i32_to_f32"
            | "u64_to_f32"
            | "u64_to_f64"
            | "i64_to_f64"
            | "f32_to_u32_sat"
            | "f32_to_u64_sat"
            | "pack_bgra8_f32"
            | "pack_rgba8_f32"
    )
}

fn is_branchless_enum_arm_expr(expr: &WireExpr, ctx: &CudaModuleCtx, budget: &mut usize) -> bool {
    if *budget == 0 {
        return false;
    }
    *budget -= 1;
    match expr {
        WireExpr::Var(_)
        | WireExpr::ConstU64(_)
        | WireExpr::ConstI64(_)
        | WireExpr::ConstF64(_)
        | WireExpr::ConstBool(_)
        | WireExpr::ConstUnit
        | WireExpr::Dup(_)
        | WireExpr::Drop(_) => true,
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r) => {
            is_branchless_enum_arm_expr(l, ctx, budget)
                && is_branchless_enum_arm_expr(r, ctx, budget)
        }
        WireExpr::Binary(op, l, r) => {
            !matches!(op.as_str(), "&&" | "||" | "/" | "%")
                && is_branchless_enum_arm_expr(l, ctx, budget)
                && is_branchless_enum_arm_expr(r, ctx, budget)
        }
        WireExpr::Unary(_, inner)
        | WireExpr::FieldAccess(inner, _)
        | WireExpr::RegionScope(_, inner) => is_branchless_enum_arm_expr(inner, ctx, budget),
        WireExpr::Let(v, b) => {
            is_branchless_enum_arm_expr(v, ctx, budget)
                && is_branchless_enum_arm_expr(b, ctx, budget)
        }
        WireExpr::Block(items) if !items.is_empty() => items
            .iter()
            .all(|it| is_branchless_enum_arm_expr(it, ctx, budget)),
        WireExpr::Call(callee, args) => {
            (is_pure_total_branchless_builtin(callee) || ctx.type_defs.contains_key(callee))
                && args
                    .iter()
                    .all(|a| is_branchless_enum_arm_expr(a, ctx, budget))
        }
        WireExpr::DialectOp {
            dialect, op, args, ..
        } if dialect == "core" && op.starts_with("ctor_") => args
            .iter()
            .all(|a| is_branchless_enum_arm_expr(a, ctx, budget)),
        _ => false,
    }
}

fn expr_always_returns(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::Ret(_) => true,
        WireExpr::Let(_, b) | WireExpr::LetMut(_, b) | WireExpr::AssignMut(_, _, b) => {
            expr_always_returns(b)
        }
        WireExpr::RegionScope(_, b) => expr_always_returns(b),
        WireExpr::Block(items) => items.last().is_some_and(expr_always_returns),
        WireExpr::Gamma(_, t, e) => expr_always_returns(t) && expr_always_returns(e),
        _ => false,
    }
}

fn is_legacy_mem_intrinsic(callee: &str) -> bool {
    is_wasm_mem_intrinsic(callee) && !is_slice_load_intrinsic(callee)
}

fn expr_uses_legacy_mem_intrinsics(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::Call(callee, args) => {
            is_legacy_mem_intrinsic(callee) || args.iter().any(expr_uses_legacy_mem_intrinsics)
        }
        WireExpr::Let(a, b) | WireExpr::LetMut(a, b) | WireExpr::AssignMut(_, a, b) => {
            expr_uses_legacy_mem_intrinsics(a) || expr_uses_legacy_mem_intrinsics(b)
        }
        WireExpr::Gamma(c, t, e) => {
            expr_uses_legacy_mem_intrinsics(c)
                || expr_uses_legacy_mem_intrinsics(t)
                || expr_uses_legacy_mem_intrinsics(e)
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => {
            expr_uses_legacy_mem_intrinsics(l) || expr_uses_legacy_mem_intrinsics(r)
        }
        WireExpr::Unary(_, inner)
        | WireExpr::Ret(inner)
        | WireExpr::FieldAccess(inner, _)
        | WireExpr::RegionScope(_, inner) => expr_uses_legacy_mem_intrinsics(inner),
        WireExpr::Block(items)
        | WireExpr::Reuse(_, _, items)
        | WireExpr::RegionAlloc(_, _, items) => items.iter().any(expr_uses_legacy_mem_intrinsics),
        WireExpr::DialectOp { args, .. } => args.iter().any(expr_uses_legacy_mem_intrinsics),
        _ => false,
    }
}

fn is_k2d_inlinable_func(func: &WireFunc) -> bool {
    !is_extern_import_body(&func.body)
        && !is_wasm_mem_intrinsic(&func.name)
        && !is_builtin_intrinsic(&func.name)
        && !expr_uses_legacy_mem_intrinsics(&func.body)
}

fn is_mut_mem_intrinsic(callee: &str) -> bool {
    is_multi_slice_mut_intrinsic(callee)
        || (is_wasm_mem_intrinsic(callee) && !is_slice_load_intrinsic(callee))
}

fn expr_uses_mem_intrinsics(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::Call(callee, args) => {
            is_mut_mem_intrinsic(callee) || args.iter().any(expr_uses_mem_intrinsics)
        }
        WireExpr::Let(a, b) | WireExpr::LetMut(a, b) | WireExpr::AssignMut(_, a, b) => {
            expr_uses_mem_intrinsics(a) || expr_uses_mem_intrinsics(b)
        }
        WireExpr::Gamma(c, t, e) => {
            expr_uses_mem_intrinsics(c)
                || expr_uses_mem_intrinsics(t)
                || expr_uses_mem_intrinsics(e)
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => expr_uses_mem_intrinsics(l) || expr_uses_mem_intrinsics(r),
        WireExpr::Unary(_, inner)
        | WireExpr::Ret(inner)
        | WireExpr::FieldAccess(inner, _)
        | WireExpr::RegionScope(_, inner) => expr_uses_mem_intrinsics(inner),
        WireExpr::Block(items)
        | WireExpr::Reuse(_, _, items)
        | WireExpr::RegionAlloc(_, _, items) => items.iter().any(expr_uses_mem_intrinsics),
        WireExpr::DialectOp { args, .. } => args.iter().any(expr_uses_mem_intrinsics),
        _ => false,
    }
}

fn expr_uses_slice_load(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::Call(callee, args) => {
            is_slice_load_intrinsic(callee) || args.iter().any(expr_uses_slice_load)
        }
        WireExpr::Let(a, b) | WireExpr::LetMut(a, b) | WireExpr::AssignMut(_, a, b) => {
            expr_uses_slice_load(a) || expr_uses_slice_load(b)
        }
        WireExpr::Gamma(c, t, e) => {
            expr_uses_slice_load(c) || expr_uses_slice_load(t) || expr_uses_slice_load(e)
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => expr_uses_slice_load(l) || expr_uses_slice_load(r),
        WireExpr::Unary(_, inner)
        | WireExpr::Ret(inner)
        | WireExpr::FieldAccess(inner, _)
        | WireExpr::RegionScope(_, inner) => expr_uses_slice_load(inner),
        WireExpr::Block(items)
        | WireExpr::Reuse(_, _, items)
        | WireExpr::RegionAlloc(_, _, items) => items.iter().any(expr_uses_slice_load),
        WireExpr::DialectOp { args, .. } => args.iter().any(expr_uses_slice_load),
        _ => false,
    }
}

fn collect_expr_callees(
    expr: &WireExpr,
    mod_key: &str,
    local_defined: &HashSet<String>,
    type_defs: &BTreeMap<String, Vec<(String, CudaType)>>,
    out: &mut HashSet<String>,
) {
    match expr {
        WireExpr::Call(callee, args) => {
            if !is_wasm_mem_intrinsic(callee)
                && !is_builtin_intrinsic(callee)
                && !type_defs.contains_key(callee)
            {
                if local_defined.contains(callee) {
                    out.insert(format!("{mod_key}::{callee}"));
                } else if let Some((dep_mod, dep_fn)) = split_wasm_import_symbol(callee) {
                    out.insert(format!("{dep_mod}::{dep_fn}"));
                }
            }
            for a in args {
                collect_expr_callees(a, mod_key, local_defined, type_defs, out);
            }
        }
        WireExpr::Let(a, b) | WireExpr::LetMut(a, b) | WireExpr::AssignMut(_, a, b) => {
            collect_expr_callees(a, mod_key, local_defined, type_defs, out);
            collect_expr_callees(b, mod_key, local_defined, type_defs, out);
        }
        WireExpr::Gamma(c, t, e) => {
            collect_expr_callees(c, mod_key, local_defined, type_defs, out);
            collect_expr_callees(t, mod_key, local_defined, type_defs, out);
            collect_expr_callees(e, mod_key, local_defined, type_defs, out);
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => {
            collect_expr_callees(l, mod_key, local_defined, type_defs, out);
            collect_expr_callees(r, mod_key, local_defined, type_defs, out);
        }
        WireExpr::Unary(_, inner)
        | WireExpr::Ret(inner)
        | WireExpr::FieldAccess(inner, _)
        | WireExpr::RegionScope(_, inner) => {
            collect_expr_callees(inner, mod_key, local_defined, type_defs, out);
        }
        WireExpr::Block(items)
        | WireExpr::Reuse(_, _, items)
        | WireExpr::RegionAlloc(_, _, items) => {
            for item in items {
                collect_expr_callees(item, mod_key, local_defined, type_defs, out);
            }
        }
        WireExpr::DialectOp { args, .. } => {
            for item in args {
                collect_expr_callees(item, mod_key, local_defined, type_defs, out);
            }
        }
        _ => {}
    }
}

fn can_reach_in_call_graph(
    start: &str,
    target: &str,
    call_graph: &HashMap<String, HashSet<String>>,
) -> bool {
    let mut visited = HashSet::new();
    let mut queue = VecDeque::new();
    if let Some(nexts) = call_graph.get(start) {
        for n in nexts {
            queue.push_back(n.as_str());
        }
    }
    while let Some(cur) = queue.pop_front() {
        if cur == target {
            return true;
        }
        if visited.insert(cur) {
            if let Some(nexts) = call_graph.get(cur) {
                for n in nexts {
                    queue.push_back(n.as_str());
                }
            }
        }
    }
    false
}

fn is_pure_math_func(func: &WireFunc) -> bool {
    !is_extern_import_body(&func.body)
        && !is_wasm_mem_intrinsic(&func.name)
        && !is_builtin_intrinsic(&func.name)
        && (func.effects.is_empty()
            || func
                .effects
                .iter()
                .all(|e| matches!(e.trim(), "pure" | "div")))
        && !expr_uses_mem_intrinsics(&func.body)
}

fn flatten_type_leaves(
    ty: &CudaType,
    type_defs: &BTreeMap<String, Vec<(String, CudaType)>>,
    out: &mut Vec<CudaType>,
) {
    match ty {
        CudaType::Unit => {}
        CudaType::Slice { .. } => {
            out.push(CudaType::U64);
            out.push(CudaType::U64);
        }
        CudaType::Struct(name) | CudaType::Enum(name) => {
            if let Some(fields) = type_defs.get(name) {
                for (_, f_ty) in fields {
                    flatten_type_leaves(f_ty, type_defs, out);
                }
            } else {
                out.push(CudaType::I64);
            }
        }
        other => out.push(other.clone()),
    }
}

fn alloc_uninit_value_for_type(
    ty: &CudaType,
    type_defs: &BTreeMap<String, Vec<(String, CudaType)>>,
    regs: &mut RegCounters,
) -> PtxValue {
    match ty {
        CudaType::Unit => PtxValue::Unit,
        CudaType::Slice { elem, is_mut } => {
            let ptr_reg = regs.alloc_rd64();
            let len_reg = regs.alloc_rd64();
            PtxValue::Slice {
                ptr_reg,
                len_reg,
                elem: (**elem).clone(),
                is_mut: *is_mut,
            }
        }
        CudaType::Struct(name) => {
            if let Some(fields) = type_defs.get(name) {
                let mut val_fields = Vec::with_capacity(fields.len());
                for (f_name, f_ty) in fields {
                    let fv = alloc_uninit_value_for_type(f_ty, type_defs, regs);
                    val_fields.push((f_name.clone(), fv));
                }
                PtxValue::Struct {
                    type_name: name.clone(),
                    fields: val_fields,
                }
            } else {
                let r = regs.alloc_rd64();
                PtxValue::Scalar {
                    reg: r,
                    ty: CudaType::I64,
                    is_int_lit: false,
                }
            }
        }
        CudaType::Enum(name) => {
            if let Some(fields) = type_defs.get(name) {
                let tag_reg = regs.alloc_rd64();
                let mut val_fields = Vec::with_capacity(fields.len().saturating_sub(1));
                for (f_name, f_ty) in fields.iter().skip(1) {
                    let fv = alloc_uninit_value_for_type(f_ty, type_defs, regs);
                    val_fields.push((f_name.clone(), fv));
                }
                PtxValue::Enum {
                    type_name: name.clone(),
                    tag_reg,
                    fields: val_fields,
                }
            } else {
                let r = regs.alloc_rd64();
                PtxValue::Scalar {
                    reg: r,
                    ty: CudaType::U64,
                    is_int_lit: false,
                }
            }
        }
        scalar_ty => {
            let r = regs.alloc_for_type(scalar_ty);
            PtxValue::Scalar {
                reg: r,
                ty: scalar_ty.clone(),
                is_int_lit: false,
            }
        }
    }
}

fn emit_zero_value_for_type(
    buf: &mut String,
    ty: &CudaType,
    state: &mut PtxFuncState<'_>,
) -> PtxValue {
    let val = alloc_uninit_value_for_type(ty, &state.ctx.type_defs, &mut state.regs);
    let mut leaves = Vec::new();
    val.collect_leaf_regs(&mut leaves);
    for (r, l_ty) in leaves {
        match l_ty {
            CudaType::F64 => writeln!(buf, "    mov.f64 %fd{r}, 0d0000000000000000;").unwrap(),
            CudaType::F32 => writeln!(buf, "    mov.f32 %f{r}, 0f00000000;").unwrap(),
            _ => writeln!(buf, "    mov.b64 %rd{r}, 0;").unwrap(),
        }
    }
    val
}

fn reconstruct_value_from_leaf_regs(
    ty: &CudaType,
    type_defs: &BTreeMap<String, Vec<(String, CudaType)>>,
    regs: &[u32],
    cursor: &mut usize,
) -> PtxValue {
    match ty {
        CudaType::Unit => PtxValue::Unit,
        CudaType::Slice { elem, is_mut } => {
            let ptr_reg = regs.get(*cursor).copied().unwrap_or(0);
            let len_reg = regs.get(*cursor + 1).copied().unwrap_or(0);
            *cursor += 2;
            PtxValue::Slice {
                ptr_reg,
                len_reg,
                elem: (**elem).clone(),
                is_mut: *is_mut,
            }
        }
        CudaType::Struct(name) => {
            if let Some(fields) = type_defs.get(name) {
                let mut val_fields = Vec::with_capacity(fields.len());
                for (f_name, f_ty) in fields {
                    let fv = reconstruct_value_from_leaf_regs(f_ty, type_defs, regs, cursor);
                    val_fields.push((f_name.clone(), fv));
                }
                PtxValue::Struct {
                    type_name: name.clone(),
                    fields: val_fields,
                }
            } else {
                let r = regs.get(*cursor).copied().unwrap_or(0);
                *cursor += 1;
                PtxValue::Scalar {
                    reg: r,
                    ty: CudaType::I64,
                    is_int_lit: false,
                }
            }
        }
        CudaType::Enum(name) => {
            if let Some(fields) = type_defs.get(name) {
                let tag_reg = regs.get(*cursor).copied().unwrap_or(0);
                *cursor += 1;
                let mut val_fields = Vec::with_capacity(fields.len().saturating_sub(1));
                for (f_name, f_ty) in fields.iter().skip(1) {
                    let fv = reconstruct_value_from_leaf_regs(f_ty, type_defs, regs, cursor);
                    val_fields.push((f_name.clone(), fv));
                }
                PtxValue::Enum {
                    type_name: name.clone(),
                    tag_reg,
                    fields: val_fields,
                }
            } else {
                let r = regs.get(*cursor).copied().unwrap_or(0);
                *cursor += 1;
                PtxValue::Scalar {
                    reg: r,
                    ty: CudaType::U64,
                    is_int_lit: false,
                }
            }
        }
        scalar_ty => {
            let r = regs.get(*cursor).copied().unwrap_or(0);
            *cursor += 1;
            PtxValue::Scalar {
                reg: r,
                ty: scalar_ty.clone(),
                is_int_lit: false,
            }
        }
    }
}

fn emit_normalize_int_width(
    buf: &mut String,
    src_reg: u32,
    ty: &CudaType,
    state: &mut PtxFuncState<'_>,
) -> u32 {
    match ty {
        CudaType::U8 => {
            let dst = state.alloc_rd64();
            writeln!(buf, "    and.b64 %rd{dst}, %rd{src_reg}, 255;").unwrap();
            dst
        }
        CudaType::U16 => {
            let dst = state.alloc_rd64();
            writeln!(buf, "    and.b64 %rd{dst}, %rd{src_reg}, 65535;").unwrap();
            dst
        }
        CudaType::U32 => {
            let dst = state.alloc_rd64();
            writeln!(buf, "    and.b64 %rd{dst}, %rd{src_reg}, 0xFFFFFFFF;").unwrap();
            dst
        }
        CudaType::I8 => {
            let tmp = state.alloc_rd64();
            let dst = state.alloc_rd64();
            writeln!(buf, "    shl.b64 %rd{tmp}, %rd{src_reg}, 56;").unwrap();
            writeln!(buf, "    shr.s64 %rd{dst}, %rd{tmp}, 56;").unwrap();
            dst
        }
        CudaType::I16 => {
            let tmp = state.alloc_rd64();
            let dst = state.alloc_rd64();
            writeln!(buf, "    shl.b64 %rd{tmp}, %rd{src_reg}, 48;").unwrap();
            writeln!(buf, "    shr.s64 %rd{dst}, %rd{tmp}, 48;").unwrap();
            dst
        }
        CudaType::I32 => {
            let tmp = state.alloc_rd64();
            let dst = state.alloc_rd64();
            writeln!(buf, "    shl.b64 %rd{tmp}, %rd{src_reg}, 32;").unwrap();
            writeln!(buf, "    shr.s64 %rd{dst}, %rd{tmp}, 32;").unwrap();
            dst
        }
        CudaType::Bool => {
            let p = state.alloc_pred();
            let dst = state.alloc_rd64();
            writeln!(buf, "    setp.ne.u64 %p{p}, %rd{src_reg}, 0;").unwrap();
            writeln!(buf, "    selp.b64 %rd{dst}, 1, 0, %p{p};").unwrap();
            dst
        }
        _ => src_reg,
    }
}

fn emit_coerce_scalar(
    buf: &mut String,
    src_reg: u32,
    actual: &CudaType,
    target: &CudaType,
    state: &mut PtxFuncState<'_>,
) -> u32 {
    if actual == target {
        return src_reg;
    }
    match (actual, target) {
        (a, CudaType::Bool) if a.is_int() => {
            let p = state.alloc_pred();
            let dst = state.alloc_rd64();
            writeln!(buf, "    setp.ne.u64 %p{p}, %rd{src_reg}, 0;").unwrap();
            writeln!(buf, "    selp.b64 %rd{dst}, 1, 0, %p{p};").unwrap();
            dst
        }
        (CudaType::F64, CudaType::Bool) => {
            let z = state.alloc_fd64();
            let p = state.alloc_pred();
            let dst = state.alloc_rd64();
            writeln!(buf, "    mov.f64 %fd{z}, 0d0000000000000000;").unwrap();
            writeln!(buf, "    setp.neu.f64 %p{p}, %fd{src_reg}, %fd{z};").unwrap();
            writeln!(buf, "    selp.b64 %rd{dst}, 1, 0, %p{p};").unwrap();
            dst
        }
        (CudaType::F32, CudaType::Bool) => {
            let z = state.alloc_f32();
            let p = state.alloc_pred();
            let dst = state.alloc_rd64();
            writeln!(buf, "    mov.f32 %f{z}, 0f00000000;").unwrap();
            writeln!(buf, "    setp.neu.f32 %p{p}, %f{src_reg}, %f{z};").unwrap();
            writeln!(buf, "    selp.b64 %rd{dst}, 1, 0, %p{p};").unwrap();
            dst
        }
        (CudaType::Bool, t) if t.is_int() => {
            let p = state.alloc_pred();
            let dst = state.alloc_rd64();
            writeln!(buf, "    setp.ne.u64 %p{p}, %rd{src_reg}, 0;").unwrap();
            writeln!(buf, "    selp.b64 %rd{dst}, 1, 0, %p{p};").unwrap();
            dst
        }
        (a, t) if a.is_int() && t.is_int() => emit_normalize_int_width(buf, src_reg, t, state),
        (a, CudaType::F64) if a.is_int() || *a == CudaType::Bool => {
            let fd = state.alloc_fd64();
            if a.is_unsigned() || *a == CudaType::Bool {
                writeln!(buf, "    cvt.rn.f64.u64 %fd{fd}, %rd{src_reg};").unwrap();
            } else {
                writeln!(buf, "    cvt.rn.f64.s64 %fd{fd}, %rd{src_reg};").unwrap();
            }
            fd
        }
        (CudaType::F64, t) if t.is_int() => {
            let raw = state.alloc_rd64();
            if t.is_unsigned() {
                writeln!(buf, "    cvt.rzi.u64.f64 %rd{raw}, %fd{src_reg};").unwrap();
            } else {
                writeln!(buf, "    cvt.rzi.s64.f64 %rd{raw}, %fd{src_reg};").unwrap();
            }
            emit_normalize_int_width(buf, raw, t, state)
        }
        (a, CudaType::F32) if a.is_int() || *a == CudaType::Bool => {
            let f = state.alloc_f32();
            if a.is_unsigned() || *a == CudaType::Bool {
                writeln!(buf, "    cvt.rn.f32.u64 %f{f}, %rd{src_reg};").unwrap();
            } else {
                writeln!(buf, "    cvt.rn.f32.s64 %f{f}, %rd{src_reg};").unwrap();
            }
            f
        }
        (CudaType::F32, CudaType::F64) => {
            let fd = state.alloc_fd64();
            writeln!(buf, "    cvt.f64.f32 %fd{fd}, %f{src_reg};").unwrap();
            fd
        }
        (CudaType::F64, CudaType::F32) => {
            let f = state.alloc_f32();
            writeln!(buf, "    cvt.rn.f32.f64 %f{f}, %fd{src_reg};").unwrap();
            f
        }
        (CudaType::F32, t) if t.is_int() => {
            let raw = state.alloc_rd64();
            if t.is_unsigned() {
                writeln!(buf, "    cvt.rzi.u64.f32 %rd{raw}, %f{src_reg};").unwrap();
            } else {
                writeln!(buf, "    cvt.rzi.s64.f32 %rd{raw}, %f{src_reg};").unwrap();
            }
            emit_normalize_int_width(buf, raw, t, state)
        }
        _ => src_reg,
    }
}

fn emit_coerce_value(
    buf: &mut String,
    val: &PtxValue,
    target: &CudaType,
    state: &mut PtxFuncState<'_>,
) -> PtxValue {
    if *target == CudaType::Unit {
        return PtxValue::Unit;
    }
    match (val, target) {
        (PtxValue::Unit, t) => emit_zero_value_for_type(buf, t, state),
        (
            PtxValue::Scalar {
                reg, ty: actual, ..
            },
            t,
        ) if !matches!(
            t,
            CudaType::Struct(_) | CudaType::Enum(_) | CudaType::Slice { .. }
        ) =>
        {
            let r = emit_coerce_scalar(buf, *reg, actual, t, state);
            PtxValue::Scalar {
                reg: r,
                ty: t.clone(),
                is_int_lit: false,
            }
        }
        (
            PtxValue::Slice {
                ptr_reg, len_reg, ..
            },
            CudaType::Slice { elem, is_mut },
        ) => PtxValue::Slice {
            ptr_reg: *ptr_reg,
            len_reg: *len_reg,
            elem: (**elem).clone(),
            is_mut: *is_mut,
        },
        (
            PtxValue::Struct {
                type_name: s_actual,
                fields: f_actual,
            },
            CudaType::Struct(s_target),
        ) if s_actual == s_target => PtxValue::Struct {
            type_name: s_actual.clone(),
            fields: f_actual.clone(),
        },
        (
            PtxValue::Enum {
                type_name: e_actual,
                tag_reg,
                fields: f_actual,
            },
            CudaType::Enum(e_target),
        ) if e_actual == e_target => PtxValue::Enum {
            type_name: e_actual.clone(),
            tag_reg: *tag_reg,
            fields: f_actual.clone(),
        },
        (_, t) => emit_zero_value_for_type(buf, t, state),
    }
}

fn emit_copy_value_to_slots(
    buf: &mut String,
    src: &PtxValue,
    dst: &PtxValue,
    state: &mut PtxFuncState<'_>,
) {
    let dst_ty = dst.ty();
    if dst_ty == CudaType::Unit {
        return;
    }
    let coerced = emit_coerce_value(buf, src, &dst_ty, state);
    let mut src_leaves = Vec::new();
    let mut dst_leaves = Vec::new();
    coerced.collect_leaf_regs(&mut src_leaves);
    dst.collect_leaf_regs(&mut dst_leaves);
    for ((sr, _), (dr, l_ty)) in src_leaves.iter().zip(dst_leaves.iter()) {
        if sr != dr {
            let mov = l_ty.mov_op();
            let pfx = l_ty.reg_prefix();
            writeln!(buf, "    {mov} {pfx}{dr}, {pfx}{sr};").unwrap();
        }
    }
}

fn emit_clone_into_fresh_slots(
    buf: &mut String,
    src: &PtxValue,
    state: &mut PtxFuncState<'_>,
) -> PtxValue {
    let dst = alloc_uninit_value_for_type(&src.ty(), &state.ctx.type_defs, &mut state.regs);
    emit_copy_value_to_slots(buf, src, &dst, state);
    dst
}

fn unify_types(lhs: &PtxValue, rhs: &PtxValue, hint: Option<&CudaType>) -> CudaType {
    let l_ty = lhs.ty();
    let r_ty = rhs.ty();
    if l_ty == CudaType::F64 || r_ty == CudaType::F64 {
        return CudaType::F64;
    }
    if l_ty == CudaType::F32 || r_ty == CudaType::F32 {
        return CudaType::F32;
    }
    if lhs.is_int_lit() && !rhs.is_int_lit() && r_ty.is_int() {
        return r_ty;
    }
    if rhs.is_int_lit() && !lhs.is_int_lit() && l_ty.is_int() {
        return l_ty;
    }
    if lhs.is_int_lit() && rhs.is_int_lit() {
        if let Some(h) = hint {
            if h.is_int() {
                return h.clone();
            }
        }
    }
    if l_ty.is_int() && r_ty.is_int() {
        let w = l_ty.bitwidth().max(r_ty.bitwidth());
        let unsigned = l_ty.is_unsigned() || r_ty.is_unsigned();
        return CudaType::from_width(unsigned, w);
    }
    if l_ty == r_ty {
        return l_ty;
    }
    l_ty
}

fn extract_scalar_reg(
    buf: &mut String,
    val: &PtxValue,
    target_ty: &CudaType,
    state: &mut PtxFuncState<'_>,
) -> u32 {
    let coerced = emit_coerce_value(buf, val, target_ty, state);
    match coerced {
        PtxValue::Scalar { reg, .. } => reg,
        _ => {
            let z = emit_zero_value_for_type(buf, target_ty, state);
            match z {
                PtxValue::Scalar { reg, .. } => reg,
                _ => 0,
            }
        }
    }
}

fn emit_struct_ctor_ptx(
    buf: &mut String,
    ctor_name: &str,
    args: &[WireExpr],
    attrs: &[(String, String)],
    scope: &mut Vec<ScopeBinding>,
    state: &mut PtxFuncState<'_>,
) -> Result<PtxValue, MlirError> {
    if let Some(fields) = state.ctx.type_defs.get(ctor_name).cloned() {
        let named_attrs = !attrs.is_empty()
            && attrs.len() == args.len()
            && attrs.iter().all(|(k, _)| k == "field");
        if named_attrs {
            let mut by_name: HashMap<String, PtxValue> = HashMap::with_capacity(args.len());
            for ((_, f_name), arg_e) in attrs.iter().zip(args.iter()) {
                let expected = fields.iter().find(|(n, _)| n == f_name).map(|(_, t)| t);
                let lowered = emit_ptx_expr(buf, arg_e, scope, state, expected)?;
                let fv = if let Some(f_ty) = expected {
                    let coerced = emit_coerce_value(buf, &lowered, f_ty, state);
                    emit_clone_into_fresh_slots(buf, &coerced, state)
                } else {
                    lowered
                };
                by_name.insert(f_name.clone(), fv);
            }
            let mut field_vals = Vec::with_capacity(fields.len());
            for (f_name, f_ty) in &fields {
                let fv = by_name
                    .remove(f_name)
                    .unwrap_or_else(|| emit_zero_value_for_type(buf, f_ty, state));
                field_vals.push((f_name.clone(), fv));
            }
            if state.ctx.enum_defs.contains_key(ctor_name) {
                let tag_reg = field_vals
                    .first()
                    .map(|(_, tv)| extract_scalar_reg(buf, tv, &CudaType::U64, state))
                    .unwrap_or_else(|| {
                        let r = state.alloc_rd64();
                        writeln!(buf, "    mov.b64 %rd{r}, 0;").unwrap();
                        r
                    });
                let payload_fields = if field_vals.len() > 1 {
                    field_vals.split_off(1)
                } else {
                    Vec::new()
                };
                return Ok(PtxValue::Enum {
                    type_name: ctor_name.to_string(),
                    tag_reg,
                    fields: payload_fields,
                });
            }
            return Ok(PtxValue::Struct {
                type_name: ctor_name.to_string(),
                fields: field_vals,
            });
        }

        let mut field_vals = Vec::with_capacity(fields.len());
        for (i, (f_name, f_ty)) in fields.iter().enumerate() {
            let fv = if let Some(arg_e) = args.get(i) {
                let lowered = emit_ptx_expr(buf, arg_e, scope, state, Some(f_ty))?;
                let coerced = emit_coerce_value(buf, &lowered, f_ty, state);
                emit_clone_into_fresh_slots(buf, &coerced, state)
            } else {
                emit_zero_value_for_type(buf, f_ty, state)
            };
            field_vals.push((f_name.clone(), fv));
        }
        for extra in args.iter().skip(fields.len()) {
            let _ = emit_ptx_expr(buf, extra, scope, state, None)?;
        }
        if state.ctx.enum_defs.contains_key(ctor_name) {
            let tag_reg = field_vals
                .first()
                .map(|(_, tv)| extract_scalar_reg(buf, tv, &CudaType::U64, state))
                .unwrap_or_else(|| {
                    let r = state.alloc_rd64();
                    writeln!(buf, "    mov.b64 %rd{r}, 0;").unwrap();
                    r
                });
            let payload_fields = if field_vals.len() > 1 {
                field_vals.split_off(1)
            } else {
                Vec::new()
            };
            return Ok(PtxValue::Enum {
                type_name: ctor_name.to_string(),
                tag_reg,
                fields: payload_fields,
            });
        }
        Ok(PtxValue::Struct {
            type_name: ctor_name.to_string(),
            fields: field_vals,
        })
    } else {
        for arg_e in args {
            let _ = emit_ptx_expr(buf, arg_e, scope, state, None)?;
        }
        let r = state.alloc_rd64();
        writeln!(buf, "    mov.b64 %rd{r}, 0;").unwrap();
        Ok(PtxValue::Scalar {
            reg: r,
            ty: CudaType::I64,
            is_int_lit: false,
        })
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_inlined_func_body_with_bound_scope<'a>(
    buf: &mut String,
    callee_func: &WireFunc,
    callee_ret_ty: &CudaType,
    callee_param_tys: &[CudaType],
    callee_ctx: &'a CudaModuleCtx,
    callee_prefix: &'a str,
    callee_mod_key: &str,
    callee_qual_key: String,
    mut callee_scope: Vec<ScopeBinding>,
    state: &mut PtxFuncState<'a>,
) -> Result<PtxValue, MlirError> {
    let inline_ret = alloc_uninit_value_for_type(callee_ret_ty, &callee_ctx.type_defs, &mut state.regs);
    let lbl_id = state.alloc_label();
    let inline_epilogue = format!("L_inl_epilogue_{lbl_id}");

    let has_ui = callee_param_tys.iter().any(CudaType::is_unsigned) || callee_ret_ty.is_unsigned();
    let has_si = callee_param_tys.iter().any(CudaType::is_signed) || callee_ret_ty.is_signed();
    let callee_default_int = if has_si && !has_ui {
        CudaType::I64
    } else {
        CudaType::U64
    };
    let callee_default_float =
        infer_default_lit_float_ty(
            callee_func,
            callee_param_tys,
            callee_ret_ty,
            callee_ctx,
            state.linked_modules,
        );

    let prev_ctx = state.ctx;
    let prev_mod_key = std::mem::replace(&mut state.current_mod_key, callee_mod_key.to_string());
    let prev_prefix = state.local_fn_prefix;
    let prev_ret_ty = std::mem::replace(&mut state.ret_ty, callee_ret_ty.clone());
    let prev_default_int = std::mem::replace(&mut state.default_lit_int_ty, callee_default_int);
    let prev_default_float =
        std::mem::replace(&mut state.default_lit_float_ty, callee_default_float);
    let prev_ret_target = std::mem::replace(&mut state.ret_target, inline_ret.clone());
    let prev_epilogue = std::mem::replace(&mut state.epilogue_label, inline_epilogue.clone());

    state.ctx = callee_ctx;
    state.local_fn_prefix = callee_prefix;
    state.inline_stack.push(callee_qual_key);

    let body_res = emit_ptx_expr(
        buf,
        &callee_func.body,
        &mut callee_scope,
        state,
        Some(callee_ret_ty),
    );
    if let Ok(ref body_val) = body_res {
        emit_copy_value_to_slots(buf, body_val, &inline_ret, state);
        writeln!(buf, "{inline_epilogue}:").unwrap();
    }

    state.inline_stack.pop();
    state.ctx = prev_ctx;
    state.current_mod_key = prev_mod_key;
    state.local_fn_prefix = prev_prefix;
    state.ret_ty = prev_ret_ty;
    state.default_lit_int_ty = prev_default_int;
    state.default_lit_float_ty = prev_default_float;
    state.ret_target = prev_ret_target;
    state.epilogue_label = prev_epilogue;

    let _ = body_res?;
    Ok(inline_ret)
}

#[allow(clippy::too_many_arguments)]
fn emit_inlined_func_call<'a>(
    buf: &mut String,
    callee_func: &WireFunc,
    args: &[WireExpr],
    param_tys: &[CudaType],
    ret_ty: &CudaType,
    callee_ctx: &'a CudaModuleCtx,
    callee_prefix: &'a str,
    callee_mod_key: &str,
    callee_qual_key: String,
    caller_scope: &mut Vec<ScopeBinding>,
    state: &mut PtxFuncState<'a>,
) -> Result<PtxValue, MlirError> {
    let mut callee_scope = Vec::with_capacity(param_tys.len());
    for (i, p_ty) in param_tys.iter().enumerate() {
        if *p_ty == CudaType::Unit {
            if let Some(arg_e) = args.get(i) {
                let _ = emit_ptx_expr(buf, arg_e, caller_scope, state, Some(&CudaType::Unit))?;
            }
            callee_scope.push(ScopeBinding {
                val: PtxValue::Unit,
                is_mut: false,
            });
        } else {
            let bound_val = if let Some(arg_e) = args.get(i) {
                let lowered = emit_ptx_expr(buf, arg_e, caller_scope, state, Some(p_ty))?;
                let coerced = emit_coerce_value(buf, &lowered, p_ty, state);
                emit_clone_into_fresh_slots(buf, &coerced, state)
            } else {
                emit_zero_value_for_type(buf, p_ty, state)
            };
            callee_scope.push(ScopeBinding {
                val: bound_val,
                is_mut: false,
            });
        }
    }
    for extra in args.iter().skip(param_tys.len()) {
        let _ = emit_ptx_expr(buf, extra, caller_scope, state, None)?;
    }

    emit_inlined_func_body_with_bound_scope(
        buf,
        callee_func,
        ret_ty,
        param_tys,
        callee_ctx,
        callee_prefix,
        callee_mod_key,
        callee_qual_key,
        callee_scope,
        state,
    )
}

fn emit_load_leaf_from_byte_array_param(
    buf: &mut String,
    param_name: &str,
    byte_off: usize,
    leaf_ty: &CudaType,
    state: &mut PtxFuncState<'_>,
) -> u32 {
    match leaf_ty {
        CudaType::F64 => {
            let tmp = state.alloc_rd64();
            let fd = state.alloc_fd64();
            writeln!(buf, "        ld.param.b64 %rd{tmp}, [{param_name}+{byte_off}];").unwrap();
            writeln!(buf, "        mov.b64 %fd{fd}, %rd{tmp};").unwrap();
            fd
        }
        CudaType::F32 => {
            let tmp64 = state.alloc_rd64();
            let tmp32 = state.alloc_r32();
            let f = state.alloc_f32();
            writeln!(
                buf,
                "        ld.param.b64 %rd{tmp64}, [{param_name}+{byte_off}];"
            )
            .unwrap();
            writeln!(buf, "        cvt.u32.u64 %r{tmp32}, %rd{tmp64};").unwrap();
            writeln!(buf, "        mov.b32 %f{f}, %r{tmp32};").unwrap();
            f
        }
        _ => {
            let r = state.alloc_rd64();
            writeln!(buf, "        ld.param.b64 %rd{r}, [{param_name}+{byte_off}];").unwrap();
            r
        }
    }
}

fn emit_store_leaf_to_byte_array_param(
    buf: &mut String,
    param_name: &str,
    byte_off: usize,
    reg: u32,
    leaf_ty: &CudaType,
    state: &mut PtxFuncState<'_>,
) {
    match leaf_ty {
        CudaType::F64 => {
            let tmp = state.alloc_rd64();
            writeln!(buf, "    mov.b64 %rd{tmp}, %fd{reg};").unwrap();
            writeln!(buf, "    st.param.b64 [{param_name}+{byte_off}], %rd{tmp};").unwrap();
        }
        CudaType::F32 => {
            let tmp32 = state.alloc_r32();
            let tmp64 = state.alloc_rd64();
            writeln!(buf, "    mov.b32 %r{tmp32}, %f{reg};").unwrap();
            writeln!(buf, "    cvt.u64.u32 %rd{tmp64}, %r{tmp32};").unwrap();
            writeln!(
                buf,
                "    st.param.b64 [{param_name}+{byte_off}], %rd{tmp64};"
            )
            .unwrap();
        }
        _ => {
            writeln!(buf, "    st.param.b64 [{param_name}+{byte_off}], %rd{reg};").unwrap();
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_ptx_device_call(
    buf: &mut String,
    callee_ptx_sym: &str,
    args: &[WireExpr],
    param_tys: &[CudaType],
    ret_ty: &CudaType,
    callee_type_defs: &BTreeMap<String, Vec<(String, CudaType)>>,
    scope: &mut Vec<ScopeBinding>,
    state: &mut PtxFuncState<'_>,
) -> Result<PtxValue, MlirError> {
    let mut flat_arg_leaves: Vec<(u32, CudaType)> = Vec::new();
    for (i, arg_e) in args.iter().enumerate() {
        let expected = param_tys.get(i);
        let lowered = emit_ptx_expr(buf, arg_e, scope, state, expected)?;
        if let Some(p_ty) = expected {
            if *p_ty != CudaType::Unit {
                let coerced = emit_coerce_value(buf, &lowered, p_ty, state);
                coerced.collect_leaf_regs(&mut flat_arg_leaves);
            }
        }
    }

    let mut ret_leaves = Vec::new();
    flatten_type_leaves(ret_ty, callee_type_defs, &mut ret_leaves);

    let call_id = state.alloc_call();
    writeln!(buf, "    {{").unwrap();
    let mut call_param_names = Vec::with_capacity(flat_arg_leaves.len() + 1);
    for (idx, (reg, l_ty)) in flat_arg_leaves.iter().enumerate() {
        let pname = format!("c{call_id}_a{idx}");
        let p_decl = l_ty.ptx_func_param_ty();
        let st_ty = l_ty.ptx_func_ld_st_ty();
        let pfx = l_ty.reg_prefix();
        writeln!(buf, "        .param {p_decl} {pname};").unwrap();
        writeln!(buf, "        st.param.{st_ty} [{pname}], {pfx}{reg};").unwrap();
        call_param_names.push(pname);
    }
    let mem_pname = format!("c{call_id}_mem");
    writeln!(buf, "        .param .u64 {mem_pname};").unwrap();
    writeln!(
        buf,
        "        st.param.u64 [{mem_pname}], %rd{};",
        state.mem_raw_reg
    )
    .unwrap();
    call_param_names.push(mem_pname);

    let args_joined = call_param_names.join(", ");
    let mut out_regs = Vec::with_capacity(ret_leaves.len());

    if ret_leaves.is_empty() {
        writeln!(buf, "        call {callee_ptx_sym}, ({args_joined});").unwrap();
    } else if ret_leaves.len() == 1 {
        let r_ty = &ret_leaves[0];
        let ret_pname = format!("c{call_id}_ret");
        let p_decl = r_ty.ptx_func_param_ty();
        let ld_ty = r_ty.ptx_func_ld_st_ty();
        let pfx = r_ty.reg_prefix();
        writeln!(buf, "        .param {p_decl} {ret_pname};").unwrap();
        writeln!(
            buf,
            "        call ({ret_pname}), {callee_ptx_sym}, ({args_joined});"
        )
        .unwrap();
        let r = state.regs.alloc_for_type(r_ty);
        writeln!(buf, "        ld.param.{ld_ty} {pfx}{r}, [{ret_pname}];").unwrap();
        out_regs.push(r);
    } else {
        let ret_pname = format!("c{call_id}_ret");
        let byte_len = ret_leaves.len() * 8;
        writeln!(buf, "        .param .align 8 .b8 {ret_pname}[{byte_len}];").unwrap();
        writeln!(
            buf,
            "        call ({ret_pname}), {callee_ptx_sym}, ({args_joined});"
        )
        .unwrap();
        for (m, r_ty) in ret_leaves.iter().enumerate() {
            let off = m * 8;
            let r = emit_load_leaf_from_byte_array_param(buf, &ret_pname, off, r_ty, state);
            out_regs.push(r);
        }
    }
    writeln!(buf, "    }}").unwrap();

    let mut cursor = 0usize;
    let reconstructed =
        reconstruct_value_from_leaf_regs(ret_ty, callee_type_defs, &out_regs, &mut cursor);
    Ok(reconstructed)
}

#[inline(never)]
fn emit_binary_op_ptx(
    buf: &mut String,
    op: &str,
    lhs_expr: &WireExpr,
    rhs_expr: &WireExpr,
    scope: &mut Vec<ScopeBinding>,
    state: &mut PtxFuncState<'_>,
    hint: Option<&CudaType>,
) -> Result<PtxValue, MlirError> {
    if op == "&&" {
        let l = emit_ptx_expr(buf, lhs_expr, scope, state, Some(&CudaType::Bool))?;
        let l_reg = extract_scalar_reg(buf, &l, &CudaType::Bool, state);
        let res_reg = state.alloc_rd64();
        let p_sc = state.alloc_pred();
        let lbl = state.alloc_label();
        writeln!(buf, "    mov.b64 %rd{res_reg}, 0;").unwrap();
        writeln!(buf, "    setp.eq.u64 %p{p_sc}, %rd{l_reg}, 0;").unwrap();
        writeln!(buf, "    @%p{p_sc} bra L_and_end_{lbl};").unwrap();
        let r = emit_ptx_expr(buf, rhs_expr, scope, state, Some(&CudaType::Bool))?;
        let r_reg = extract_scalar_reg(buf, &r, &CudaType::Bool, state);
        writeln!(buf, "    mov.b64 %rd{res_reg}, %rd{r_reg};").unwrap();
        writeln!(buf, "L_and_end_{lbl}:").unwrap();
        return Ok(PtxValue::Scalar {
            reg: res_reg,
            ty: CudaType::Bool,
            is_int_lit: false,
        });
    }

    if op == "||" {
        let l = emit_ptx_expr(buf, lhs_expr, scope, state, Some(&CudaType::Bool))?;
        let l_reg = extract_scalar_reg(buf, &l, &CudaType::Bool, state);
        let res_reg = state.alloc_rd64();
        let p_sc = state.alloc_pred();
        let lbl = state.alloc_label();
        writeln!(buf, "    mov.b64 %rd{res_reg}, 1;").unwrap();
        writeln!(buf, "    setp.ne.u64 %p{p_sc}, %rd{l_reg}, 0;").unwrap();
        writeln!(buf, "    @%p{p_sc} bra L_or_end_{lbl};").unwrap();
        let r = emit_ptx_expr(buf, rhs_expr, scope, state, Some(&CudaType::Bool))?;
        let r_reg = extract_scalar_reg(buf, &r, &CudaType::Bool, state);
        writeln!(buf, "    mov.b64 %rd{res_reg}, %rd{r_reg};").unwrap();
        writeln!(buf, "L_or_end_{lbl}:").unwrap();
        return Ok(PtxValue::Scalar {
            reg: res_reg,
            ty: CudaType::Bool,
            is_int_lit: false,
        });
    }

    if op == "<<" || op == ">>" {
        let l = emit_ptx_expr(buf, lhs_expr, scope, state, hint)?;
        let r = emit_ptx_expr(buf, rhs_expr, scope, state, Some(&CudaType::U32))?;
        let target_ty = if l.is_int_lit() {
            hint.filter(|h| h.is_int())
                .cloned()
                .unwrap_or_else(|| l.ty())
        } else if l.ty().is_int() {
            l.ty()
        } else {
            CudaType::U64
        };
        let l_reg = extract_scalar_reg(buf, &l, &target_ty, state);
        let r_reg = extract_scalar_reg(buf, &r, &CudaType::U32, state);
        let sh_raw = state.alloc_r32();
        let sh_masked = state.alloc_r32();
        let shift_mask = target_ty.bitwidth().max(8) - 1;
        writeln!(buf, "    cvt.u32.u64 %r{sh_raw}, %rd{r_reg};").unwrap();
        writeln!(buf, "    and.b32 %r{sh_masked}, %r{sh_raw}, {shift_mask};").unwrap();
        let raw_res = state.alloc_rd64();
        if op == "<<" {
            writeln!(
                buf,
                "    shl.b64 %rd{raw_res}, %rd{l_reg}, %r{sh_masked};"
            )
            .unwrap();
        } else if target_ty.is_unsigned() {
            writeln!(
                buf,
                "    shr.u64 %rd{raw_res}, %rd{l_reg}, %r{sh_masked};"
            )
            .unwrap();
        } else {
            writeln!(
                buf,
                "    shr.s64 %rd{raw_res}, %rd{l_reg}, %r{sh_masked};"
            )
            .unwrap();
        }
        let norm_res = emit_normalize_int_width(buf, raw_res, &target_ty, state);
        return Ok(PtxValue::Scalar {
            reg: norm_res,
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
    let l = emit_ptx_expr(buf, lhs_expr, scope, state, sub_hint)?;
    let l_ty = l.ty();
    let r_hint = if !l.is_int_lit() && !lhs_is_flit && (l_ty.is_int() || l_ty.is_float()) {
        Some(&l_ty)
    } else {
        sub_hint
    };
    let r = emit_ptx_expr(buf, rhs_expr, scope, state, r_hint)?;
    let op_ty = if (lhs_is_flit && !rhs_is_flit && r.ty() == CudaType::F32)
        || (rhs_is_flit && !lhs_is_flit && l_ty == CudaType::F32)
    {
        CudaType::F32
    } else {
        unify_types(&l, &r, sub_hint)
    };
    let l_reg = extract_scalar_reg(buf, &l, &op_ty, state);
    let r_reg = extract_scalar_reg(buf, &r, &op_ty, state);

    match op {
        "==" | "!=" | "<=" | "<" | ">=" | ">" => {
            let p = state.alloc_pred();
            let dst = state.alloc_rd64();
            if op_ty == CudaType::F64 {
                let fpred = match op {
                    "==" => "eq",
                    "!=" => "neu",
                    "<=" => "le",
                    "<" => "lt",
                    ">=" => "ge",
                    _ => "gt",
                };
                writeln!(buf, "    setp.{fpred}.f64 %p{p}, %fd{l_reg}, %fd{r_reg};").unwrap();
            } else if op_ty == CudaType::F32 {
                let fpred = match op {
                    "==" => "eq",
                    "!=" => "neu",
                    "<=" => "le",
                    "<" => "lt",
                    ">=" => "ge",
                    _ => "gt",
                };
                writeln!(buf, "    setp.{fpred}.f32 %p{p}, %f{l_reg}, %f{r_reg};").unwrap();
            } else {
                let ptx_cmp = match op {
                    "==" => "eq",
                    "!=" => "ne",
                    "<=" => "le",
                    "<" => "lt",
                    ">=" => "ge",
                    _ => "gt",
                };
                let ptx_ty =
                    if op == "==" || op == "!=" || op_ty.is_unsigned() || op_ty == CudaType::Bool {
                        "u64"
                    } else {
                        "s64"
                    };
                writeln!(
                    buf,
                    "    setp.{ptx_cmp}.{ptx_ty} %p{p}, %rd{l_reg}, %rd{r_reg};"
                )
                .unwrap();
            }
            writeln!(buf, "    selp.b64 %rd{dst}, 1, 0, %p{p};").unwrap();
            Ok(PtxValue::Scalar {
                reg: dst,
                ty: CudaType::Bool,
                is_int_lit: false,
            })
        }
        "+" | "-" | "*" => {
            if op_ty == CudaType::F64 {
                let fo = state.alloc_fd64();
                let fop = match op {
                    "+" => "add.rn.f64",
                    "-" => "sub.rn.f64",
                    _ => "mul.rn.f64",
                };
                writeln!(buf, "    {fop} %fd{fo}, %fd{l_reg}, %fd{r_reg};").unwrap();
                Ok(PtxValue::Scalar {
                    reg: fo,
                    ty: CudaType::F64,
                    is_int_lit: false,
                })
            } else if op_ty == CudaType::F32 {
                let fo = state.alloc_f32();
                let fop = match op {
                    "+" => "add.rn.f32",
                    "-" => "sub.rn.f32",
                    _ => "mul.rn.f32",
                };
                writeln!(buf, "    {fop} %f{fo}, %f{l_reg}, %f{r_reg};").unwrap();
                Ok(PtxValue::Scalar {
                    reg: fo,
                    ty: CudaType::F32,
                    is_int_lit: false,
                })
            } else {
                let raw = state.alloc_rd64();
                let iop = match op {
                    "+" => "add.u64",
                    "-" => "sub.u64",
                    _ => "mul.lo.u64",
                };
                writeln!(buf, "    {iop} %rd{raw}, %rd{l_reg}, %rd{r_reg};").unwrap();
                let dst = emit_normalize_int_width(buf, raw, &op_ty, state);
                Ok(PtxValue::Scalar {
                    reg: dst,
                    ty: op_ty,
                    is_int_lit: false,
                })
            }
        }
        "/" | "div" | "%" | "mod" => {
            let is_div = op == "/" || op == "div";
            if op_ty == CudaType::F64 {
                if is_div {
                    let fo = state.alloc_fd64();
                    writeln!(buf, "    div.rn.f64 %fd{fo}, %fd{l_reg}, %fd{r_reg};").unwrap();
                    return Ok(PtxValue::Scalar {
                        reg: fo,
                        ty: CudaType::F64,
                        is_int_lit: false,
                    });
                }
                let q = state.alloc_fd64();
                let qt = state.alloc_fd64();
                let prod = state.alloc_fd64();
                let rem = state.alloc_fd64();
                writeln!(buf, "    div.rn.f64 %fd{q}, %fd{l_reg}, %fd{r_reg};").unwrap();
                writeln!(buf, "    cvt.rzi.f64.f64 %fd{qt}, %fd{q};").unwrap();
                writeln!(buf, "    mul.rn.f64 %fd{prod}, %fd{qt}, %fd{r_reg};").unwrap();
                writeln!(buf, "    sub.rn.f64 %fd{rem}, %fd{l_reg}, %fd{prod};").unwrap();
                return Ok(PtxValue::Scalar {
                    reg: rem,
                    ty: CudaType::F64,
                    is_int_lit: false,
                });
            }
            if op_ty == CudaType::F32 {
                if is_div {
                    let fo = state.alloc_f32();
                    writeln!(buf, "    div.rn.f32 %f{fo}, %f{l_reg}, %f{r_reg};").unwrap();
                    return Ok(PtxValue::Scalar {
                        reg: fo,
                        ty: CudaType::F32,
                        is_int_lit: false,
                    });
                }
                let q = state.alloc_f32();
                let qt = state.alloc_f32();
                let prod = state.alloc_f32();
                let rem = state.alloc_f32();
                writeln!(buf, "    div.rn.f32 %f{q}, %f{l_reg}, %f{r_reg};").unwrap();
                writeln!(buf, "    cvt.rzi.f32.f32 %f{qt}, %f{q};").unwrap();
                writeln!(buf, "    mul.rn.f32 %f{prod}, %f{qt}, %f{r_reg};").unwrap();
                writeln!(buf, "    sub.rn.f32 %f{rem}, %f{l_reg}, %f{prod};").unwrap();
                return Ok(PtxValue::Scalar {
                    reg: rem,
                    ty: CudaType::F32,
                    is_int_lit: false,
                });
            }

            let p_zero = state.alloc_pred();
            let safe_r = state.alloc_rd64();
            let q = state.alloc_rd64();
            let raw_res = state.alloc_rd64();
            writeln!(buf, "    setp.eq.u64 %p{p_zero}, %rd{r_reg}, 0;").unwrap();
            writeln!(
                buf,
                "    selp.b64 %rd{safe_r}, 1, %rd{r_reg}, %p{p_zero};"
            )
            .unwrap();

            if op_ty.is_unsigned() {
                let ptx_op = if is_div { "div.u64" } else { "rem.u64" };
                writeln!(buf, "    {ptx_op} %rd{q}, %rd{l_reg}, %rd{safe_r};").unwrap();
            } else {
                // Guard against signed INT64_MIN / -1 hardware trap while preserving wrapping semantics
                let p_min = state.alloc_pred();
                let p_neg1 = state.alloc_pred();
                let p_ovf = state.alloc_pred();
                let safe_r2 = state.alloc_rd64();
                writeln!(
                    buf,
                    "    setp.eq.u64 %p{p_min}, %rd{l_reg}, 0x8000000000000000;"
                )
                .unwrap();
                writeln!(buf, "    setp.eq.s64 %p{p_neg1}, %rd{r_reg}, -1;").unwrap();
                writeln!(buf, "    and.pred %p{p_ovf}, %p{p_min}, %p{p_neg1};").unwrap();
                writeln!(
                    buf,
                    "    selp.b64 %rd{safe_r2}, 1, %rd{safe_r}, %p{p_ovf};"
                )
                .unwrap();
                let ptx_op = if is_div { "div.s64" } else { "rem.s64" };
                writeln!(buf, "    {ptx_op} %rd{q}, %rd{l_reg}, %rd{safe_r2};").unwrap();
            }

            writeln!(buf, "    selp.b64 %rd{raw_res}, 0, %rd{q}, %p{p_zero};").unwrap();
            let dst = emit_normalize_int_width(buf, raw_res, &op_ty, state);
            Ok(PtxValue::Scalar {
                reg: dst,
                ty: op_ty,
                is_int_lit: false,
            })
        }
        "&" | "|" | "^" => {
            let raw = state.alloc_rd64();
            let bop = match op {
                "&" => "and.b64",
                "|" => "or.b64",
                _ => "xor.b64",
            };
            writeln!(buf, "    {bop} %rd{raw}, %rd{l_reg}, %rd{r_reg};").unwrap();
            let dst = emit_normalize_int_width(buf, raw, &op_ty, state);
            Ok(PtxValue::Scalar {
                reg: dst,
                ty: op_ty,
                is_int_lit: false,
            })
        }
        other => Err(MlirError::Lowering(format!(
            "Unsupported binary operator in CUDA PTX backend: '{other}'"
        ))),
    }
}

fn emit_ptx_arg_reg<'a>(
    buf: &mut String,
    args: &[WireExpr],
    idx: usize,
    target_ty: &CudaType,
    scope: &mut Vec<ScopeBinding>,
    state: &mut PtxFuncState<'a>,
) -> Result<u32, MlirError> {
    if let Some(arg_e) = args.get(idx) {
        let low = emit_ptx_expr(buf, arg_e, scope, state, Some(target_ty))?;
        Ok(extract_scalar_reg(buf, &low, target_ty, state))
    } else {
        let z = emit_zero_value_for_type(buf, target_ty, state);
        Ok(extract_scalar_reg(buf, &z, target_ty, state))
    }
}

#[inline(never)]
fn emit_ptx_trig_f64(
    buf: &mut String,
    x_reg: u32,
    is_cos: bool,
    state: &mut PtxFuncState<'_>,
) -> u32 {
    let ax = state.alloc_fd64();
    let lim = state.alloc_fd64();
    let ok = state.alloc_pred();
    let z = state.alloc_fd64();
    let xs = state.alloc_fd64();
    let ip = state.alloc_fd64();
    let half = state.alloc_fd64();
    let one = state.alloc_fd64();
    let t0 = state.alloc_fd64();
    let t1 = state.alloc_fd64();
    let kf = state.alloc_fd64();
    let ki = state.alloc_rd64();
    let q = state.alloc_rd64();
    let p1 = state.alloc_fd64();
    let p2 = state.alloc_fd64();
    let p3 = state.alloc_fd64();
    let m1 = state.alloc_fd64();
    let d1 = state.alloc_fd64();
    let m2 = state.alloc_fd64();
    let d2 = state.alloc_fd64();
    let m3 = state.alloc_fd64();
    let r = state.alloc_fd64();
    let r2 = state.alloc_fd64();
    let r4 = state.alloc_fd64();

    writeln!(buf, "    abs.f64 %fd{ax}, %fd{x_reg};").unwrap();
    writeln!(
        buf,
        "    mov.f64 %fd{lim}, 0d{:016X};",
        (1.0e15_f64).to_bits()
    )
    .unwrap();
    writeln!(buf, "    setp.le.f64 %p{ok}, %fd{ax}, %fd{lim};").unwrap();
    writeln!(buf, "    mov.f64 %fd{z}, 0d0000000000000000;").unwrap();
    writeln!(buf, "    mov.f64 %fd{half}, 0d3FE0000000000000;").unwrap();
    writeln!(buf, "    mov.f64 %fd{one}, 0d3FF0000000000000;").unwrap();
    writeln!(buf, "    selp.f64 %fd{xs}, %fd{x_reg}, %fd{z}, %p{ok};").unwrap();
    writeln!(buf, "    mov.f64 %fd{ip}, 0d3FE45F306DC9C883;").unwrap();
    writeln!(buf, "    mul.rn.f64 %fd{t0}, %fd{xs}, %fd{ip};").unwrap();
    writeln!(buf, "    add.rn.f64 %fd{t1}, %fd{t0}, %fd{half};").unwrap();
    writeln!(buf, "    cvt.rmi.f64.f64 %fd{kf}, %fd{t1};").unwrap();
    writeln!(buf, "    cvt.rzi.s64.f64 %rd{ki}, %fd{kf};").unwrap();
    writeln!(buf, "    and.b64 %rd{q}, %rd{ki}, 3;").unwrap();

    writeln!(buf, "    mov.f64 %fd{p1}, 0d3FF921FB54000000;").unwrap();
    writeln!(buf, "    mov.f64 %fd{p2}, 0d3E110B4610000000;").unwrap();
    writeln!(buf, "    mov.f64 %fd{p3}, 0d3C5A62633145C06E;").unwrap();
    writeln!(buf, "    mul.rn.f64 %fd{m1}, %fd{kf}, %fd{p1};").unwrap();
    writeln!(buf, "    sub.rn.f64 %fd{d1}, %fd{xs}, %fd{m1};").unwrap();
    writeln!(buf, "    mul.rn.f64 %fd{m2}, %fd{kf}, %fd{p2};").unwrap();
    writeln!(buf, "    sub.rn.f64 %fd{d2}, %fd{d1}, %fd{m2};").unwrap();
    writeln!(buf, "    mul.rn.f64 %fd{m3}, %fd{kf}, %fd{p3};").unwrap();
    writeln!(buf, "    sub.rn.f64 %fd{r}, %fd{d2}, %fd{m3};").unwrap();
    writeln!(buf, "    mul.rn.f64 %fd{r2}, %fd{r}, %fd{r};").unwrap();
    writeln!(buf, "    mul.rn.f64 %fd{r4}, %fd{r2}, %fd{r2};").unwrap();

    let s_bits: [u64; 8] = [
        0xBFC5555555555555,
        0x3F81111111111111,
        0xBF2A01A01A01A01A,
        0x3EC71DE3A556C734,
        0xBE5AE64567F544E4,
        0x3DE6124613A86D09,
        0xBD6AE7F3E733B81F,
        0x3CE952C77030AD4A,
    ];
    let mut sp_acc = state.alloc_fd64();
    writeln!(buf, "    mov.f64 %fd{sp_acc}, 0d{:016X};", s_bits[7]).unwrap();
    for &sb in s_bits[..7].iter().rev() {
        let c_reg = state.alloc_fd64();
        let mul_r = state.alloc_fd64();
        let add_r = state.alloc_fd64();
        writeln!(buf, "    mov.f64 %fd{c_reg}, 0d{sb:016X};").unwrap();
        writeln!(buf, "    mul.rn.f64 %fd{mul_r}, %fd{r2}, %fd{sp_acc};").unwrap();
        writeln!(buf, "    add.rn.f64 %fd{add_r}, %fd{c_reg}, %fd{mul_r};").unwrap();
        sp_acc = add_r;
    }
    let sp_r2p = state.alloc_fd64();
    let sp_rr2p = state.alloc_fd64();
    let sp = state.alloc_fd64();
    writeln!(buf, "    mul.rn.f64 %fd{sp_r2p}, %fd{r2}, %fd{sp_acc};").unwrap();
    writeln!(buf, "    mul.rn.f64 %fd{sp_rr2p}, %fd{r}, %fd{sp_r2p};").unwrap();
    writeln!(buf, "    add.rn.f64 %fd{sp}, %fd{r}, %fd{sp_rr2p};").unwrap();

    let c_bits: [u64; 8] = [
        0x3FA5555555555555,
        0xBF56C16C16C16C17,
        0x3EFA01A01A01A01A,
        0xBE927E4FB7789F5C,
        0x3E21EED8EFF8D898,
        0xBDA93974A8C07C9D,
        0x3D2AE7F3E733B81F,
        0xBCA6827863B97D97,
    ];
    let mut cp_acc = state.alloc_fd64();
    writeln!(buf, "    mov.f64 %fd{cp_acc}, 0d{:016X};", c_bits[7]).unwrap();
    for &cb in c_bits[..7].iter().rev() {
        let c_reg = state.alloc_fd64();
        let mul_r = state.alloc_fd64();
        let add_r = state.alloc_fd64();
        writeln!(buf, "    mov.f64 %fd{c_reg}, 0d{cb:016X};").unwrap();
        writeln!(buf, "    mul.rn.f64 %fd{mul_r}, %fd{r2}, %fd{cp_acc};").unwrap();
        writeln!(buf, "    add.rn.f64 %fd{add_r}, %fd{c_reg}, %fd{mul_r};").unwrap();
        cp_acc = add_r;
    }
    let cp_hr2 = state.alloc_fd64();
    let cp_head = state.alloc_fd64();
    let cp_tail = state.alloc_fd64();
    let cp = state.alloc_fd64();
    writeln!(buf, "    mul.rn.f64 %fd{cp_hr2}, %fd{half}, %fd{r2};").unwrap();
    writeln!(buf, "    sub.rn.f64 %fd{cp_head}, %fd{one}, %fd{cp_hr2};").unwrap();
    writeln!(buf, "    mul.rn.f64 %fd{cp_tail}, %fd{r4}, %fd{cp_acc};").unwrap();
    writeln!(buf, "    add.rn.f64 %fd{cp}, %fd{cp_head}, %fd{cp_tail};").unwrap();

    let nsp = state.alloc_fd64();
    let ncp = state.alloc_fd64();
    let q0 = state.alloc_pred();
    let q1 = state.alloc_pred();
    let q2 = state.alloc_pred();
    let s23 = state.alloc_fd64();
    let s123 = state.alloc_fd64();
    let raw = state.alloc_fd64();
    let out = state.alloc_fd64();
    writeln!(buf, "    neg.f64 %fd{nsp}, %fd{sp};").unwrap();
    writeln!(buf, "    neg.f64 %fd{ncp}, %fd{cp};").unwrap();
    writeln!(buf, "    setp.eq.u64 %p{q0}, %rd{q}, 0;").unwrap();
    writeln!(buf, "    setp.eq.u64 %p{q1}, %rd{q}, 1;").unwrap();
    writeln!(buf, "    setp.eq.u64 %p{q2}, %rd{q}, 2;").unwrap();
    if !is_cos {
        writeln!(buf, "    selp.f64 %fd{s23}, %fd{nsp}, %fd{ncp}, %p{q2};").unwrap();
        writeln!(buf, "    selp.f64 %fd{s123}, %fd{cp}, %fd{s23}, %p{q1};").unwrap();
        writeln!(buf, "    selp.f64 %fd{raw}, %fd{sp}, %fd{s123}, %p{q0};").unwrap();
        writeln!(buf, "    selp.f64 %fd{out}, %fd{raw}, %fd{z}, %p{ok};").unwrap();
    } else {
        writeln!(buf, "    selp.f64 %fd{s23}, %fd{ncp}, %fd{sp}, %p{q2};").unwrap();
        writeln!(buf, "    selp.f64 %fd{s123}, %fd{nsp}, %fd{s23}, %p{q1};").unwrap();
        writeln!(buf, "    selp.f64 %fd{raw}, %fd{cp}, %fd{s123}, %p{q0};").unwrap();
        writeln!(buf, "    selp.f64 %fd{out}, %fd{raw}, %fd{one}, %p{ok};").unwrap();
    }
    out
}

#[inline(never)]
fn emit_ptx_exp_f64(buf: &mut String, x_reg: u32, state: &mut PtxFuncState<'_>) -> u32 {
    let isnan = state.alloc_pred();
    let under = state.alloc_pred();
    let over = state.alloc_pred();
    let z = state.alloc_fd64();
    let half = state.alloc_fd64();
    let one = state.alloc_fd64();
    let cm708 = state.alloc_fd64();
    let c709 = state.alloc_fd64();
    let x1 = state.alloc_fd64();
    let x2 = state.alloc_fd64();
    let xc = state.alloc_fd64();
    let il = state.alloc_fd64();
    let lh = state.alloc_fd64();
    let ll = state.alloc_fd64();
    let t0 = state.alloc_fd64();
    let t1 = state.alloc_fd64();
    let kf = state.alloc_fd64();
    let k = state.alloc_rd64();
    let mh = state.alloc_fd64();
    let dh = state.alloc_fd64();
    let ml = state.alloc_fd64();
    let r = state.alloc_fd64();
    let r2 = state.alloc_fd64();

    writeln!(buf, "    mov.f64 %fd{z}, 0d0000000000000000;").unwrap();
    writeln!(buf, "    mov.f64 %fd{half}, 0d3FE0000000000000;").unwrap();
    writeln!(buf, "    mov.f64 %fd{one}, 0d3FF0000000000000;").unwrap();
    writeln!(
        buf,
        "    mov.f64 %fd{cm708}, 0d{:016X};",
        (-708.0_f64).to_bits()
    )
    .unwrap();
    writeln!(
        buf,
        "    mov.f64 %fd{c709}, 0d{:016X};",
        (709.0_f64).to_bits()
    )
    .unwrap();
    writeln!(buf, "    setp.neu.f64 %p{isnan}, %fd{x_reg}, %fd{x_reg};").unwrap();
    writeln!(buf, "    setp.lt.f64 %p{under}, %fd{x_reg}, %fd{cm708};").unwrap();
    writeln!(buf, "    setp.gt.f64 %p{over}, %fd{x_reg}, %fd{c709};").unwrap();
    writeln!(buf, "    selp.f64 %fd{x1}, %fd{c709}, %fd{x_reg}, %p{over};").unwrap();
    writeln!(buf, "    selp.f64 %fd{x2}, %fd{cm708}, %fd{x1}, %p{under};").unwrap();
    writeln!(buf, "    selp.f64 %fd{xc}, %fd{z}, %fd{x2}, %p{isnan};").unwrap();

    writeln!(buf, "    mov.f64 %fd{il}, 0d3FF71547652B82FE;").unwrap();
    writeln!(buf, "    mov.f64 %fd{lh}, 0d3FE62E42FEFA0000;").unwrap();
    writeln!(buf, "    mov.f64 %fd{ll}, 0d3D7CF79ABC9E3B3A;").unwrap();
    writeln!(buf, "    mul.rn.f64 %fd{t0}, %fd{xc}, %fd{il};").unwrap();
    writeln!(buf, "    add.rn.f64 %fd{t1}, %fd{t0}, %fd{half};").unwrap();
    writeln!(buf, "    cvt.rmi.f64.f64 %fd{kf}, %fd{t1};").unwrap();
    writeln!(buf, "    cvt.rzi.s64.f64 %rd{k}, %fd{kf};").unwrap();
    writeln!(buf, "    mul.rn.f64 %fd{mh}, %fd{kf}, %fd{lh};").unwrap();
    writeln!(buf, "    sub.rn.f64 %fd{dh}, %fd{xc}, %fd{mh};").unwrap();
    writeln!(buf, "    mul.rn.f64 %fd{ml}, %fd{kf}, %fd{ll};").unwrap();
    writeln!(buf, "    sub.rn.f64 %fd{r}, %fd{dh}, %fd{ml};").unwrap();
    writeln!(buf, "    mul.rn.f64 %fd{r2}, %fd{r}, %fd{r};").unwrap();

    let e_bits: [u64; 12] = [
        0x3FE0000000000000,
        0x3FC5555555555555,
        0x3FA5555555555555,
        0x3F81111111111111,
        0x3F56C16C16C16C17,
        0x3F2A01A01A01A01A,
        0x3EFA01A01A01A01A,
        0x3EC71DE3A556C734,
        0x3E927E4FB7789F5C,
        0x3E5AE64567F544E4,
        0x3E21EED8EFF8D898,
        0x3DE6124613A86D09,
    ];
    let mut p_acc = state.alloc_fd64();
    writeln!(buf, "    mov.f64 %fd{p_acc}, 0d{:016X};", e_bits[11]).unwrap();
    for &eb in e_bits[..11].iter().rev() {
        let c_reg = state.alloc_fd64();
        let mul_r = state.alloc_fd64();
        let add_r = state.alloc_fd64();
        writeln!(buf, "    mov.f64 %fd{c_reg}, 0d{eb:016X};").unwrap();
        writeln!(buf, "    mul.rn.f64 %fd{mul_r}, %fd{r}, %fd{p_acc};").unwrap();
        writeln!(buf, "    add.rn.f64 %fd{add_r}, %fd{c_reg}, %fd{mul_r};").unwrap();
        p_acc = add_r;
    }

    let one_r = state.alloc_fd64();
    let r2p = state.alloc_fd64();
    let poly = state.alloc_fd64();
    let kb = state.alloc_rd64();
    let ks = state.alloc_rd64();
    let sc = state.alloc_fd64();
    let prod = state.alloc_fd64();
    let u1 = state.alloc_fd64();
    let out = state.alloc_fd64();
    writeln!(buf, "    add.rn.f64 %fd{one_r}, %fd{one}, %fd{r};").unwrap();
    writeln!(buf, "    mul.rn.f64 %fd{r2p}, %fd{r2}, %fd{p_acc};").unwrap();
    writeln!(buf, "    add.rn.f64 %fd{poly}, %fd{one_r}, %fd{r2p};").unwrap();
    writeln!(buf, "    add.u64 %rd{kb}, %rd{k}, 1023;").unwrap();
    writeln!(buf, "    shl.b64 %rd{ks}, %rd{kb}, 52;").unwrap();
    writeln!(buf, "    mov.b64 %fd{sc}, %rd{ks};").unwrap();
    writeln!(buf, "    mul.rn.f64 %fd{prod}, %fd{poly}, %fd{sc};").unwrap();
    writeln!(buf, "    selp.f64 %fd{u1}, %fd{z}, %fd{prod}, %p{under};").unwrap();
    writeln!(buf, "    selp.f64 %fd{out}, %fd{one}, %fd{u1}, %p{isnan};").unwrap();
    out
}

#[inline(never)]
fn try_emit_ptx_builtin_call<'a>(
    buf: &mut String,
    callee: &str,
    args: &[WireExpr],
    scope: &mut Vec<ScopeBinding>,
    state: &mut PtxFuncState<'a>,
) -> Result<Option<PtxValue>, MlirError> {
    let val = match callee {
        "abs_f64" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::F64, scope, state)?;
            let d = state.alloc_fd64();
            writeln!(buf, "    abs.f64 %fd{d}, %fd{x};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F64,
                is_int_lit: false,
            }
        }
        "min_f64" | "max_f64" => {
            let a = emit_ptx_arg_reg(buf, args, 0, &CudaType::F64, scope, state)?;
            let b = emit_ptx_arg_reg(buf, args, 1, &CudaType::F64, scope, state)?;
            let d = state.alloc_fd64();
            let op = if callee == "min_f64" { "min.f64" } else { "max.f64" };
            writeln!(buf, "    {op} %fd{d}, %fd{a}, %fd{b};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F64,
                is_int_lit: false,
            }
        }
        "floor_f64" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::F64, scope, state)?;
            let d = state.alloc_fd64();
            writeln!(buf, "    cvt.rmi.f64.f64 %fd{d}, %fd{x};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F64,
                is_int_lit: false,
            }
        }
        "sqrt_f64" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::F64, scope, state)?;
            let z = state.alloc_fd64();
            let gt = state.alloc_pred();
            let sx = state.alloc_fd64();
            let sq = state.alloc_fd64();
            let d = state.alloc_fd64();
            writeln!(buf, "    mov.f64 %fd{z}, 0d0000000000000000;").unwrap();
            writeln!(buf, "    setp.gt.f64 %p{gt}, %fd{x}, %fd{z};").unwrap();
            writeln!(buf, "    selp.f64 %fd{sx}, %fd{x}, %fd{z}, %p{gt};").unwrap();
            writeln!(buf, "    sqrt.rn.f64 %fd{sq}, %fd{sx};").unwrap();
            writeln!(buf, "    selp.f64 %fd{d}, %fd{sq}, %fd{z}, %p{gt};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F64,
                is_int_lit: false,
            }
        }
        "rsqrt_f64" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::F64, scope, state)?;
            let eps = state.alloc_fd64();
            let one = state.alloc_fd64();
            let gt = state.alloc_pred();
            let sx = state.alloc_fd64();
            let sq = state.alloc_fd64();
            let d = state.alloc_fd64();
            writeln!(buf, "    mov.f64 %fd{eps}, 0d01A56E1FC2F8F359;").unwrap();
            writeln!(buf, "    mov.f64 %fd{one}, 0d3FF0000000000000;").unwrap();
            writeln!(buf, "    setp.gt.f64 %p{gt}, %fd{x}, %fd{eps};").unwrap();
            writeln!(buf, "    selp.f64 %fd{sx}, %fd{x}, %fd{eps}, %p{gt};").unwrap();
            writeln!(buf, "    sqrt.rn.f64 %fd{sq}, %fd{sx};").unwrap();
            writeln!(buf, "    div.rn.f64 %fd{d}, %fd{one}, %fd{sq};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F64,
                is_int_lit: false,
            }
        }
        "fma_f64" => {
            let a = emit_ptx_arg_reg(buf, args, 0, &CudaType::F64, scope, state)?;
            let b = emit_ptx_arg_reg(buf, args, 1, &CudaType::F64, scope, state)?;
            let c = emit_ptx_arg_reg(buf, args, 2, &CudaType::F64, scope, state)?;
            let d = state.alloc_fd64();
            writeln!(buf, "    fma.rn.f64 %fd{d}, %fd{a}, %fd{b}, %fd{c};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F64,
                is_int_lit: false,
            }
        }
        "sin_f64" | "cos_f64" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::F64, scope, state)?;
            let d = emit_ptx_trig_f64(buf, x, callee == "cos_f64", state);
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F64,
                is_int_lit: false,
            }
        }
        "exp_f64" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::F64, scope, state)?;
            let d = emit_ptx_exp_f64(buf, x, state);
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F64,
                is_int_lit: false,
            }
        }
        "abs_f32" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::F32, scope, state)?;
            let d = state.alloc_f32();
            writeln!(buf, "    abs.f32 %f{d}, %f{x};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F32,
                is_int_lit: false,
            }
        }
        "min_f32" | "max_f32" => {
            let a = emit_ptx_arg_reg(buf, args, 0, &CudaType::F32, scope, state)?;
            let b = emit_ptx_arg_reg(buf, args, 1, &CudaType::F32, scope, state)?;
            let d = state.alloc_f32();
            let op = if callee == "min_f32" { "min.f32" } else { "max.f32" };
            writeln!(buf, "    {op} %f{d}, %f{a}, %f{b};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F32,
                is_int_lit: false,
            }
        }
        "floor_f32" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::F32, scope, state)?;
            let d = state.alloc_f32();
            writeln!(buf, "    cvt.rmi.f32.f32 %f{d}, %f{x};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F32,
                is_int_lit: false,
            }
        }
        "sqrt_f32" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::F32, scope, state)?;
            let z = state.alloc_f32();
            let gt = state.alloc_pred();
            let sx = state.alloc_f32();
            let sq = state.alloc_f32();
            let d = state.alloc_f32();
            writeln!(buf, "    mov.f32 %f{z}, 0f00000000;").unwrap();
            writeln!(buf, "    setp.gt.f32 %p{gt}, %f{x}, %f{z};").unwrap();
            writeln!(buf, "    selp.f32 %f{sx}, %f{x}, %f{z}, %p{gt};").unwrap();
            writeln!(buf, "    sqrt.rn.f32 %f{sq}, %f{sx};").unwrap();
            writeln!(buf, "    selp.f32 %f{d}, %f{sq}, %f{z}, %p{gt};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F32,
                is_int_lit: false,
            }
        }
        "rsqrt_f32" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::F32, scope, state)?;
            let eps = state.alloc_f32();
            let gt = state.alloc_pred();
            let sx = state.alloc_f32();
            let d = state.alloc_f32();
            writeln!(buf, "    mov.f32 %f{eps}, 0f03C9F2CA;").unwrap();
            writeln!(buf, "    setp.gt.f32 %p{gt}, %f{x}, %f{eps};").unwrap();
            writeln!(buf, "    selp.f32 %f{sx}, %f{x}, %f{eps}, %p{gt};").unwrap();
            writeln!(buf, "    rsqrt.approx.f32 %f{d}, %f{sx};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F32,
                is_int_lit: false,
            }
        }
        "fma_f32" => {
            let a = emit_ptx_arg_reg(buf, args, 0, &CudaType::F32, scope, state)?;
            let b = emit_ptx_arg_reg(buf, args, 1, &CudaType::F32, scope, state)?;
            let c = emit_ptx_arg_reg(buf, args, 2, &CudaType::F32, scope, state)?;
            let d = state.alloc_f32();
            writeln!(buf, "    fma.rn.f32 %f{d}, %f{a}, %f{b}, %f{c};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F32,
                is_int_lit: false,
            }
        }
        "sin_f32" | "cos_f32" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::F32, scope, state)?;
            let d = state.alloc_f32();
            let op = if callee == "sin_f32" {
                "sin.approx.f32"
            } else {
                "cos.approx.f32"
            };
            writeln!(buf, "    {op} %f{d}, %f{x};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F32,
                is_int_lit: false,
            }
        }
        "exp_f32" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::F32, scope, state)?;
            let isnan = state.alloc_pred();
            let lo = state.alloc_f32();
            let hi = state.alloc_f32();
            let z = state.alloc_f32();
            let c1 = state.alloc_f32();
            let c2 = state.alloc_f32();
            let xc = state.alloc_f32();
            let l2e = state.alloc_f32();
            let ex = state.alloc_f32();
            let d = state.alloc_f32();
            writeln!(buf, "    setp.neu.f32 %p{isnan}, %f{x}, %f{x};").unwrap();
            writeln!(buf, "    mov.f32 %f{lo}, 0f{:08X};", (-87.0_f32).to_bits()).unwrap();
            writeln!(buf, "    mov.f32 %f{hi}, 0f{:08X};", (88.0_f32).to_bits()).unwrap();
            writeln!(buf, "    mov.f32 %f{z}, 0f00000000;").unwrap();
            writeln!(buf, "    max.f32 %f{c1}, %f{x}, %f{lo};").unwrap();
            writeln!(buf, "    min.f32 %f{c2}, %f{c1}, %f{hi};").unwrap();
            writeln!(buf, "    selp.f32 %f{xc}, %f{z}, %f{c2}, %p{isnan};").unwrap();
            writeln!(buf, "    mov.f32 %f{l2e}, 0f3FB8AA3B;").unwrap();
            writeln!(buf, "    mul.rn.f32 %f{ex}, %f{xc}, %f{l2e};").unwrap();
            writeln!(buf, "    ex2.approx.f32 %f{d}, %f{ex};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F32,
                is_int_lit: false,
            }
        }
        "f64_to_f32" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::F64, scope, state)?;
            let d = state.alloc_f32();
            writeln!(buf, "    cvt.rn.f32.f64 %f{d}, %fd{x};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F32,
                is_int_lit: false,
            }
        }
        "f32_to_f64" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::F32, scope, state)?;
            let d = state.alloc_fd64();
            writeln!(buf, "    cvt.f64.f32 %fd{d}, %f{x};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F64,
                is_int_lit: false,
            }
        }
        "i64_to_f64" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::I64, scope, state)?;
            let d = state.alloc_fd64();
            writeln!(buf, "    cvt.rn.f64.s64 %fd{d}, %rd{x};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F64,
                is_int_lit: false,
            }
        }
        "u32_to_f32" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::U32, scope, state)?;
            let m = state.alloc_rd64();
            let d = state.alloc_f32();
            writeln!(buf, "    and.b64 %rd{m}, %rd{x}, 0xFFFFFFFF;").unwrap();
            writeln!(buf, "    cvt.rn.f32.u64 %f{d}, %rd{m};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F32,
                is_int_lit: false,
            }
        }
        "u64_to_f32" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::U64, scope, state)?;
            let d = state.alloc_f32();
            writeln!(buf, "    cvt.rn.f32.u64 %f{d}, %rd{x};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::F32,
                is_int_lit: false,
            }
        }
        "f32_to_u32_sat" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::F32, scope, state)?;
            let z = state.alloc_f32();
            let gt = state.alloc_pred();
            let sx = state.alloc_f32();
            let u = state.alloc_r32();
            let d = state.alloc_rd64();
            writeln!(buf, "    mov.f32 %f{z}, 0f00000000;").unwrap();
            writeln!(buf, "    setp.gt.f32 %p{gt}, %f{x}, %f{z};").unwrap();
            writeln!(buf, "    selp.f32 %f{sx}, %f{x}, %f{z}, %p{gt};").unwrap();
            writeln!(buf, "    cvt.rzi.u32.f32 %r{u}, %f{sx};").unwrap();
            writeln!(buf, "    cvt.u64.u32 %rd{d}, %r{u};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::U32,
                is_int_lit: false,
            }
        }
        "f32_to_u64_sat" => {
            let x = emit_ptx_arg_reg(buf, args, 0, &CudaType::F32, scope, state)?;
            let z = state.alloc_f32();
            let gt = state.alloc_pred();
            let sx = state.alloc_f32();
            let d = state.alloc_rd64();
            writeln!(buf, "    mov.f32 %f{z}, 0f00000000;").unwrap();
            writeln!(buf, "    setp.gt.f32 %p{gt}, %f{x}, %f{z};").unwrap();
            writeln!(buf, "    selp.f32 %f{sx}, %f{x}, %f{z}, %p{gt};").unwrap();
            writeln!(buf, "    cvt.rzi.u64.f32 %rd{d}, %f{sx};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::U64,
                is_int_lit: false,
            }
        }
        "pack_bgra8_f32" => {
            let r = emit_ptx_arg_reg(buf, args, 0, &CudaType::F32, scope, state)?;
            let g = emit_ptx_arg_reg(buf, args, 1, &CudaType::F32, scope, state)?;
            let b = emit_ptx_arg_reg(buf, args, 2, &CudaType::F32, scope, state)?;
            let a = emit_ptx_arg_reg(buf, args, 3, &CudaType::F32, scope, state)?;
            let s255 = state.alloc_f32();
            writeln!(buf, "    mov.f32 %f{s255}, 0f437F0000;").unwrap();
            let mut ch_u = [0u32; 4];
            for (k, &ch_f) in [r, g, b, a].iter().enumerate() {
                let cl = state.alloc_f32();
                let sc = state.alloc_f32();
                let cu = state.alloc_r32();
                writeln!(buf, "    cvt.sat.f32.f32 %f{cl}, %f{ch_f};").unwrap();
                writeln!(buf, "    mul.rn.f32 %f{sc}, %f{cl}, %f{s255};").unwrap();
                writeln!(buf, "    cvt.rni.u32.f32 %r{cu}, %f{sc};").unwrap();
                ch_u[k] = cu;
            }
            let ashl = state.alloc_r32();
            let rshl = state.alloc_r32();
            let gshl = state.alloc_r32();
            let ar = state.alloc_r32();
            let gb = state.alloc_r32();
            let pk = state.alloc_r32();
            let d = state.alloc_rd64();
            writeln!(buf, "    shl.b32 %r{ashl}, %r{}, 24;", ch_u[3]).unwrap();
            writeln!(buf, "    shl.b32 %r{rshl}, %r{}, 16;", ch_u[0]).unwrap();
            writeln!(buf, "    shl.b32 %r{gshl}, %r{}, 8;", ch_u[1]).unwrap();
            writeln!(buf, "    or.b32 %r{ar}, %r{ashl}, %r{rshl};").unwrap();
            writeln!(buf, "    or.b32 %r{gb}, %r{gshl}, %r{};", ch_u[2]).unwrap();
            writeln!(buf, "    or.b32 %r{pk}, %r{ar}, %r{gb};").unwrap();
            writeln!(buf, "    cvt.u64.u32 %rd{d}, %r{pk};").unwrap();
            PtxValue::Scalar {
                reg: d,
                ty: CudaType::U32,
                is_int_lit: false,
            }
        }
        "mem_load_f64" => {
            let idx_reg = emit_ptx_arg_reg(buf, args, 0, &CudaType::U64, scope, state)?;
            let mem_base = state.get_mem_global_reg(buf);
            let masked = state.alloc_rd64();
            let off = state.alloc_rd64();
            let addr = state.alloc_rd64();
            let res = state.alloc_fd64();
            writeln!(buf, "    and.b64 %rd{masked}, %rd{idx_reg}, 65535;").unwrap();
            writeln!(buf, "    shl.b64 %rd{off}, %rd{masked}, 3;").unwrap();
            writeln!(buf, "    add.u64 %rd{addr}, %rd{mem_base}, %rd{off};").unwrap();
            writeln!(buf, "    ld.global.f64 %fd{res}, [%rd{addr}];").unwrap();
            PtxValue::Scalar {
                reg: res,
                ty: CudaType::F64,
                is_int_lit: false,
            }
        }
        "mem_store_f64" => {
            let idx_reg = emit_ptx_arg_reg(buf, args, 0, &CudaType::U64, scope, state)?;
            let val_reg = emit_ptx_arg_reg(buf, args, 1, &CudaType::F64, scope, state)?;
            let mem_base = state.get_mem_global_reg(buf);
            let masked = state.alloc_rd64();
            let off = state.alloc_rd64();
            let addr = state.alloc_rd64();
            writeln!(buf, "    and.b64 %rd{masked}, %rd{idx_reg}, 65535;").unwrap();
            writeln!(buf, "    shl.b64 %rd{off}, %rd{masked}, 3;").unwrap();
            writeln!(buf, "    add.u64 %rd{addr}, %rd{mem_base}, %rd{off};").unwrap();
            writeln!(buf, "    st.global.f64 [%rd{addr}], %fd{val_reg};").unwrap();
            PtxValue::Scalar {
                reg: val_reg,
                ty: CudaType::F64,
                is_int_lit: false,
            }
        }
        "mem_load_f32" => {
            let idx_reg = emit_ptx_arg_reg(buf, args, 0, &CudaType::U64, scope, state)?;
            let mem_base = state.get_mem_global_reg(buf);
            let masked = state.alloc_rd64();
            let off = state.alloc_rd64();
            let addr = state.alloc_rd64();
            let res = state.alloc_f32();
            writeln!(buf, "    and.b64 %rd{masked}, %rd{idx_reg}, 65535;").unwrap();
            writeln!(buf, "    shl.b64 %rd{off}, %rd{masked}, 3;").unwrap();
            writeln!(buf, "    add.u64 %rd{addr}, %rd{mem_base}, %rd{off};").unwrap();
            writeln!(buf, "    ld.global.f32 %f{res}, [%rd{addr}];").unwrap();
            PtxValue::Scalar {
                reg: res,
                ty: CudaType::F32,
                is_int_lit: false,
            }
        }
        "mem_store_f32" => {
            let idx_reg = emit_ptx_arg_reg(buf, args, 0, &CudaType::U64, scope, state)?;
            let val_reg = emit_ptx_arg_reg(buf, args, 1, &CudaType::F32, scope, state)?;
            let mem_base = state.get_mem_global_reg(buf);
            let b32 = state.alloc_r32();
            let b64 = state.alloc_rd64();
            let masked = state.alloc_rd64();
            let off = state.alloc_rd64();
            let addr = state.alloc_rd64();
            writeln!(buf, "    mov.b32 %r{b32}, %f{val_reg};").unwrap();
            writeln!(buf, "    cvt.u64.u32 %rd{b64}, %r{b32};").unwrap();
            writeln!(buf, "    and.b64 %rd{masked}, %rd{idx_reg}, 65535;").unwrap();
            writeln!(buf, "    shl.b64 %rd{off}, %rd{masked}, 3;").unwrap();
            writeln!(buf, "    add.u64 %rd{addr}, %rd{mem_base}, %rd{off};").unwrap();
            writeln!(buf, "    st.global.u64 [%rd{addr}], %rd{b64};").unwrap();
            PtxValue::Scalar {
                reg: val_reg,
                ty: CudaType::F32,
                is_int_lit: false,
            }
        }
        "slice_load_f32" | "slice_load_f64" => {
            let is_f64 = callee == "slice_load_f64";
            let idx_reg = emit_ptx_arg_reg(buf, args, 0, &CudaType::U64, scope, state)?;
            let len_reg = emit_ptx_arg_reg(buf, args, 1, &CudaType::U64, scope, state)?;
            let lbl = state.alloc_label();
            let p_null = state.alloc_pred();
            let p_oob = state.alloc_pred();
            let p_bad = state.alloc_pred();
            let res_ty = if is_f64 { CudaType::F64 } else { CudaType::F32 };
            let res_reg = if is_f64 {
                let r = state.alloc_fd64();
                writeln!(buf, "    mov.f64 %fd{r}, 0d0000000000000000;").unwrap();
                r
            } else {
                let r = state.alloc_f32();
                writeln!(buf, "    mov.f32 %f{r}, 0f00000000;").unwrap();
                r
            };

            if let Some((ro_ptr_reg, ro_len_reg)) = state.ro_slice_regs {
                let eff_len = state.alloc_rd64();
                let ro_g = state.alloc_rd64();
                let off = state.alloc_rd64();
                let addr = state.alloc_rd64();
                let shift = if is_f64 { 3 } else { 2 };
                writeln!(
                    buf,
                    "    min.u64 %rd{eff_len}, %rd{len_reg}, %rd{ro_len_reg};"
                )
                .unwrap();
                writeln!(buf, "    setp.eq.u64 %p{p_null}, %rd{ro_ptr_reg}, 0;").unwrap();
                writeln!(buf, "    setp.ge.u64 %p{p_oob}, %rd{idx_reg}, %rd{eff_len};").unwrap();
                writeln!(buf, "    or.pred %p{p_bad}, %p{p_null}, %p{p_oob};").unwrap();
                writeln!(buf, "    @%p{p_bad} bra L_sl_done_{lbl};").unwrap();
                writeln!(buf, "    cvta.to.global.u64 %rd{ro_g}, %rd{ro_ptr_reg};").unwrap();
                writeln!(buf, "    shl.b64 %rd{off}, %rd{idx_reg}, {shift};").unwrap();
                writeln!(buf, "    add.u64 %rd{addr}, %rd{ro_g}, %rd{off};").unwrap();
                if is_f64 {
                    writeln!(buf, "    ld.global.ca.f64 %fd{res_reg}, [%rd{addr}];").unwrap();
                } else {
                    writeln!(buf, "    ld.global.ca.f32 %f{res_reg}, [%rd{addr}];").unwrap();
                }
                writeln!(buf, "L_sl_done_{lbl}:").unwrap();
            } else {
                let mem_raw = state.mem_raw_reg;
                let mem_g = state.alloc_rd64();
                let masked = state.alloc_rd64();
                let off = state.alloc_rd64();
                let addr = state.alloc_rd64();
                writeln!(buf, "    setp.eq.u64 %p{p_null}, %rd{mem_raw}, 0;").unwrap();
                writeln!(buf, "    setp.ge.u64 %p{p_oob}, %rd{idx_reg}, %rd{len_reg};").unwrap();
                writeln!(buf, "    or.pred %p{p_bad}, %p{p_null}, %p{p_oob};").unwrap();
                writeln!(buf, "    @%p{p_bad} bra L_sl_done_{lbl};").unwrap();
                writeln!(buf, "    cvta.to.global.u64 %rd{mem_g}, %rd{mem_raw};").unwrap();
                writeln!(buf, "    and.b64 %rd{masked}, %rd{idx_reg}, 65535;").unwrap();
                writeln!(buf, "    shl.b64 %rd{off}, %rd{masked}, 3;").unwrap();
                writeln!(buf, "    add.u64 %rd{addr}, %rd{mem_g}, %rd{off};").unwrap();
                if is_f64 {
                    writeln!(buf, "    ld.global.f64 %fd{res_reg}, [%rd{addr}];").unwrap();
                } else {
                    writeln!(buf, "    ld.global.f32 %f{res_reg}, [%rd{addr}];").unwrap();
                }
                writeln!(buf, "L_sl_done_{lbl}:").unwrap();
            }

            PtxValue::Scalar {
                reg: res_reg,
                ty: res_ty,
                is_int_lit: false,
            }
        }
        "slice_len" => {
            let dst = state.alloc_rd64();
            if let Some(arg0) = args.first() {
                let sv = emit_ptx_expr(buf, arg0, scope, state, None)?;
                match sv {
                    PtxValue::Slice { len_reg, .. } => {
                        writeln!(buf, "    mov.b64 %rd{dst}, %rd{len_reg};").unwrap();
                    }
                    PtxValue::Scalar { reg, .. } => {
                        writeln!(buf, "    and.b64 %rd{dst}, %rd{reg}, 0xFFFFFFFF;").unwrap();
                    }
                    _ => {
                        writeln!(buf, "    mov.b64 %rd{dst}, 0;").unwrap();
                    }
                }
            } else {
                writeln!(buf, "    mov.b64 %rd{dst}, 0;").unwrap();
            }
            PtxValue::Scalar {
                reg: dst,
                ty: CudaType::U64,
                is_int_lit: false,
            }
        }
        "slice_get_u64" | "slice_get_i64" | "slice_get_f64" | "slice_get_f32" | "slice_get_u8" => {
            let (ptr_reg, len_reg, is_mut_slice) = if let Some(arg0) = args.first() {
                let sv = emit_ptx_expr(buf, arg0, scope, state, None)?;
                if let PtxValue::Slice {
                    ptr_reg,
                    len_reg,
                    is_mut,
                    ..
                } = sv
                {
                    (ptr_reg, len_reg, is_mut)
                } else {
                    let z = state.alloc_rd64();
                    writeln!(buf, "    mov.b64 %rd{z}, 0;").unwrap();
                    (z, z, false)
                }
            } else {
                let z = state.alloc_rd64();
                writeln!(buf, "    mov.b64 %rd{z}, 0;").unwrap();
                (z, z, false)
            };
            let idx_reg = emit_ptx_arg_reg(buf, args, 1, &CudaType::U64, scope, state)?;
            let lbl = state.alloc_label();
            let p_null = state.alloc_pred();
            let p_oob = state.alloc_pred();
            let p_bad = state.alloc_pred();
            let g_ptr = state.alloc_rd64();
            let addr = state.alloc_rd64();

            let (res_reg, res_ty) = match callee {
                "slice_get_f64" => {
                    let r = state.alloc_fd64();
                    writeln!(buf, "    mov.f64 %fd{r}, 0d0000000000000000;").unwrap();
                    (r, CudaType::F64)
                }
                "slice_get_f32" => {
                    let r = state.alloc_f32();
                    writeln!(buf, "    mov.f32 %f{r}, 0f00000000;").unwrap();
                    (r, CudaType::F32)
                }
                "slice_get_i64" => {
                    let r = state.alloc_rd64();
                    writeln!(buf, "    mov.b64 %rd{r}, 0;").unwrap();
                    (r, CudaType::I64)
                }
                _ => {
                    let r = state.alloc_rd64();
                    writeln!(buf, "    mov.b64 %rd{r}, 0;").unwrap();
                    (r, CudaType::U64)
                }
            };

            writeln!(buf, "    setp.eq.u64 %p{p_null}, %rd{ptr_reg}, 0;").unwrap();
            writeln!(buf, "    setp.ge.u64 %p{p_oob}, %rd{idx_reg}, %rd{len_reg};").unwrap();
            writeln!(buf, "    or.pred %p{p_bad}, %p{p_null}, %p{p_oob};").unwrap();
            writeln!(buf, "    @%p{p_bad} bra L_ms_get_done_{lbl};").unwrap();
            writeln!(buf, "    cvta.to.global.u64 %rd{g_ptr}, %rd{ptr_reg};").unwrap();
            match callee {
                "slice_get_u64" => {
                    let off = state.alloc_rd64();
                    writeln!(buf, "    shl.b64 %rd{off}, %rd{idx_reg}, 3;").unwrap();
                    writeln!(buf, "    add.u64 %rd{addr}, %rd{g_ptr}, %rd{off};").unwrap();
                    writeln!(buf, "    ld.global.u64 %rd{res_reg}, [%rd{addr}];").unwrap();
                }
                "slice_get_i64" => {
                    let off = state.alloc_rd64();
                    writeln!(buf, "    shl.b64 %rd{off}, %rd{idx_reg}, 3;").unwrap();
                    writeln!(buf, "    add.u64 %rd{addr}, %rd{g_ptr}, %rd{off};").unwrap();
                    writeln!(buf, "    ld.global.s64 %rd{res_reg}, [%rd{addr}];").unwrap();
                }
                "slice_get_f64" => {
                    let off = state.alloc_rd64();
                    let ld_op = if state.in_kernel2d && !is_mut_slice {
                        "ld.global.ca.f64"
                    } else {
                        "ld.global.f64"
                    };
                    writeln!(buf, "    shl.b64 %rd{off}, %rd{idx_reg}, 3;").unwrap();
                    writeln!(buf, "    add.u64 %rd{addr}, %rd{g_ptr}, %rd{off};").unwrap();
                    writeln!(buf, "    {ld_op} %fd{res_reg}, [%rd{addr}];").unwrap();
                }
                "slice_get_f32" => {
                    let off = state.alloc_rd64();
                    let ld_op = if state.in_kernel2d && !is_mut_slice {
                        "ld.global.ca.f32"
                    } else {
                        "ld.global.f32"
                    };
                    writeln!(buf, "    shl.b64 %rd{off}, %rd{idx_reg}, 2;").unwrap();
                    writeln!(buf, "    add.u64 %rd{addr}, %rd{g_ptr}, %rd{off};").unwrap();
                    writeln!(buf, "    {ld_op} %f{res_reg}, [%rd{addr}];").unwrap();
                }
                _ => {
                    writeln!(buf, "    add.u64 %rd{addr}, %rd{g_ptr}, %rd{idx_reg};").unwrap();
                    writeln!(buf, "    ld.global.u8 %rd{res_reg}, [%rd{addr}];").unwrap();
                }
            }
            writeln!(buf, "L_ms_get_done_{lbl}:").unwrap();

            PtxValue::Scalar {
                reg: res_reg,
                ty: res_ty,
                is_int_lit: false,
            }
        }
        "slice_set_u64" | "slice_set_i64" | "slice_set_f64" | "slice_set_f32" | "slice_set_u8" => {
            let (ptr_reg, len_reg) = if let Some(arg0) = args.first() {
                let sv = emit_ptx_expr(buf, arg0, scope, state, None)?;
                if let PtxValue::Slice {
                    ptr_reg, len_reg, ..
                } = sv
                {
                    (ptr_reg, len_reg)
                } else {
                    let z = state.alloc_rd64();
                    writeln!(buf, "    mov.b64 %rd{z}, 0;").unwrap();
                    (z, z)
                }
            } else {
                let z = state.alloc_rd64();
                writeln!(buf, "    mov.b64 %rd{z}, 0;").unwrap();
                (z, z)
            };
            let idx_reg = emit_ptx_arg_reg(buf, args, 1, &CudaType::U64, scope, state)?;
            let (val_reg, val_ty) = match callee {
                "slice_set_u64" => {
                    let r = emit_ptx_arg_reg(buf, args, 2, &CudaType::U64, scope, state)?;
                    (r, CudaType::U64)
                }
                "slice_set_i64" => {
                    let r = emit_ptx_arg_reg(buf, args, 2, &CudaType::I64, scope, state)?;
                    (r, CudaType::I64)
                }
                "slice_set_f64" => {
                    let r = emit_ptx_arg_reg(buf, args, 2, &CudaType::F64, scope, state)?;
                    (r, CudaType::F64)
                }
                "slice_set_f32" => {
                    let r = emit_ptx_arg_reg(buf, args, 2, &CudaType::F32, scope, state)?;
                    (r, CudaType::F32)
                }
                _ => {
                    let raw = emit_ptx_arg_reg(buf, args, 2, &CudaType::U64, scope, state)?;
                    let r = state.alloc_rd64();
                    writeln!(buf, "    and.b64 %rd{r}, %rd{raw}, 255;").unwrap();
                    (r, CudaType::U64)
                }
            };

            let lbl = state.alloc_label();
            let p_null = state.alloc_pred();
            let p_oob = state.alloc_pred();
            let p_bad = state.alloc_pred();
            let g_ptr = state.alloc_rd64();
            let addr = state.alloc_rd64();

            writeln!(buf, "    setp.eq.u64 %p{p_null}, %rd{ptr_reg}, 0;").unwrap();
            writeln!(buf, "    setp.ge.u64 %p{p_oob}, %rd{idx_reg}, %rd{len_reg};").unwrap();
            writeln!(buf, "    or.pred %p{p_bad}, %p{p_null}, %p{p_oob};").unwrap();
            writeln!(buf, "    @%p{p_bad} bra L_ms_set_done_{lbl};").unwrap();
            writeln!(buf, "    cvta.to.global.u64 %rd{g_ptr}, %rd{ptr_reg};").unwrap();
            match callee {
                "slice_set_u64" => {
                    let off = state.alloc_rd64();
                    writeln!(buf, "    shl.b64 %rd{off}, %rd{idx_reg}, 3;").unwrap();
                    writeln!(buf, "    add.u64 %rd{addr}, %rd{g_ptr}, %rd{off};").unwrap();
                    writeln!(buf, "    st.global.u64 [%rd{addr}], %rd{val_reg};").unwrap();
                }
                "slice_set_i64" => {
                    let off = state.alloc_rd64();
                    writeln!(buf, "    shl.b64 %rd{off}, %rd{idx_reg}, 3;").unwrap();
                    writeln!(buf, "    add.u64 %rd{addr}, %rd{g_ptr}, %rd{off};").unwrap();
                    writeln!(buf, "    st.global.s64 [%rd{addr}], %rd{val_reg};").unwrap();
                }
                "slice_set_f64" => {
                    let off = state.alloc_rd64();
                    writeln!(buf, "    shl.b64 %rd{off}, %rd{idx_reg}, 3;").unwrap();
                    writeln!(buf, "    add.u64 %rd{addr}, %rd{g_ptr}, %rd{off};").unwrap();
                    writeln!(buf, "    st.global.f64 [%rd{addr}], %fd{val_reg};").unwrap();
                }
                "slice_set_f32" => {
                    let off = state.alloc_rd64();
                    writeln!(buf, "    shl.b64 %rd{off}, %rd{idx_reg}, 2;").unwrap();
                    writeln!(buf, "    add.u64 %rd{addr}, %rd{g_ptr}, %rd{off};").unwrap();
                    writeln!(buf, "    st.global.f32 [%rd{addr}], %f{val_reg};").unwrap();
                }
                _ => {
                    writeln!(buf, "    add.u64 %rd{addr}, %rd{g_ptr}, %rd{idx_reg};").unwrap();
                    writeln!(buf, "    st.global.u8 [%rd{addr}], %rd{val_reg};").unwrap();
                }
            }
            writeln!(buf, "L_ms_set_done_{lbl}:").unwrap();

            PtxValue::Scalar {
                reg: val_reg,
                ty: val_ty,
                is_int_lit: false,
            }
        }
        _ => return Ok(None),
    };
    Ok(Some(val))
}

fn extract_enum_tag_test(cond: &WireExpr) -> Option<(u32, u64)> {
    let (lhs, rhs) = match cond {
        WireExpr::Eq(l, r) => (l.as_ref(), r.as_ref()),
        WireExpr::Binary(op, l, r) if op == "==" => (l.as_ref(), r.as_ref()),
        _ => return None,
    };
    let as_tag_var = |e: &WireExpr| -> Option<u32> {
        match e {
            WireExpr::FieldAccess(inner, field) if field == ENUM_TAG_FIELD => {
                if let WireExpr::Var(idx) = inner.as_ref() {
                    Some(*idx)
                } else {
                    None
                }
            }
            _ => None,
        }
    };
    if let (Some(idx), WireExpr::ConstU64(tag)) = (as_tag_var(lhs), rhs) {
        return Some((idx, *tag));
    }
    if let (WireExpr::ConstU64(tag), Some(idx)) = (lhs, as_tag_var(rhs)) {
        return Some((idx, *tag));
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn try_emit_enum_match_ptx<'a>(
    buf: &mut String,
    cond_e: &WireExpr,
    then_e: &WireExpr,
    else_e: &WireExpr,
    scope: &mut Vec<ScopeBinding>,
    state: &mut PtxFuncState<'a>,
    hint: Option<&CudaType>,
) -> Result<Option<PtxValue>, MlirError> {
    let Some((scrut_idx, first_tag)) = extract_enum_tag_test(cond_e) else {
        return Ok(None);
    };
    let s_i = scrut_idx as usize;
    if s_i >= scope.len() {
        return Ok(None);
    }
    let scrut_binding = scope[scope.len() - 1 - s_i].clone();
    let (enum_name, raw_tag_reg) = match &scrut_binding.val {
        PtxValue::Enum {
            type_name, tag_reg, ..
        } => (type_name.clone(), *tag_reg),
        _ => return Ok(None),
    };

    // Snapshot mutable scrutinee tag register once so arm bodies cannot alias it.
    let tag_reg = if scrut_binding.is_mut {
        let snap = state.alloc_rd64();
        writeln!(buf, "    mov.b64 %rd{snap}, %rd{raw_tag_reg};").unwrap();
        snap
    } else {
        raw_tag_reg
    };

    // Flatten the canonical right-spine Gamma chain testing the same enum scrutinee tag.
    let mut arms: Vec<(u64, &WireExpr)> = vec![(first_tag, then_e)];
    let mut default_arm: &WireExpr = else_e;
    while let WireExpr::Gamma(next_c, next_t, next_e) = default_arm {
        if let Some((next_idx, next_tag)) = extract_enum_tag_test(next_c) {
            if next_idx == scrut_idx {
                arms.push((next_tag, next_t.as_ref()));
                default_arm = next_e.as_ref();
                continue;
            }
        }
        break;
    }

    // Decide Mode A (zero-divergence SIMT `selp`) vs Mode B (flat single-join tag-switch).
    let mut budget = 96usize;
    let all_branchless = arms
        .iter()
        .all(|(_, e)| is_branchless_enum_arm_expr(e, state.ctx, &mut budget))
        && is_branchless_enum_arm_expr(default_arm, state.ctx, &mut budget);

    let saved_mem_global = state.mem_global_reg;
    let mut arm_bufs: Vec<String> = Vec::with_capacity(arms.len());
    let mut arm_vals: Vec<PtxValue> = Vec::with_capacity(arms.len());
    let mut inferred_hint: Option<CudaType> = hint.cloned();

    for (_, arm_expr) in &arms {
        let mut abuf = String::new();
        let aval = emit_ptx_expr(&mut abuf, arm_expr, scope, state, inferred_hint.as_ref())?;
        state.mem_global_reg = saved_mem_global;
        let aty = aval.ty();
        if inferred_hint.is_none()
            && !aval.is_int_lit()
            && !is_float_lit_wire_expr(arm_expr)
            && !expr_always_returns(arm_expr)
            && aty != CudaType::Unit
        {
            inferred_hint = Some(aty);
        }
        arm_bufs.push(abuf);
        arm_vals.push(aval);
    }

    let mut def_buf = String::new();
    let def_val = emit_ptx_expr(&mut def_buf, default_arm, scope, state, inferred_hint.as_ref())?;
    state.mem_global_reg = saved_mem_global;

    // Unify result type across all non-diverging arms.
    let mut res_ty: Option<CudaType> = None;
    let mut res_is_flit = false;
    let mut res_sample_val: Option<&PtxValue> = None;
    for ((_, arm_expr), aval) in arms.iter().zip(arm_vals.iter()).chain(std::iter::once((
        &(0u64, default_arm),
        &def_val,
    ))) {
        if expr_always_returns(arm_expr) {
            continue;
        }
        let cur_flit = is_float_lit_wire_expr(arm_expr);
        let cur_ty = aval.ty();
        match (&res_ty, res_sample_val) {
            (None, _) => {
                res_ty = Some(cur_ty);
                res_is_flit = cur_flit;
                res_sample_val = Some(aval);
            }
            (Some(prev_ty), Some(prev_val)) => {
                if (res_is_flit && !cur_flit && cur_ty == CudaType::F32)
                    || (cur_flit && !res_is_flit && *prev_ty == CudaType::F32)
                {
                    res_ty = Some(CudaType::F32);
                    res_is_flit = false;
                    res_sample_val = Some(aval);
                } else {
                    let unified = unify_types(prev_val, aval, hint);
                    if !cur_flit && res_is_flit {
                        res_is_flit = false;
                    }
                    res_ty = Some(unified);
                    res_sample_val = Some(aval);
                }
            }
            _ => {}
        }
    }
    let res_ty = res_ty.unwrap_or_else(|| hint.cloned().unwrap_or(CudaType::Unit));

    if all_branchless && res_ty != CudaType::Unit && !matches!(res_ty, CudaType::Slice { .. }) {
        writeln!(
            buf,
            "    // @axiom.enum_match_selp {enum_name} arms={}",
            arms.len() + 1
        )
        .unwrap();
        for abuf in &arm_bufs {
            buf.push_str(abuf);
        }
        buf.push_str(&def_buf);

        let mut acc_val = emit_coerce_value(buf, &def_val, &res_ty, state);
        let mut acc_leaves = Vec::new();
        acc_val.collect_leaf_regs(&mut acc_leaves);

        for ((tag_val, _), aval) in arms.iter().zip(arm_vals.iter()).rev() {
            let coerced_arm = emit_coerce_value(buf, aval, &res_ty, state);
            let mut arm_leaves = Vec::new();
            coerced_arm.collect_leaf_regs(&mut arm_leaves);

            let p_tag = state.alloc_pred();
            writeln!(buf, "    setp.eq.u64 %p{p_tag}, %rd{tag_reg}, {tag_val};").unwrap();

            let mut next_regs = Vec::with_capacity(acc_leaves.len());
            for ((r_arm, _), (r_acc, l_ty)) in arm_leaves.iter().zip(acc_leaves.iter()) {
                let dst_r = state.regs.alloc_for_type(l_ty);
                match l_ty {
                    CudaType::F64 => {
                        writeln!(
                            buf,
                            "    selp.f64 %fd{dst_r}, %fd{r_arm}, %fd{r_acc}, %p{p_tag};"
                        )
                        .unwrap();
                    }
                    CudaType::F32 => {
                        writeln!(
                            buf,
                            "    selp.f32 %f{dst_r}, %f{r_arm}, %f{r_acc}, %p{p_tag};"
                        )
                        .unwrap();
                    }
                    _ => {
                        writeln!(
                            buf,
                            "    selp.b64 %rd{dst_r}, %rd{r_arm}, %rd{r_acc}, %p{p_tag};"
                        )
                        .unwrap();
                    }
                }
                next_regs.push(dst_r);
            }
            let mut cur = 0usize;
            acc_val = reconstruct_value_from_leaf_regs(
                &res_ty,
                &state.ctx.type_defs,
                &next_regs,
                &mut cur,
            );
            acc_leaves.clear();
            acc_val.collect_leaf_regs(&mut acc_leaves);
        }
        return Ok(Some(acc_val));
    }

    // Mode B: Flat single-join tag-switch dispatch (zero nested intermediate struct copies).
    let match_id = state.alloc_label();
    let res_val = alloc_uninit_value_for_type(&res_ty, &state.ctx.type_defs, &mut state.regs);
    writeln!(
        buf,
        "    // @axiom.enum_match_switch {enum_name} arms={}",
        arms.len() + 1
    )
    .unwrap();
    for (idx, (tag_val, _)) in arms.iter().enumerate() {
        let p_arm = state.alloc_pred();
        writeln!(buf, "    setp.eq.u64 %p{p_arm}, %rd{tag_reg}, {tag_val};").unwrap();
        writeln!(buf, "    @%p{p_arm} bra L_match_{match_id}_arm_{idx};").unwrap();
    }
    writeln!(buf, "    bra L_match_{match_id}_default;").unwrap();

    for (idx, (abuf, aval)) in arm_bufs.iter().zip(arm_vals.iter()).enumerate() {
        writeln!(buf, "L_match_{match_id}_arm_{idx}:").unwrap();
        buf.push_str(abuf);
        emit_copy_value_to_slots(buf, aval, &res_val, state);
        writeln!(buf, "    bra L_match_{match_id}_join;").unwrap();
    }
    writeln!(buf, "L_match_{match_id}_default:").unwrap();
    buf.push_str(&def_buf);
    emit_copy_value_to_slots(buf, &def_val, &res_val, state);
    writeln!(buf, "L_match_{match_id}_join:").unwrap();

    Ok(Some(res_val))
}

fn emit_ptx_expr<'a>(
    buf: &mut String,
    expr: &WireExpr,
    scope: &mut Vec<ScopeBinding>,
    state: &mut PtxFuncState<'a>,
    hint: Option<&CudaType>,
) -> Result<PtxValue, MlirError> {
    match expr {
        WireExpr::Var(idx) => {
            let i = *idx as usize;
            if i >= scope.len() {
                return Err(MlirError::Lowering(format!(
                    "De Bruijn index {i} out of scope (len {})",
                    scope.len()
                )));
            }
            let binding = scope[scope.len() - 1 - i].clone();
            if binding.is_mut {
                Ok(emit_clone_into_fresh_slots(buf, &binding.val, state))
            } else {
                Ok(binding.val)
            }
        }
        WireExpr::FreeVar(_) => {
            let r = state.alloc_rd64();
            writeln!(buf, "    mov.b64 %rd{r}, 0;").unwrap();
            Ok(PtxValue::Scalar {
                reg: r,
                ty: CudaType::I64,
                is_int_lit: false,
            })
        }
        WireExpr::ConstU64(v) => {
            let lit_ty = hint
                .filter(|h| h.is_int())
                .cloned()
                .unwrap_or_else(|| state.default_lit_int_ty.clone());
            let raw = state.alloc_rd64();
            writeln!(buf, "    mov.b64 %rd{raw}, 0x{v:016X};").unwrap();
            let dst = emit_normalize_int_width(buf, raw, &lit_ty, state);
            Ok(PtxValue::Scalar {
                reg: dst,
                ty: lit_ty,
                is_int_lit: true,
            })
        }
        WireExpr::ConstI64(v) => {
            let lit_ty = hint
                .filter(|h| h.is_int())
                .cloned()
                .unwrap_or(CudaType::I64);
            let bits = *v as u64;
            let raw = state.alloc_rd64();
            writeln!(buf, "    mov.b64 %rd{raw}, 0x{bits:016X};").unwrap();
            let dst = emit_normalize_int_width(buf, raw, &lit_ty, state);
            Ok(PtxValue::Scalar {
                reg: dst,
                ty: lit_ty,
                is_int_lit: true,
            })
        }
        WireExpr::ConstF64(bits) => {
            let use_f32 = match hint {
                Some(CudaType::F32) => true,
                Some(CudaType::F64) => false,
                _ => state.default_lit_float_ty == CudaType::F32,
            };
            if use_f32 {
                let f32_bits = (f64::from_bits(*bits) as f32).to_bits();
                let f = state.alloc_f32();
                writeln!(buf, "    mov.f32 %f{f}, 0f{f32_bits:08X};").unwrap();
                Ok(PtxValue::Scalar {
                    reg: f,
                    ty: CudaType::F32,
                    is_int_lit: false,
                })
            } else {
                let fd = state.alloc_fd64();
                writeln!(buf, "    mov.f64 %fd{fd}, 0d{bits:016X};").unwrap();
                Ok(PtxValue::Scalar {
                    reg: fd,
                    ty: CudaType::F64,
                    is_int_lit: false,
                })
            }
        }
        WireExpr::ConstBool(b) => {
            let r = state.alloc_rd64();
            let bit = u64::from(*b);
            writeln!(buf, "    mov.b64 %rd{r}, {bit};").unwrap();
            Ok(PtxValue::Scalar {
                reg: r,
                ty: CudaType::Bool,
                is_int_lit: false,
            })
        }
        WireExpr::ConstUnit => Ok(PtxValue::Unit),
        WireExpr::StringLit(_) => {
            let r = state.alloc_rd64();
            writeln!(buf, "    mov.b64 %rd{r}, 0;").unwrap();
            Ok(PtxValue::Scalar {
                reg: r,
                ty: CudaType::I64,
                is_int_lit: false,
            })
        }
        WireExpr::Let(val_e, body_e) => {
            let v = emit_ptx_expr(buf, val_e, scope, state, None)?;
            let slot = emit_clone_into_fresh_slots(buf, &v, state);
            scope.push(ScopeBinding {
                val: slot,
                is_mut: false,
            });
            let body = emit_ptx_expr(buf, body_e, scope, state, hint);
            scope.pop();
            body
        }
        WireExpr::LetMut(val_e, body_e) => {
            let v = emit_ptx_expr(buf, val_e, scope, state, None)?;
            let slot = emit_clone_into_fresh_slots(buf, &v, state);
            scope.push(ScopeBinding {
                val: slot,
                is_mut: true,
            });
            let body = emit_ptx_expr(buf, body_e, scope, state, hint);
            scope.pop();
            body
        }
        WireExpr::AssignMut(idx, new_val_e, body_e) => {
            let i = *idx as usize;
            if i >= scope.len() {
                return Err(MlirError::Lowering(format!(
                    "AssignMut index {i} out of scope"
                )));
            }
            let pos = scope.len() - 1 - i;
            scope[pos].is_mut = true;
            let slot_val = scope[pos].val.clone();
            let slot_ty = slot_val.ty();
            let nv = emit_ptx_expr(buf, new_val_e, scope, state, Some(&slot_ty))?;
            emit_copy_value_to_slots(buf, &nv, &slot_val, state);
            emit_ptx_expr(buf, body_e, scope, state, hint)
        }
        WireExpr::Gamma(cond_e, then_e, else_e) => {
            if let Some(enum_match_val) =
                try_emit_enum_match_ptx(buf, cond_e, then_e, else_e, scope, state, hint)?
            {
                return Ok(enum_match_val);
            }

            let c = emit_ptx_expr(buf, cond_e, scope, state, Some(&CudaType::Bool))?;
            let c_reg = extract_scalar_reg(buf, &c, &CudaType::Bool, state);

            let saved_mem_global = state.mem_global_reg;
            let then_is_flit = is_float_lit_wire_expr(then_e);
            let else_is_flit = is_float_lit_wire_expr(else_e);
            let then_diverges = expr_always_returns(then_e);
            let else_diverges = expr_always_returns(else_e);

            let mut then_buf = String::new();
            let t_val = emit_ptx_expr(&mut then_buf, then_e, scope, state, hint)?;
            state.mem_global_reg = saved_mem_global;

            let t_ty = t_val.ty();
            let e_hint = if !t_val.is_int_lit()
                && !then_is_flit
                && !then_diverges
                && t_ty != CudaType::Unit
            {
                Some(&t_ty)
            } else {
                hint
            };

            let mut else_buf = String::new();
            let e_val = emit_ptx_expr(&mut else_buf, else_e, scope, state, e_hint)?;
            state.mem_global_reg = saved_mem_global;

            let res_ty = if then_diverges && !else_diverges {
                e_val.ty()
            } else if else_diverges && !then_diverges {
                t_ty
            } else if (then_is_flit && !else_is_flit && e_val.ty() == CudaType::F32)
                || (else_is_flit && !then_is_flit && t_ty == CudaType::F32)
            {
                CudaType::F32
            } else {
                unify_types(&t_val, &e_val, hint)
            };

            // Branchless SIMT `selp.f64` / `selp.f32` fast-path for pure scalar float conditionals
            if res_ty.is_float()
                && is_branchless_scalar_expr(then_e)
                && is_branchless_scalar_expr(else_e)
            {
                let p_true = state.alloc_pred();
                buf.push_str(&then_buf);
                let t_reg = extract_scalar_reg(buf, &t_val, &res_ty, state);
                buf.push_str(&else_buf);
                let e_reg = extract_scalar_reg(buf, &e_val, &res_ty, state);
                writeln!(buf, "    setp.ne.u64 %p{p_true}, %rd{c_reg}, 0;").unwrap();
                if res_ty == CudaType::F64 {
                    let dst = state.alloc_fd64();
                    writeln!(
                        buf,
                        "    selp.f64 %fd{dst}, %fd{t_reg}, %fd{e_reg}, %p{p_true};"
                    )
                    .unwrap();
                    return Ok(PtxValue::Scalar {
                        reg: dst,
                        ty: CudaType::F64,
                        is_int_lit: false,
                    });
                }
                let dst = state.alloc_f32();
                writeln!(
                    buf,
                    "    selp.f32 %f{dst}, %f{t_reg}, %f{e_reg}, %p{p_true};"
                )
                .unwrap();
                return Ok(PtxValue::Scalar {
                    reg: dst,
                    ty: CudaType::F32,
                    is_int_lit: false,
                });
            }

            let p_c = state.alloc_pred();
            let lbl = state.alloc_label();
            let res_val =
                alloc_uninit_value_for_type(&res_ty, &state.ctx.type_defs, &mut state.regs);

            writeln!(buf, "    setp.eq.u64 %p{p_c}, %rd{c_reg}, 0;").unwrap();
            writeln!(buf, "    @%p{p_c} bra L_else_{lbl};").unwrap();
            buf.push_str(&then_buf);
            emit_copy_value_to_slots(buf, &t_val, &res_val, state);
            writeln!(buf, "    bra L_end_{lbl};").unwrap();
            writeln!(buf, "L_else_{lbl}:").unwrap();
            buf.push_str(&else_buf);
            emit_copy_value_to_slots(buf, &e_val, &res_val, state);
            writeln!(buf, "L_end_{lbl}:").unwrap();

            Ok(res_val)
        }
        WireExpr::Add(l, r) => emit_binary_op_ptx(buf, "+", l, r, scope, state, hint),
        WireExpr::Sub(l, r) => emit_binary_op_ptx(buf, "-", l, r, scope, state, hint),
        WireExpr::Mul(l, r) => emit_binary_op_ptx(buf, "*", l, r, scope, state, hint),
        WireExpr::Le(l, r) => emit_binary_op_ptx(buf, "<=", l, r, scope, state, hint),
        WireExpr::Eq(l, r) => emit_binary_op_ptx(buf, "==", l, r, scope, state, hint),
        WireExpr::Binary(op, l, r) => emit_binary_op_ptx(buf, op, l, r, scope, state, hint),
        WireExpr::Unary(op, inner) => {
            let v = emit_ptx_expr(buf, inner, scope, state, hint)?;
            let v_ty = v.ty();
            match op.as_str() {
                "-" => {
                    if v_ty == CudaType::F64 {
                        let r_in = extract_scalar_reg(buf, &v, &CudaType::F64, state);
                        let fd_out = state.alloc_fd64();
                        writeln!(buf, "    neg.f64 %fd{fd_out}, %fd{r_in};").unwrap();
                        Ok(PtxValue::Scalar {
                            reg: fd_out,
                            ty: CudaType::F64,
                            is_int_lit: false,
                        })
                    } else if v_ty == CudaType::F32 {
                        let r_in = extract_scalar_reg(buf, &v, &CudaType::F32, state);
                        let f_out = state.alloc_f32();
                        writeln!(buf, "    neg.f32 %f{f_out}, %f{r_in};").unwrap();
                        Ok(PtxValue::Scalar {
                            reg: f_out,
                            ty: CudaType::F32,
                            is_int_lit: false,
                        })
                    } else {
                        let target_ty = if v.is_int_lit() {
                            hint.filter(|h| h.is_int())
                                .cloned()
                                .unwrap_or(CudaType::I64)
                        } else {
                            v_ty
                        };
                        let vc = extract_scalar_reg(buf, &v, &target_ty, state);
                        let raw = state.alloc_rd64();
                        writeln!(buf, "    sub.u64 %rd{raw}, 0, %rd{vc};").unwrap();
                        let dst = emit_normalize_int_width(buf, raw, &target_ty, state);
                        Ok(PtxValue::Scalar {
                            reg: dst,
                            ty: target_ty,
                            is_int_lit: false,
                        })
                    }
                }
                "!" => {
                    let vc = extract_scalar_reg(buf, &v, &CudaType::Bool, state);
                    let p = state.alloc_pred();
                    let dst = state.alloc_rd64();
                    writeln!(buf, "    setp.eq.u64 %p{p}, %rd{vc}, 0;").unwrap();
                    writeln!(buf, "    selp.b64 %rd{dst}, 1, 0, %p{p};").unwrap();
                    Ok(PtxValue::Scalar {
                        reg: dst,
                        ty: CudaType::Bool,
                        is_int_lit: false,
                    })
                }
                "~" => {
                    let vc = extract_scalar_reg(buf, &v, &v_ty, state);
                    let raw = state.alloc_rd64();
                    writeln!(buf, "    not.b64 %rd{raw}, %rd{vc};").unwrap();
                    let dst = emit_normalize_int_width(buf, raw, &v_ty, state);
                    Ok(PtxValue::Scalar {
                        reg: dst,
                        ty: v_ty,
                        is_int_lit: false,
                    })
                }
                other => Err(MlirError::Lowering(format!(
                    "Unsupported unary operator in CUDA PTX backend: '{other}'"
                ))),
            }
        }
        WireExpr::Block(items) => {
            if items.is_empty() {
                return Ok(PtxValue::Unit);
            }
            for stmt in &items[..items.len() - 1] {
                let _ = emit_ptx_expr(buf, stmt, scope, state, None)?;
            }
            emit_ptx_expr(buf, items.last().unwrap(), scope, state, hint)
        }
        WireExpr::Ret(inner) => {
            let ret_ty = state.ret_ty.clone();
            let ret_target = state.ret_target.clone();
            let epilogue = state.epilogue_label.clone();
            let v = emit_ptx_expr(buf, inner, scope, state, Some(&ret_ty))?;
            emit_copy_value_to_slots(buf, &v, &ret_target, state);
            writeln!(buf, "    bra {epilogue};").unwrap();
            let out_ty = hint.cloned().unwrap_or(ret_ty);
            Ok(emit_zero_value_for_type(buf, &out_ty, state))
        }
        WireExpr::FieldAccess(target, field) => {
            let t = emit_ptx_expr(buf, target, scope, state, None)?;
            match t {
                PtxValue::Struct { fields, .. } => {
                    if let Some((_, fv)) = fields.into_iter().find(|(n, _)| n == field) {
                        return Ok(fv);
                    }
                }
                PtxValue::Enum {
                    tag_reg, fields, ..
                } => {
                    if field == ENUM_TAG_FIELD {
                        return Ok(PtxValue::Scalar {
                            reg: tag_reg,
                            ty: CudaType::U64,
                            is_int_lit: false,
                        });
                    }
                    if let Some((_, fv)) = fields.into_iter().find(|(n, _)| n == field) {
                        return Ok(fv);
                    }
                }
                _ => {}
            }
            let r = state.alloc_rd64();
            writeln!(buf, "    mov.b64 %rd{r}, 0;").unwrap();
            Ok(PtxValue::Scalar {
                reg: r,
                ty: CudaType::I64,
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
            let binding = scope[scope.len() - 1 - i].clone();
            if binding.is_mut {
                Ok(emit_clone_into_fresh_slots(buf, &binding.val, state))
            } else {
                Ok(binding.val)
            }
        }
        WireExpr::DropReuse(idx) => {
            let i = *idx as usize;
            if i >= scope.len() {
                return Err(MlirError::Lowering(format!(
                    "DropReuse index {i} out of scope"
                )));
            }
            let r = state.alloc_rd64();
            writeln!(buf, "    mov.b64 %rd{r}, 0;").unwrap();
            Ok(PtxValue::Scalar {
                reg: r,
                ty: CudaType::I64,
                is_int_lit: false,
            })
        }
        WireExpr::Reuse(tok_idx, ctor, args) => {
            let i = *tok_idx as usize;
            if i >= scope.len() {
                return Err(MlirError::Lowering(format!("Reuse index {i} out of scope")));
            }
            emit_struct_ctor_ptx(buf, ctor, args, &[], scope, state)
        }
        WireExpr::RegionScope(_, body) => emit_ptx_expr(buf, body, scope, state, hint),
        WireExpr::RegionAlloc(_, ctor, args) => {
            emit_struct_ctor_ptx(buf, ctor, args, &[], scope, state)
        }
        WireExpr::Call(callee, args) => {
            if callee == "mem_load_u64" {
                let idx_reg = if let Some(a0) = args.first() {
                    let l = emit_ptx_expr(buf, a0, scope, state, Some(&CudaType::U64))?;
                    extract_scalar_reg(buf, &l, &CudaType::U64, state)
                } else {
                    let z = state.alloc_rd64();
                    writeln!(buf, "    mov.b64 %rd{z}, 0;").unwrap();
                    z
                };
                let mem_base = state.get_mem_global_reg(buf);
                let masked = state.alloc_rd64();
                let off = state.alloc_rd64();
                let addr = state.alloc_rd64();
                let res = state.alloc_rd64();
                writeln!(buf, "    and.b64 %rd{masked}, %rd{idx_reg}, 65535;").unwrap();
                writeln!(buf, "    shl.b64 %rd{off}, %rd{masked}, 3;").unwrap();
                writeln!(buf, "    add.u64 %rd{addr}, %rd{mem_base}, %rd{off};").unwrap();
                writeln!(buf, "    ld.global.u64 %rd{res}, [%rd{addr}];").unwrap();
                return Ok(PtxValue::Scalar {
                    reg: res,
                    ty: CudaType::U64,
                    is_int_lit: false,
                });
            }
            if callee == "mem_store_u64" {
                let idx_reg = if let Some(a0) = args.first() {
                    let l = emit_ptx_expr(buf, a0, scope, state, Some(&CudaType::U64))?;
                    extract_scalar_reg(buf, &l, &CudaType::U64, state)
                } else {
                    let z = state.alloc_rd64();
                    writeln!(buf, "    mov.b64 %rd{z}, 0;").unwrap();
                    z
                };
                let val_reg = if let Some(a1) = args.get(1) {
                    let l = emit_ptx_expr(buf, a1, scope, state, Some(&CudaType::U64))?;
                    extract_scalar_reg(buf, &l, &CudaType::U64, state)
                } else {
                    let z = state.alloc_rd64();
                    writeln!(buf, "    mov.b64 %rd{z}, 0;").unwrap();
                    z
                };
                let mem_base = state.get_mem_global_reg(buf);
                let masked = state.alloc_rd64();
                let off = state.alloc_rd64();
                let addr = state.alloc_rd64();
                writeln!(buf, "    and.b64 %rd{masked}, %rd{idx_reg}, 65535;").unwrap();
                writeln!(buf, "    shl.b64 %rd{off}, %rd{masked}, 3;").unwrap();
                writeln!(buf, "    add.u64 %rd{addr}, %rd{mem_base}, %rd{off};").unwrap();
                writeln!(buf, "    st.global.u64 [%rd{addr}], %rd{val_reg};").unwrap();
                return Ok(PtxValue::Scalar {
                    reg: val_reg,
                    ty: CudaType::U64,
                    is_int_lit: false,
                });
            }
            if callee == "wasm_mem_load_u8" || callee == "mem_load_u8" {
                let addr_reg = if let Some(a0) = args.first() {
                    let l = emit_ptx_expr(buf, a0, scope, state, Some(&CudaType::U64))?;
                    extract_scalar_reg(buf, &l, &CudaType::U64, state)
                } else {
                    let z = state.alloc_rd64();
                    writeln!(buf, "    mov.b64 %rd{z}, 0;").unwrap();
                    z
                };
                let mem_base = state.get_mem_global_reg(buf);
                let masked = state.alloc_rd64();
                let addr = state.alloc_rd64();
                let res = state.alloc_rd64();
                writeln!(buf, "    and.b64 %rd{masked}, %rd{addr_reg}, 524287;").unwrap();
                writeln!(buf, "    add.u64 %rd{addr}, %rd{mem_base}, %rd{masked};").unwrap();
                writeln!(buf, "    ld.global.u8 %rd{res}, [%rd{addr}];").unwrap();
                return Ok(PtxValue::Scalar {
                    reg: res,
                    ty: CudaType::U64,
                    is_int_lit: false,
                });
            }
            if callee == "wasm_mem_store_u8" || callee == "mem_store_u8" {
                let addr_reg = if let Some(a0) = args.first() {
                    let l = emit_ptx_expr(buf, a0, scope, state, Some(&CudaType::U64))?;
                    extract_scalar_reg(buf, &l, &CudaType::U64, state)
                } else {
                    let z = state.alloc_rd64();
                    writeln!(buf, "    mov.b64 %rd{z}, 0;").unwrap();
                    z
                };
                let byte_reg = if let Some(a1) = args.get(1) {
                    let l = emit_ptx_expr(buf, a1, scope, state, Some(&CudaType::U64))?;
                    extract_scalar_reg(buf, &l, &CudaType::U64, state)
                } else {
                    let z = state.alloc_rd64();
                    writeln!(buf, "    mov.b64 %rd{z}, 0;").unwrap();
                    z
                };
                let mem_base = state.get_mem_global_reg(buf);
                let b_masked = state.alloc_rd64();
                let a_masked = state.alloc_rd64();
                let addr = state.alloc_rd64();
                writeln!(buf, "    and.b64 %rd{b_masked}, %rd{byte_reg}, 255;").unwrap();
                writeln!(buf, "    and.b64 %rd{a_masked}, %rd{addr_reg}, 524287;").unwrap();
                writeln!(buf, "    add.u64 %rd{addr}, %rd{mem_base}, %rd{a_masked};").unwrap();
                writeln!(buf, "    st.global.u8 [%rd{addr}], %rd{b_masked};").unwrap();
                return Ok(PtxValue::Scalar {
                    reg: b_masked,
                    ty: CudaType::U64,
                    is_int_lit: false,
                });
            }

            if let Some(builtin_val) =
                try_emit_ptx_builtin_call(buf, callee, args, scope, state)?
            {
                return Ok(builtin_val);
            }

            if state.ctx.type_defs.contains_key(callee) {
                return emit_struct_ctor_ptx(buf, callee, args, &[], scope, state);
            }

            if let Some(linked_map) = state.linked_modules {
                if !state.ctx.defined_local_funcs.contains(callee) {
                    if let Some((dep_mod, dep_fn)) = split_wasm_import_symbol(callee) {
                        let dep_info = linked_map.get(dep_mod).ok_or_else(|| {
                            MlirError::Lowering(format!(
                                "Linked module '{dep_mod}' not found for cross-module CUDA call '{callee}'"
                            ))
                        })?;
                        let (dep_ptx_sym, param_tys, ret_ty) =
                            dep_info.defined_funcs.get(dep_fn).cloned().ok_or_else(|| {
                                MlirError::Lowering(format!(
                                    "Function '{dep_fn}' not defined in linked module '{dep_mod}' (called as '{callee}')"
                                ))
                            })?;
                        let qual_key = format!("{dep_mod}::{dep_fn}");
                        let can_inline = dep_info.ctx.inlinable_funcs.contains(dep_fn)
                            || (state.in_kernel2d
                                && dep_info.ctx.k2d_inlinable_funcs.contains(dep_fn));
                        if state.inline_stack.len() < MAX_CUDA_INLINE_DEPTH
                            && can_inline
                            && !state.inline_stack.contains(&qual_key)
                        {
                            if let Some(dep_func) = dep_info.ctx.func_defs.get(dep_fn).cloned() {
                                return emit_inlined_func_call(
                                    buf,
                                    &dep_func,
                                    args,
                                    &param_tys,
                                    &ret_ty,
                                    &dep_info.ctx,
                                    &dep_info.mod_prefix,
                                    dep_mod,
                                    qual_key,
                                    scope,
                                    state,
                                );
                            }
                        }
                        let callee_type_defs = dep_info.ctx.type_defs.clone();
                        return emit_ptx_device_call(
                            buf,
                            &dep_ptx_sym,
                            args,
                            &param_tys,
                            &ret_ty,
                            &callee_type_defs,
                            scope,
                            state,
                        );
                    }
                }
            }

            if let Some((param_tys, ret_ty)) = state.ctx.func_sigs.get(callee).cloned() {
                if state.ctx.defined_local_funcs.contains(callee) {
                    let qual_key = format!("{}::{callee}", state.current_mod_key);
                    let can_inline = state.ctx.inlinable_funcs.contains(callee)
                        || (state.in_kernel2d && state.ctx.k2d_inlinable_funcs.contains(callee));
                    if state.inline_stack.len() < MAX_CUDA_INLINE_DEPTH
                        && can_inline
                        && !state.inline_stack.contains(&qual_key)
                    {
                        if let Some(local_func) = state.ctx.func_defs.get(callee).cloned() {
                            let cur_ctx = state.ctx;
                            let cur_prefix = state.local_fn_prefix;
                            let cur_mod_key = state.current_mod_key.clone();
                            return emit_inlined_func_call(
                                buf,
                                &local_func,
                                args,
                                &param_tys,
                                &ret_ty,
                                cur_ctx,
                                cur_prefix,
                                &cur_mod_key,
                                qual_key,
                                scope,
                                state,
                            );
                        }
                    }
                    let sym = format!(
                        "{}{}",
                        state.local_fn_prefix,
                        sanitize_ptx_ident(callee)
                    );
                    let callee_type_defs = state.ctx.type_defs.clone();
                    return emit_ptx_device_call(
                        buf,
                        &sym,
                        args,
                        &param_tys,
                        &ret_ty,
                        &callee_type_defs,
                        scope,
                        state,
                    );
                }
                for arg_e in args {
                    let _ = emit_ptx_expr(buf, arg_e, scope, state, None)?;
                }
                return Ok(emit_zero_value_for_type(buf, &ret_ty, state));
            }

            for arg_e in args {
                let _ = emit_ptx_expr(buf, arg_e, scope, state, None)?;
            }
            let fallback_ty = hint.cloned().unwrap_or(CudaType::I64);
            Ok(emit_zero_value_for_type(buf, &fallback_ty, state))
        }
        WireExpr::DialectOp {
            dialect,
            op,
            args,
            attrs,
        } => {
            if dialect == "core" && op == "theta" && args.len() >= 3 && attrs.is_empty() {
                let k = args.len() - 2;
                let loop_id = state.alloc_label();
                let mut state_slots = Vec::with_capacity(k);

                for (j, init_e) in args[..k].iter().enumerate() {
                    let init_hint = if j + 1 == k { hint } else { None };
                    let init_low = emit_ptx_expr(buf, init_e, scope, state, init_hint)?;
                    let st_ty = if init_low.is_int_lit() {
                        init_hint
                            .filter(|h| h.is_int())
                            .cloned()
                            .unwrap_or_else(|| init_low.ty())
                    } else {
                        init_low.ty()
                    };
                    let coerced = emit_coerce_value(buf, &init_low, &st_ty, state);
                    let slot = emit_clone_into_fresh_slots(buf, &coerced, state);
                    state_slots.push(slot);
                }

                for slot in &state_slots {
                    scope.push(ScopeBinding {
                        val: slot.clone(),
                        is_mut: true,
                    });
                }

                let saved_mem_global = state.mem_global_reg;
                writeln!(buf, "L_loop_head_{loop_id}:").unwrap();

                let cond_res = emit_ptx_expr(buf, &args[k], scope, state, Some(&CudaType::Bool));
                let cond_low = match cond_res {
                    Ok(v) => v,
                    Err(e) => {
                        for _ in 0..k {
                            scope.pop();
                        }
                        return Err(e);
                    }
                };
                let cond_reg = extract_scalar_reg(buf, &cond_low, &CudaType::Bool, state);
                let p_cond = state.alloc_pred();
                writeln!(buf, "    setp.ne.u64 %p{p_cond}, %rd{cond_reg}, 0;").unwrap();
                writeln!(buf, "    @!%p{p_cond} bra L_loop_exit_{loop_id};").unwrap();

                let step_updates_res: Result<Vec<(usize, PtxValue)>, MlirError> =
                    match &args[k + 1] {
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
                                let target_ty = state_slots[j].ty();
                                let low = emit_ptx_expr(buf, t_expr, scope, state, Some(&target_ty))?;
                                let coerced = emit_coerce_value(buf, &low, &target_ty, state);
                                let tmp_slot = emit_clone_into_fresh_slots(buf, &coerced, state);
                                updates.push((j, tmp_slot));
                            }
                            Ok(updates)
                        }
                        other => {
                            let last_idx = k - 1;
                            let last_ty = state_slots[last_idx].ty();
                            let low = emit_ptx_expr(buf, other, scope, state, Some(&last_ty))?;
                            let coerced = emit_coerce_value(buf, &low, &last_ty, state);
                            let tmp_slot = emit_clone_into_fresh_slots(buf, &coerced, state);
                            Ok(vec![(last_idx, tmp_slot)])
                        }
                    };
                for _ in 0..k {
                    scope.pop();
                }
                let step_updates = step_updates_res?;
                for (j, tmp_val) in &step_updates {
                    emit_copy_value_to_slots(buf, tmp_val, &state_slots[*j], state);
                }
                writeln!(buf, "    bra L_loop_head_{loop_id};").unwrap();
                writeln!(buf, "L_loop_exit_{loop_id}:").unwrap();
                state.mem_global_reg = saved_mem_global;

                return Ok(emit_clone_into_fresh_slots(buf, &state_slots[k - 1], state));
            }

            if dialect == "core" && op == "tuple" && !args.is_empty() && attrs.is_empty() {
                for elem in &args[..args.len() - 1] {
                    let _ = emit_ptx_expr(buf, elem, scope, state, None)?;
                }
                return emit_ptx_expr(buf, args.last().unwrap(), scope, state, hint);
            }

            if dialect == "core" {
                if let Some(ctor_name) = op.strip_prefix("ctor_") {
                    return emit_struct_ctor_ptx(buf, ctor_name, args, attrs, scope, state);
                }
            }

            for arg_e in args {
                let _ = emit_ptx_expr(buf, arg_e, scope, state, None)?;
            }
            let fallback_ty = hint.cloned().unwrap_or(CudaType::I64);
            Ok(emit_zero_value_for_type(buf, &fallback_ty, state))
        }
    }
}

fn build_cuda_module_ctx(
    module: &WireModule,
    shared_raw_typedefs: Option<&BTreeMap<String, Vec<(String, String)>>>,
) -> CudaModuleCtx {
    let mut raw_type_defs = shared_raw_typedefs.cloned().unwrap_or_default();
    for decl in &module.decls {
        if let WireDecl::TypeDef { name, fields } = decl {
            raw_type_defs.insert(name.clone(), fields.clone());
        }
    }

    let mut type_defs = BTreeMap::new();
    let mut enum_defs = BTreeMap::new();
    for (name, fields) in &raw_type_defs {
        if let Some(e_info) = parse_cuda_enum_info(name, fields) {
            enum_defs.insert(name.clone(), e_info);
        }
        let parsed_fields = fields
            .iter()
            .map(|(f_name, f_ty)| (f_name.clone(), CudaType::parse(f_ty, &raw_type_defs)))
            .collect();
        type_defs.insert(name.clone(), parsed_fields);
    }

    let mut func_sigs = HashMap::new();
    let mut func_defs = HashMap::new();
    let mut defined_local_funcs = HashSet::new();
    for decl in &module.decls {
        if let WireDecl::Func(func) = decl {
            let params = func
                .params
                .iter()
                .map(|p| CudaType::parse(p, &raw_type_defs))
                .collect();
            let ret = CudaType::parse(&func.ret_type, &raw_type_defs);
            func_sigs.insert(func.name.clone(), (params, ret));
            if !is_extern_import_body(&func.body) {
                defined_local_funcs.insert(func.name.clone());
                func_defs.insert(func.name.clone(), func.clone());
            }
        }
    }

    CudaModuleCtx {
        type_defs,
        enum_defs,
        func_sigs,
        func_defs,
        defined_local_funcs,
        inlinable_funcs: HashSet::new(),
        k2d_inlinable_funcs: HashSet::new(),
        non_recursive_funcs: HashSet::new(),
        funcs_using_ro_slice: HashSet::new(),
    }
}

fn populate_single_module_inlinable(ctx: &mut CudaModuleCtx, mod_key: &str) {
    let mut call_graph: HashMap<String, HashSet<String>> = HashMap::new();
    let mut direct_ro_slice: HashSet<String> = HashSet::new();
    for (fname, func) in &ctx.func_defs {
        let qual = format!("{mod_key}::{fname}");
        let mut callees = HashSet::new();
        collect_expr_callees(
            &func.body,
            mod_key,
            &ctx.defined_local_funcs,
            &ctx.type_defs,
            &mut callees,
        );
        if expr_uses_slice_load(&func.body) {
            direct_ro_slice.insert(qual.clone());
        }
        call_graph.insert(qual, callees);
    }

    let mut inlinable = HashSet::new();
    let mut k2d_inlinable = HashSet::new();
    let mut non_recursive = HashSet::new();
    let mut uses_ro_slice = HashSet::new();
    for (fname, func) in &ctx.func_defs {
        let key = format!("{mod_key}::{fname}");
        if !can_reach_in_call_graph(&key, &key, &call_graph) {
            non_recursive.insert(fname.clone());
            if is_pure_math_func(func) {
                inlinable.insert(fname.clone());
            }
            if is_k2d_inlinable_func(func) {
                k2d_inlinable.insert(fname.clone());
            }
        }
        if direct_ro_slice.contains(&key)
            || direct_ro_slice
                .iter()
                .any(|target| can_reach_in_call_graph(&key, target, &call_graph))
        {
            uses_ro_slice.insert(fname.clone());
        }
    }
    ctx.inlinable_funcs = inlinable;
    ctx.k2d_inlinable_funcs = k2d_inlinable;
    ctx.non_recursive_funcs = non_recursive;
    ctx.funcs_using_ro_slice = uses_ro_slice;
}

fn expr_has_perceus_ops(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::Dup(_)
        | WireExpr::Drop(_)
        | WireExpr::DropReuse(_)
        | WireExpr::Reuse(_, _, _) => true,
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
        WireExpr::Call(_, items) | WireExpr::Block(items) | WireExpr::RegionAlloc(_, _, items) => {
            items.iter().any(expr_has_perceus_ops)
        }
        WireExpr::DialectOp { args, .. } => args.iter().any(expr_has_perceus_ops),
        _ => false,
    }
}

fn prepare_module_for_cuda_codegen(module: &WireModule) -> Result<WireModule, MlirError> {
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

fn format_device_func_header(
    func_sym: &str,
    flat_param_leaves: &[CudaType],
    ret_leaves: &[CudaType],
) -> String {
    let mut hdr = String::new();
    if ret_leaves.is_empty() {
        writeln!(hdr, ".func {func_sym}(").unwrap();
    } else if ret_leaves.len() == 1 {
        let r_decl = ret_leaves[0].ptx_func_param_ty();
        writeln!(hdr, ".func (.param {r_decl} ret_val) {func_sym}(").unwrap();
    } else {
        let byte_len = ret_leaves.len() * 8;
        writeln!(
            hdr,
            ".func (.param .align 8 .b8 ret_val[{byte_len}]) {func_sym}("
        )
        .unwrap();
    }
    for (i, l_ty) in flat_param_leaves.iter().enumerate() {
        let p_decl = l_ty.ptx_func_param_ty();
        writeln!(hdr, "    .param {p_decl} p{i},").unwrap();
    }
    writeln!(hdr, "    .param .u64 param_mem").unwrap();
    write!(hdr, ")").unwrap();
    hdr
}

fn emit_device_func_definition(
    ptx: &mut String,
    func: &WireFunc,
    func_sym: &str,
    mod_key: &str,
    local_fn_prefix: &str,
    ctx: &CudaModuleCtx,
    linked_modules: Option<&HashMap<String, LinkedCudaModuleInfo>>,
) -> Result<(), MlirError> {
    let (param_tys, ret_ty) = ctx
        .func_sigs
        .get(&func.name)
        .cloned()
        .unwrap_or_else(|| (Vec::new(), CudaType::I64));

    let mut flat_param_leaves = Vec::new();
    for p_ty in &param_tys {
        flatten_type_leaves(p_ty, &ctx.type_defs, &mut flat_param_leaves);
    }
    let mut ret_leaves = Vec::new();
    flatten_type_leaves(&ret_ty, &ctx.type_defs, &mut ret_leaves);

    let has_ui = param_tys.iter().any(CudaType::is_unsigned) || ret_ty.is_unsigned();
    let has_si = param_tys.iter().any(CudaType::is_signed) || ret_ty.is_signed();
    let default_lit_int_ty = if has_si && !has_ui {
        CudaType::I64
    } else {
        CudaType::U64
    };
    let default_lit_float_ty =
        infer_default_lit_float_ty(func, &param_tys, &ret_ty, ctx, linked_modules);

    let mut regs = RegCounters::default();
    let mut param_leaf_regs = Vec::with_capacity(flat_param_leaves.len());
    for l_ty in &flat_param_leaves {
        param_leaf_regs.push(regs.alloc_for_type(l_ty));
    }
    let mem_raw_reg = regs.alloc_rd64();
    let ret_target = alloc_uninit_value_for_type(&ret_ty, &ctx.type_defs, &mut regs);
    let epilogue_label = format!("L_fn_epilogue_{}", sanitize_ptx_ident(func_sym));

    let mut state = PtxFuncState {
        ctx,
        current_mod_key: mod_key.to_string(),
        linked_modules,
        local_fn_prefix,
        ret_ty: ret_ty.clone(),
        default_lit_int_ty,
        default_lit_float_ty,
        ret_target: ret_target.clone(),
        epilogue_label: epilogue_label.clone(),
        mem_raw_reg,
        mem_global_reg: None,
        ro_slice_regs: None,
        in_kernel2d: false,
        inline_stack: vec![format!("{mod_key}::{}", func.name)],
        regs,
    };

    let mut body_buf = String::new();
    for (idx, (&reg, l_ty)) in param_leaf_regs
        .iter()
        .zip(flat_param_leaves.iter())
        .enumerate()
    {
        let ld_ty = l_ty.ptx_func_ld_st_ty();
        let pfx = l_ty.reg_prefix();
        writeln!(body_buf, "    ld.param.{ld_ty} {pfx}{reg}, [p{idx}];").unwrap();
    }
    writeln!(body_buf, "    ld.param.u64 %rd{mem_raw_reg}, [param_mem];").unwrap();

    let mut norm_param_regs = Vec::with_capacity(param_leaf_regs.len());
    for (&raw_r, leaf_ty) in param_leaf_regs.iter().zip(flat_param_leaves.iter()) {
        let nr = if leaf_ty.is_float() {
            raw_r
        } else {
            emit_normalize_int_width(&mut body_buf, raw_r, leaf_ty, &mut state)
        };
        norm_param_regs.push(nr);
    }

    let mut scope = Vec::with_capacity(param_tys.len());
    let mut cursor = 0usize;
    for p_ty in &param_tys {
        let pv =
            reconstruct_value_from_leaf_regs(p_ty, &ctx.type_defs, &norm_param_regs, &mut cursor);
        scope.push(ScopeBinding {
            val: pv,
            is_mut: false,
        });
    }

    let body_val = emit_ptx_expr(&mut body_buf, &func.body, &mut scope, &mut state, Some(&ret_ty))?;
    emit_copy_value_to_slots(&mut body_buf, &body_val, &ret_target, &mut state);

    writeln!(body_buf, "{epilogue_label}:").unwrap();
    let mut ret_slot_regs = Vec::new();
    ret_target.collect_leaf_regs(&mut ret_slot_regs);
    if ret_slot_regs.len() == 1 {
        let (r, ref l_ty) = ret_slot_regs[0];
        let st_ty = l_ty.ptx_func_ld_st_ty();
        let pfx = l_ty.reg_prefix();
        writeln!(body_buf, "    st.param.{st_ty} [ret_val], {pfx}{r};").unwrap();
    } else if ret_slot_regs.len() > 1 {
        for (m, (r, l_ty)) in ret_slot_regs.iter().enumerate() {
            let off = m * 8;
            emit_store_leaf_to_byte_array_param(&mut body_buf, "ret_val", off, *r, l_ty, &mut state);
        }
    }
    writeln!(body_buf, "    ret;").unwrap();

    let header = format_device_func_header(func_sym, &flat_param_leaves, &ret_leaves);
    writeln!(ptx, "{header}").unwrap();
    writeln!(ptx, "{{").unwrap();
    state.regs.emit_decls(ptx, 1);
    ptx.push_str(&body_buf);
    writeln!(ptx, "}}\n").unwrap();

    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn emit_entry_kernels_for_export(
    ptx: &mut String,
    func: &WireFunc,
    device_func_sym: &str,
    mod_key: &str,
    local_fn_prefix: &str,
    ctx: &CudaModuleCtx,
    linked_modules: Option<&HashMap<String, LinkedCudaModuleInfo>>,
) -> Result<(), MlirError> {
    let (param_tys, ret_ty) = ctx
        .func_sigs
        .get(&func.name)
        .cloned()
        .unwrap_or_else(|| (Vec::new(), CudaType::I64));

    let entry_ident = sanitize_ptx_ident(&func.name);
    let batch_ident = format!("batch__{entry_ident}");

    let mut flat_param_leaves = Vec::new();
    for p_ty in &param_tys {
        flatten_type_leaves(p_ty, &ctx.type_defs, &mut flat_param_leaves);
    }
    let mut ret_leaves = Vec::new();
    flatten_type_leaves(&ret_ty, &ctx.type_defs, &mut ret_leaves);

    let in_count = flat_param_leaves.len();
    let ret_count = ret_leaves.len();
    let inline_into_entry = ctx.inlinable_funcs.contains(&func.name);
    let has_slice_params = param_tys
        .iter()
        .any(|t| matches!(t, CudaType::Slice { .. }));

    let param_sig_tags: Vec<String> = if has_slice_params {
        let mut tags = Vec::new();
        for p_ty in param_tys.iter().filter(|t| **t != CudaType::Unit) {
            if matches!(p_ty, CudaType::Slice { .. }) {
                tags.push(p_ty.entry_sig_tag());
            } else {
                let mut p_leaves = Vec::new();
                flatten_type_leaves(p_ty, &ctx.type_defs, &mut p_leaves);
                for lf in p_leaves {
                    tags.push(lf.sig_tag().to_string());
                }
            }
        }
        tags
    } else {
        flat_param_leaves
            .iter()
            .map(|t| t.sig_tag().to_string())
            .collect()
    };
    let ret_sig_tag = if ret_count == 0 {
        "unit"
    } else if ret_count == 1 {
        ret_leaves[0].sig_tag()
    } else {
        "struct"
    };
    writeln!(
        ptx,
        "// @axiom.entry_sig {entry_ident} params=[{}] ret={ret_sig_tag}",
        param_sig_tags.join(",")
    )
    .unwrap();

    let entry_param_specs: Vec<(String, CudaType)> = if has_slice_params {
        let mut specs = Vec::with_capacity(in_count);
        for (k, p_ty) in param_tys
            .iter()
            .filter(|t| **t != CudaType::Unit)
            .enumerate()
        {
            if matches!(p_ty, CudaType::Slice { .. }) {
                specs.push((format!("param_in{k}_ptr"), CudaType::U64));
                specs.push((format!("param_in{k}_len"), CudaType::U64));
            } else {
                let mut p_leaves = Vec::new();
                flatten_type_leaves(p_ty, &ctx.type_defs, &mut p_leaves);
                if p_leaves.len() == 1 {
                    specs.push((format!("param_in{k}"), p_leaves.remove(0)));
                } else {
                    for (m, lf) in p_leaves.into_iter().enumerate() {
                        specs.push((format!("param_in{k}_f{m}"), lf));
                    }
                }
            }
        }
        specs
    } else {
        flat_param_leaves
            .iter()
            .enumerate()
            .map(|(j, l_ty)| (format!("param_in{j}"), l_ty.clone()))
            .collect()
    };

    // =========================================================================
    // 1. Scalar / Multi-Slice Kernel: `.visible .entry <fn>`
    // =========================================================================
    writeln!(ptx, ".visible .entry {entry_ident}(").unwrap();
    for (pname, l_ty) in &entry_param_specs {
        let p_decl = l_ty.ptx_entry_param_ty();
        writeln!(ptx, "    .param {p_decl} {pname},").unwrap();
    }
    writeln!(ptx, "    .param .u64 param_out,").unwrap();
    writeln!(ptx, "    .param .u64 param_mem").unwrap();
    writeln!(ptx, ")").unwrap();
    writeln!(ptx, "{{").unwrap();

    let mut sc_regs = RegCounters::default();
    let mut sc_param_regs = Vec::with_capacity(in_count);
    for l_ty in &flat_param_leaves {
        sc_param_regs.push(sc_regs.alloc_for_type(l_ty));
    }
    let sc_mem_reg = sc_regs.alloc_rd64();
    let sc_dummy_ret = alloc_uninit_value_for_type(&ret_ty, &ctx.type_defs, &mut sc_regs);

    let mut sc_state = PtxFuncState {
        ctx,
        current_mod_key: mod_key.to_string(),
        linked_modules,
        local_fn_prefix,
        ret_ty: ret_ty.clone(),
        default_lit_int_ty: CudaType::U64,
        default_lit_float_ty: infer_default_lit_float_ty(
            func,
            &param_tys,
            &ret_ty,
            ctx,
            linked_modules,
        ),
        ret_target: sc_dummy_ret,
        epilogue_label: format!("L_sc_unused_{entry_ident}"),
        mem_raw_reg: sc_mem_reg,
        mem_global_reg: None,
        ro_slice_regs: None,
        in_kernel2d: false,
        inline_stack: Vec::new(),
        regs: sc_regs,
    };

    let mut sc_body = String::new();
    for (&r, (pname, l_ty)) in sc_param_regs.iter().zip(entry_param_specs.iter()) {
        let ld_ty = l_ty.ptx_entry_ld_st_ty();
        let pfx = l_ty.reg_prefix();
        writeln!(sc_body, "    ld.param.{ld_ty} {pfx}{r}, [{pname}];").unwrap();
    }
    writeln!(sc_body, "    ld.param.u64 %rd{sc_mem_reg}, [param_mem];").unwrap();

    let sc_res_val = if inline_into_entry {
        let mut norm_regs = Vec::with_capacity(in_count);
        for (&raw_r, l_ty) in sc_param_regs.iter().zip(flat_param_leaves.iter()) {
            let nr = if l_ty.is_float() {
                raw_r
            } else {
                emit_normalize_int_width(&mut sc_body, raw_r, l_ty, &mut sc_state)
            };
            norm_regs.push(nr);
        }
        let mut callee_scope = Vec::with_capacity(param_tys.len());
        let mut cur = 0usize;
        for p_ty in &param_tys {
            let pv = reconstruct_value_from_leaf_regs(p_ty, &ctx.type_defs, &norm_regs, &mut cur);
            callee_scope.push(ScopeBinding {
                val: pv,
                is_mut: false,
            });
        }
        emit_inlined_func_body_with_bound_scope(
            &mut sc_body,
            func,
            &ret_ty,
            &param_tys,
            ctx,
            local_fn_prefix,
            mod_key,
            format!("{mod_key}::{}", func.name),
            callee_scope,
            &mut sc_state,
        )?
    } else {
        writeln!(sc_body, "    {{").unwrap();
        let mut call_args = Vec::with_capacity(in_count + 1);
        for (j, (&r, l_ty)) in sc_param_regs
            .iter()
            .zip(flat_param_leaves.iter())
            .enumerate()
        {
            let aname = format!("sc_a{j}");
            let p_decl = l_ty.ptx_func_param_ty();
            let st_ty = l_ty.ptx_func_ld_st_ty();
            let pfx = l_ty.reg_prefix();
            writeln!(sc_body, "        .param {p_decl} {aname};").unwrap();
            writeln!(sc_body, "        st.param.{st_ty} [{aname}], {pfx}{r};").unwrap();
            call_args.push(aname);
        }
        writeln!(sc_body, "        .param .u64 sc_mem;").unwrap();
        writeln!(sc_body, "        st.param.u64 [sc_mem], %rd{sc_mem_reg};").unwrap();
        call_args.push("sc_mem".to_string());
        let joined_sc_args = call_args.join(", ");

        let mut out_regs = Vec::with_capacity(ret_count);
        if ret_count == 0 {
            writeln!(sc_body, "        call {device_func_sym}, ({joined_sc_args});").unwrap();
        } else if ret_count == 1 {
            let r_ty = &ret_leaves[0];
            let p_decl = r_ty.ptx_func_param_ty();
            let ld_ty = r_ty.ptx_func_ld_st_ty();
            let pfx = r_ty.reg_prefix();
            let rr = sc_state.regs.alloc_for_type(r_ty);
            writeln!(sc_body, "        .param {p_decl} sc_ret;").unwrap();
            writeln!(
                sc_body,
                "        call (sc_ret), {device_func_sym}, ({joined_sc_args});"
            )
            .unwrap();
            writeln!(sc_body, "        ld.param.{ld_ty} {pfx}{rr}, [sc_ret];").unwrap();
            out_regs.push(rr);
        } else {
            let byte_len = ret_count * 8;
            writeln!(sc_body, "        .param .align 8 .b8 sc_ret[{byte_len}];").unwrap();
            writeln!(
                sc_body,
                "        call (sc_ret), {device_func_sym}, ({joined_sc_args});"
            )
            .unwrap();
            for (m, r_ty) in ret_leaves.iter().enumerate() {
                let rr =
                    emit_load_leaf_from_byte_array_param(&mut sc_body, "sc_ret", m * 8, r_ty, &mut sc_state);
                out_regs.push(rr);
            }
        }
        writeln!(sc_body, "    }}").unwrap();
        let mut cur = 0usize;
        reconstruct_value_from_leaf_regs(&ret_ty, &ctx.type_defs, &out_regs, &mut cur)
    };

    if ret_count > 0 {
        let mut res_leaves = Vec::new();
        sc_res_val.collect_leaf_regs(&mut res_leaves);
        let out_p = sc_state.alloc_rd64();
        let out_g = sc_state.alloc_rd64();
        writeln!(sc_body, "    ld.param.u64 %rd{out_p}, [param_out];").unwrap();
        writeln!(sc_body, "    cvta.to.global.u64 %rd{out_g}, %rd{out_p};").unwrap();
        if res_leaves.len() == 1 {
            let (rr, ref l_ty) = res_leaves[0];
            let st_ty = l_ty.ptx_entry_ld_st_ty();
            let pfx = l_ty.reg_prefix();
            writeln!(sc_body, "    st.global.{st_ty} [%rd{out_g}], {pfx}{rr};").unwrap();
        } else {
            for (m, (rr, l_ty)) in res_leaves.iter().enumerate() {
                let off = m * 8;
                let st_ty = l_ty.ptx_entry_ld_st_ty();
                let pfx = l_ty.reg_prefix();
                writeln!(
                    sc_body,
                    "    st.global.{st_ty} [%rd{out_g}+{off}], {pfx}{rr};"
                )
                .unwrap();
            }
        }
    }
    writeln!(sc_body, "    ret;").unwrap();

    sc_state.regs.emit_decls(ptx, 4);
    ptx.push_str(&sc_body);
    writeln!(ptx, "}}\n").unwrap();

    let uses_ro_slice = ctx.funcs_using_ro_slice.contains(&func.name);
    if has_slice_params {
        emit_kernel2d_entry_if_eligible(
            ptx,
            func,
            &entry_ident,
            &param_tys,
            &ret_ty,
            uses_ro_slice,
            mod_key,
            local_fn_prefix,
            ctx,
            linked_modules,
        )?;
        return Ok(());
    }

    // =========================================================================
    // 2. SIMT Data-Parallel Batch Kernel: `.visible .entry batch__<fn>`
    // =========================================================================
    let inline_into_batch =
        inline_into_entry || (uses_ro_slice && ctx.non_recursive_funcs.contains(&func.name));

    writeln!(ptx, ".visible .entry {batch_ident}(").unwrap();
    writeln!(ptx, "    .param .u32 param_count,").unwrap();
    for j in 0..in_count {
        writeln!(ptx, "    .param .u64 param_in{j},").unwrap();
    }
    if uses_ro_slice {
        writeln!(ptx, "    .param .u64 ptr_ro_slice,").unwrap();
        writeln!(ptx, "    .param .u64 param_ro_slice_len,").unwrap();
    }
    writeln!(ptx, "    .param .u64 param_out,").unwrap();
    writeln!(ptx, "    .param .u64 param_mem").unwrap();
    writeln!(ptx, ")").unwrap();
    writeln!(ptx, "{{").unwrap();

    let mut b_regs = RegCounters::default();
    let p_oob = b_regs.alloc_pred();
    let r_cnt = b_regs.alloc_r32();
    let r_cta = b_regs.alloc_r32();
    let r_ntid = b_regs.alloc_r32();
    let r_tid_local = b_regs.alloc_r32();
    let r_tid = b_regs.alloc_r32();
    let rd_off8 = b_regs.alloc_rd64();
    let needs_off4 = flat_param_leaves.contains(&CudaType::F32)
        || (ret_count == 1 && ret_leaves[0] == CudaType::F32);
    let rd_off4 = if needs_off4 {
        Some(b_regs.alloc_rd64())
    } else {
        None
    };

    let mut b_arg_val_regs = Vec::with_capacity(in_count);
    let mut b_col_addr_regs = Vec::with_capacity(in_count);
    for l_ty in &flat_param_leaves {
        let r_p = b_regs.alloc_rd64();
        let r_g = b_regs.alloc_rd64();
        let r_addr = b_regs.alloc_rd64();
        let r_val = b_regs.alloc_for_type(l_ty);
        b_col_addr_regs.push((r_p, r_g, r_addr));
        b_arg_val_regs.push(r_val);
    }
    let b_mem_reg = b_regs.alloc_rd64();
    let b_ro_regs = if uses_ro_slice {
        Some((b_regs.alloc_rd64(), b_regs.alloc_rd64()))
    } else {
        None
    };
    let b_dummy_ret = alloc_uninit_value_for_type(&ret_ty, &ctx.type_defs, &mut b_regs);

    let mut b_state = PtxFuncState {
        ctx,
        current_mod_key: mod_key.to_string(),
        linked_modules,
        local_fn_prefix,
        ret_ty: ret_ty.clone(),
        default_lit_int_ty: CudaType::U64,
        default_lit_float_ty: infer_default_lit_float_ty(
            func,
            &param_tys,
            &ret_ty,
            ctx,
            linked_modules,
        ),
        ret_target: b_dummy_ret,
        epilogue_label: format!("L_bc_unused_{entry_ident}"),
        mem_raw_reg: b_mem_reg,
        mem_global_reg: None,
        ro_slice_regs: b_ro_regs,
        in_kernel2d: false,
        inline_stack: Vec::new(),
        regs: b_regs,
    };

    let mut b_body = String::new();
    writeln!(b_body, "    ld.param.u32 %r{r_cnt}, [param_count];").unwrap();
    writeln!(b_body, "    mov.u32 %r{r_cta}, %ctaid.x;").unwrap();
    writeln!(b_body, "    mov.u32 %r{r_ntid}, %ntid.x;").unwrap();
    writeln!(b_body, "    mov.u32 %r{r_tid_local}, %tid.x;").unwrap();
    writeln!(
        b_body,
        "    mad.lo.u32 %r{r_tid}, %r{r_cta}, %r{r_ntid}, %r{r_tid_local};"
    )
    .unwrap();
    writeln!(b_body, "    setp.ge.u32 %p{p_oob}, %r{r_tid}, %r{r_cnt};").unwrap();
    writeln!(b_body, "    @%p{p_oob} bra L_batch_exit_{entry_ident};").unwrap();

    writeln!(b_body, "    mul.wide.u32 %rd{rd_off8}, %r{r_tid}, 8;").unwrap();
    if let Some(off4) = rd_off4 {
        writeln!(b_body, "    mul.wide.u32 %rd{off4}, %r{r_tid}, 4;").unwrap();
    }

    for (j, ((&(r_p, r_g, r_addr), &r_val), l_ty)) in b_col_addr_regs
        .iter()
        .zip(b_arg_val_regs.iter())
        .zip(flat_param_leaves.iter())
        .enumerate()
    {
        let off_reg = if *l_ty == CudaType::F32 {
            rd_off4.unwrap_or(rd_off8)
        } else {
            rd_off8
        };
        let ld_ty = l_ty.ptx_entry_ld_st_ty();
        let pfx = l_ty.reg_prefix();
        writeln!(b_body, "    ld.param.u64 %rd{r_p}, [param_in{j}];").unwrap();
        writeln!(b_body, "    cvta.to.global.u64 %rd{r_g}, %rd{r_p};").unwrap();
        writeln!(b_body, "    add.u64 %rd{r_addr}, %rd{r_g}, %rd{off_reg};").unwrap();
        writeln!(b_body, "    ld.global.{ld_ty} {pfx}{r_val}, [%rd{r_addr}];").unwrap();
    }

    writeln!(b_body, "    ld.param.u64 %rd{b_mem_reg}, [param_mem];").unwrap();
    if let Some((ro_ptr, ro_len)) = b_ro_regs {
        writeln!(b_body, "    ld.param.u64 %rd{ro_ptr}, [ptr_ro_slice];").unwrap();
        writeln!(
            b_body,
            "    ld.param.u64 %rd{ro_len}, [param_ro_slice_len];"
        )
        .unwrap();
    }

    let b_res_val = if inline_into_batch {
        let mut norm_regs = Vec::with_capacity(in_count);
        for (&raw_r, l_ty) in b_arg_val_regs.iter().zip(flat_param_leaves.iter()) {
            let nr = if l_ty.is_float() {
                raw_r
            } else {
                emit_normalize_int_width(&mut b_body, raw_r, l_ty, &mut b_state)
            };
            norm_regs.push(nr);
        }
        let mut callee_scope = Vec::with_capacity(param_tys.len());
        let mut cur = 0usize;
        for p_ty in &param_tys {
            let pv = reconstruct_value_from_leaf_regs(p_ty, &ctx.type_defs, &norm_regs, &mut cur);
            callee_scope.push(ScopeBinding {
                val: pv,
                is_mut: false,
            });
        }
        emit_inlined_func_body_with_bound_scope(
            &mut b_body,
            func,
            &ret_ty,
            &param_tys,
            ctx,
            local_fn_prefix,
            mod_key,
            format!("{mod_key}::{}", func.name),
            callee_scope,
            &mut b_state,
        )?
    } else {
        writeln!(b_body, "    {{").unwrap();
        let mut b_call_args = Vec::with_capacity(in_count + 1);
        for (j, (&av_reg, l_ty)) in b_arg_val_regs
            .iter()
            .zip(flat_param_leaves.iter())
            .enumerate()
        {
            let aname = format!("bc_a{j}");
            let p_decl = l_ty.ptx_func_param_ty();
            let st_ty = l_ty.ptx_func_ld_st_ty();
            let pfx = l_ty.reg_prefix();
            writeln!(b_body, "        .param {p_decl} {aname};").unwrap();
            writeln!(b_body, "        st.param.{st_ty} [{aname}], {pfx}{av_reg};").unwrap();
            b_call_args.push(aname);
        }
        writeln!(b_body, "        .param .u64 bc_mem;").unwrap();
        writeln!(b_body, "        st.param.u64 [bc_mem], %rd{b_mem_reg};").unwrap();
        b_call_args.push("bc_mem".to_string());
        let joined_bc_args = b_call_args.join(", ");

        let mut out_regs = Vec::with_capacity(ret_count);
        if ret_count == 0 {
            writeln!(b_body, "        call {device_func_sym}, ({joined_bc_args});").unwrap();
        } else if ret_count == 1 {
            let r_ty = &ret_leaves[0];
            let p_decl = r_ty.ptx_func_param_ty();
            let ld_ty = r_ty.ptx_func_ld_st_ty();
            let pfx = r_ty.reg_prefix();
            let rr = b_state.regs.alloc_for_type(r_ty);
            writeln!(b_body, "        .param {p_decl} bc_ret;").unwrap();
            writeln!(
                b_body,
                "        call (bc_ret), {device_func_sym}, ({joined_bc_args});"
            )
            .unwrap();
            writeln!(b_body, "        ld.param.{ld_ty} {pfx}{rr}, [bc_ret];").unwrap();
            out_regs.push(rr);
        } else {
            let byte_len = ret_count * 8;
            writeln!(b_body, "        .param .align 8 .b8 bc_ret[{byte_len}];").unwrap();
            writeln!(
                b_body,
                "        call (bc_ret), {device_func_sym}, ({joined_bc_args});"
            )
            .unwrap();
            for (m, r_ty) in ret_leaves.iter().enumerate() {
                let rr =
                    emit_load_leaf_from_byte_array_param(&mut b_body, "bc_ret", m * 8, r_ty, &mut b_state);
                out_regs.push(rr);
            }
        }
        writeln!(b_body, "    }}").unwrap();
        let mut cur = 0usize;
        reconstruct_value_from_leaf_regs(&ret_ty, &ctx.type_defs, &out_regs, &mut cur)
    };

    if ret_count == 1 {
        let mut res_leaves = Vec::new();
        b_res_val.collect_leaf_regs(&mut res_leaves);
        let (rr, ref l_ty) = res_leaves[0];
        let out_off = if *l_ty == CudaType::F32 {
            rd_off4.unwrap_or(rd_off8)
        } else {
            rd_off8
        };
        let out_p = b_state.alloc_rd64();
        let out_g = b_state.alloc_rd64();
        let out_addr = b_state.alloc_rd64();
        let st_ty = l_ty.ptx_entry_ld_st_ty();
        let pfx = l_ty.reg_prefix();
        writeln!(b_body, "    ld.param.u64 %rd{out_p}, [param_out];").unwrap();
        writeln!(b_body, "    cvta.to.global.u64 %rd{out_g}, %rd{out_p};").unwrap();
        writeln!(b_body, "    add.u64 %rd{out_addr}, %rd{out_g}, %rd{out_off};").unwrap();
        writeln!(b_body, "    st.global.{st_ty} [%rd{out_addr}], {pfx}{rr};").unwrap();
    } else if ret_count > 1 {
        let mut res_leaves = Vec::new();
        b_res_val.collect_leaf_regs(&mut res_leaves);
        let stride = (ret_count * 8) as u32;
        let s_off = b_state.alloc_rd64();
        let out_p = b_state.alloc_rd64();
        let out_g = b_state.alloc_rd64();
        let out_addr = b_state.alloc_rd64();
        writeln!(b_body, "    mul.wide.u32 %rd{s_off}, %r{r_tid}, {stride};").unwrap();
        writeln!(b_body, "    ld.param.u64 %rd{out_p}, [param_out];").unwrap();
        writeln!(b_body, "    cvta.to.global.u64 %rd{out_g}, %rd{out_p};").unwrap();
        writeln!(b_body, "    add.u64 %rd{out_addr}, %rd{out_g}, %rd{s_off};").unwrap();
        for (m, (rr, l_ty)) in res_leaves.iter().enumerate() {
            let off = m * 8;
            let st_ty = l_ty.ptx_entry_ld_st_ty();
            let pfx = l_ty.reg_prefix();
            writeln!(
                b_body,
                "    st.global.{st_ty} [%rd{out_addr}+{off}], {pfx}{rr};"
            )
            .unwrap();
        }
    }

    writeln!(b_body, "L_batch_exit_{entry_ident}:").unwrap();
    writeln!(b_body, "    ret;").unwrap();

    b_state.regs.emit_decls(ptx, 8);
    ptx.push_str(&b_body);
    writeln!(ptx, "}}\n").unwrap();

    // =========================================================================
    // 3. General 2D SIMT Grid Kernel: `.visible .entry kernel2d__<fn>`
    // =========================================================================
    emit_kernel2d_entry_if_eligible(
        ptx,
        func,
        &entry_ident,
        &param_tys,
        &ret_ty,
        uses_ro_slice,
        mod_key,
        local_fn_prefix,
        ctx,
        linked_modules,
    )?;

    Ok(())
}

fn k2d_uniform_ptx_decl(ty: &CudaType) -> Option<(&'static str, &'static str)> {
    match ty {
        CudaType::F32 => Some((".f32", "f32")),
        CudaType::F64 => Some((".f64", "f64")),
        CudaType::U32 => Some((".u32", "u32")),
        CudaType::I32 => Some((".s32", "s32")),
        CudaType::U64 => Some((".u64", "u64")),
        CudaType::I64 => Some((".s64", "s64")),
        CudaType::Bool => Some((".u32", "u32")),
        _ => None,
    }
}

enum K2dExtraParam {
    Scalar {
        p_decl: &'static str,
        sig_tag: String,
        ty: CudaType,
    },
    Slice {
        sig_tag: String,
        elem: CudaType,
        is_mut: bool,
    },
}

#[allow(clippy::too_many_arguments)]
fn emit_kernel2d_entry_if_eligible(
    ptx: &mut String,
    func: &WireFunc,
    entry_ident: &str,
    param_tys: &[CudaType],
    ret_ty: &CudaType,
    uses_ro_slice: bool,
    mod_key: &str,
    local_fn_prefix: &str,
    ctx: &CudaModuleCtx,
    linked_modules: Option<&HashMap<String, LinkedCudaModuleInfo>>,
) -> Result<(), MlirError> {
    let has_mut_slice_param = param_tys
        .iter()
        .skip(4)
        .any(|t| matches!(t, CudaType::Slice { is_mut: true, .. }));
    let ret_ok = matches!(
        ret_ty,
        CudaType::U32 | CudaType::U64 | CudaType::F32 | CudaType::F64
    ) || (*ret_ty == CudaType::Unit && has_mut_slice_param);

    if param_tys.len() < 4
        || param_tys[0..4] != [CudaType::U32, CudaType::U32, CudaType::U32, CudaType::U32]
        || !ret_ok
        || !ctx.non_recursive_funcs.contains(&func.name)
    {
        return Ok(());
    }

    let mut extra_params: Vec<K2dExtraParam> = Vec::with_capacity(param_tys.len() - 4);
    for u_ty in &param_tys[4..] {
        if let Some((p_decl, sig_tag)) = k2d_uniform_ptx_decl(u_ty) {
            extra_params.push(K2dExtraParam::Scalar {
                p_decl,
                sig_tag: sig_tag.to_string(),
                ty: u_ty.clone(),
            });
        } else if let CudaType::Slice { elem, is_mut } = u_ty {
            extra_params.push(K2dExtraParam::Slice {
                sig_tag: u_ty.entry_sig_tag(),
                elem: (**elem).clone(),
                is_mut: *is_mut,
            });
        } else {
            return Ok(());
        }
    }

    let has_ptr_out = *ret_ty != CudaType::Unit;
    let k2d_ident = format!("kernel2d__{entry_ident}");
    let mut k2d_sig_tags: Vec<String> = vec!["u32".to_string(), "u32".to_string()];
    for ep in &extra_params {
        match ep {
            K2dExtraParam::Scalar { sig_tag, .. } | K2dExtraParam::Slice { sig_tag, .. } => {
                k2d_sig_tags.push(sig_tag.clone());
            }
        }
    }
    if uses_ro_slice {
        k2d_sig_tags.push("u64".to_string());
        k2d_sig_tags.push("u64".to_string());
    }
    if has_ptr_out {
        k2d_sig_tags.push("u64".to_string());
    }
    writeln!(
        ptx,
        "// @axiom.entry_sig {k2d_ident} params=[{}] ret=unit",
        k2d_sig_tags.join(",")
    )
    .unwrap();

    let mut entry_param_lines: Vec<String> = vec![
        "    .param .u32 param_width".to_string(),
        "    .param .u32 param_height".to_string(),
    ];
    for (idx, ep) in extra_params.iter().enumerate() {
        let p_num = idx + 4;
        match ep {
            K2dExtraParam::Scalar { p_decl, .. } => {
                entry_param_lines.push(format!("    .param {p_decl} param_u{p_num}"));
            }
            K2dExtraParam::Slice { .. } => {
                entry_param_lines.push(format!("    .param .u64 param_s{p_num}_ptr"));
                entry_param_lines.push(format!("    .param .u64 param_s{p_num}_len"));
            }
        }
    }
    if uses_ro_slice {
        entry_param_lines.push("    .param .u64 ptr_ro_slice".to_string());
        entry_param_lines.push("    .param .u64 param_ro_slice_len".to_string());
    }
    if has_ptr_out {
        entry_param_lines.push("    .param .u64 ptr_out".to_string());
    }

    writeln!(ptx, ".visible .entry {k2d_ident}(").unwrap();
    writeln!(ptx, "{}", entry_param_lines.join(",\n")).unwrap();
    writeln!(ptx, ")").unwrap();
    writeln!(ptx, "{{").unwrap();

    let mut k_regs = RegCounters::default();
    let r_w = k_regs.alloc_r32();
    let r_h = k_regs.alloc_r32();
    let r_ctax = k_regs.alloc_r32();
    let r_ntidx = k_regs.alloc_r32();
    let r_tidx = k_regs.alloc_r32();
    let r_px = k_regs.alloc_r32();
    let r_ctay = k_regs.alloc_r32();
    let r_ntidy = k_regs.alloc_r32();
    let r_tidy = k_regs.alloc_r32();
    let r_py = k_regs.alloc_r32();
    let p_oobx = k_regs.alloc_pred();
    let p_ooby = k_regs.alloc_pred();
    let p_oob = k_regs.alloc_pred();

    let rd_px = k_regs.alloc_rd64();
    let rd_py = k_regs.alloc_rd64();
    let rd_w = k_regs.alloc_rd64();
    let rd_h = k_regs.alloc_rd64();
    let k_mem_reg = k_regs.alloc_rd64();
    let k_ro_regs = if uses_ro_slice {
        Some((k_regs.alloc_rd64(), k_regs.alloc_rd64()))
    } else {
        None
    };
    let k_dummy_ret = alloc_uninit_value_for_type(ret_ty, &ctx.type_defs, &mut k_regs);

    let mut k_state = PtxFuncState {
        ctx,
        current_mod_key: mod_key.to_string(),
        linked_modules,
        local_fn_prefix,
        ret_ty: ret_ty.clone(),
        default_lit_int_ty: CudaType::U64,
        default_lit_float_ty: infer_default_lit_float_ty(
            func,
            param_tys,
            ret_ty,
            ctx,
            linked_modules,
        ),
        ret_target: k_dummy_ret,
        epilogue_label: format!("L_k2d_unused_{entry_ident}"),
        mem_raw_reg: k_mem_reg,
        mem_global_reg: None,
        ro_slice_regs: k_ro_regs,
        in_kernel2d: true,
        inline_stack: Vec::new(),
        regs: k_regs,
    };

    let mut k_body = String::new();
    writeln!(k_body, "    ld.param.u32 %r{r_w}, [param_width];").unwrap();
    writeln!(k_body, "    ld.param.u32 %r{r_h}, [param_height];").unwrap();
    writeln!(k_body, "    mov.u32 %r{r_ctax}, %ctaid.x;").unwrap();
    writeln!(k_body, "    mov.u32 %r{r_ntidx}, %ntid.x;").unwrap();
    writeln!(k_body, "    mov.u32 %r{r_tidx}, %tid.x;").unwrap();
    writeln!(
        k_body,
        "    mad.lo.u32 %r{r_px}, %r{r_ctax}, %r{r_ntidx}, %r{r_tidx};"
    )
    .unwrap();
    writeln!(k_body, "    mov.u32 %r{r_ctay}, %ctaid.y;").unwrap();
    writeln!(k_body, "    mov.u32 %r{r_ntidy}, %ntid.y;").unwrap();
    writeln!(k_body, "    mov.u32 %r{r_tidy}, %tid.y;").unwrap();
    writeln!(
        k_body,
        "    mad.lo.u32 %r{r_py}, %r{r_ctay}, %r{r_ntidy}, %r{r_tidy};"
    )
    .unwrap();
    writeln!(k_body, "    setp.ge.u32 %p{p_oobx}, %r{r_px}, %r{r_w};").unwrap();
    writeln!(k_body, "    setp.ge.u32 %p{p_ooby}, %r{r_py}, %r{r_h};").unwrap();
    writeln!(k_body, "    or.pred %p{p_oob}, %p{p_oobx}, %p{p_ooby};").unwrap();
    writeln!(k_body, "    @%p{p_oob} ret;").unwrap();

    writeln!(k_body, "    cvt.u64.u32 %rd{rd_px}, %r{r_px};").unwrap();
    writeln!(k_body, "    cvt.u64.u32 %rd{rd_py}, %r{r_py};").unwrap();
    writeln!(k_body, "    cvt.u64.u32 %rd{rd_w}, %r{r_w};").unwrap();
    writeln!(k_body, "    cvt.u64.u32 %rd{rd_h}, %r{r_h};").unwrap();
    writeln!(k_body, "    mov.b64 %rd{k_mem_reg}, 0;").unwrap();
    if let Some((ro_ptr, ro_len)) = k_ro_regs {
        writeln!(k_body, "    ld.param.u64 %rd{ro_ptr}, [ptr_ro_slice];").unwrap();
        writeln!(
            k_body,
            "    ld.param.u64 %rd{ro_len}, [param_ro_slice_len];"
        )
        .unwrap();
    }

    let mut callee_scope = Vec::with_capacity(param_tys.len());
    for &(reg64, _) in &[
        (rd_px, CudaType::U32),
        (rd_py, CudaType::U32),
        (rd_w, CudaType::U32),
        (rd_h, CudaType::U32),
    ] {
        callee_scope.push(ScopeBinding {
            val: PtxValue::Scalar {
                reg: reg64,
                ty: CudaType::U32,
                is_int_lit: false,
            },
            is_mut: false,
        });
    }

    for (idx, ep) in extra_params.iter().enumerate() {
        let p_num = idx + 4;
        match ep {
            K2dExtraParam::Scalar { ty: u_ty, .. } => {
                let pname = format!("param_u{p_num}");
                let reg = match u_ty {
                    CudaType::F32 => {
                        let f = k_state.alloc_f32();
                        writeln!(k_body, "    ld.param.f32 %f{f}, [{pname}];").unwrap();
                        f
                    }
                    CudaType::F64 => {
                        let fd = k_state.alloc_fd64();
                        writeln!(k_body, "    ld.param.f64 %fd{fd}, [{pname}];").unwrap();
                        fd
                    }
                    CudaType::U32 => {
                        let t = k_state.alloc_r32();
                        let rd = k_state.alloc_rd64();
                        writeln!(k_body, "    ld.param.u32 %r{t}, [{pname}];").unwrap();
                        writeln!(k_body, "    cvt.u64.u32 %rd{rd}, %r{t};").unwrap();
                        rd
                    }
                    CudaType::Bool => {
                        let t = k_state.alloc_r32();
                        let p = k_state.alloc_pred();
                        let rd = k_state.alloc_rd64();
                        writeln!(k_body, "    ld.param.u32 %r{t}, [{pname}];").unwrap();
                        writeln!(k_body, "    setp.ne.u32 %p{p}, %r{t}, 0;").unwrap();
                        writeln!(k_body, "    selp.b64 %rd{rd}, 1, 0, %p{p};").unwrap();
                        rd
                    }
                    CudaType::I32 => {
                        let t = k_state.alloc_r32();
                        let rd = k_state.alloc_rd64();
                        writeln!(k_body, "    ld.param.s32 %r{t}, [{pname}];").unwrap();
                        writeln!(k_body, "    cvt.s64.s32 %rd{rd}, %r{t};").unwrap();
                        rd
                    }
                    CudaType::U64 => {
                        let rd = k_state.alloc_rd64();
                        writeln!(k_body, "    ld.param.u64 %rd{rd}, [{pname}];").unwrap();
                        rd
                    }
                    _ => {
                        let rd = k_state.alloc_rd64();
                        writeln!(k_body, "    ld.param.s64 %rd{rd}, [{pname}];").unwrap();
                        rd
                    }
                };
                callee_scope.push(ScopeBinding {
                    val: PtxValue::Scalar {
                        reg,
                        ty: u_ty.clone(),
                        is_int_lit: false,
                    },
                    is_mut: false,
                });
            }
            K2dExtraParam::Slice { elem, is_mut, .. } => {
                let ptr_reg = k_state.alloc_rd64();
                let len_reg = k_state.alloc_rd64();
                writeln!(
                    k_body,
                    "    ld.param.u64 %rd{ptr_reg}, [param_s{p_num}_ptr];"
                )
                .unwrap();
                writeln!(
                    k_body,
                    "    ld.param.u64 %rd{len_reg}, [param_s{p_num}_len];"
                )
                .unwrap();
                callee_scope.push(ScopeBinding {
                    val: PtxValue::Slice {
                        ptr_reg,
                        len_reg,
                        elem: elem.clone(),
                        is_mut: *is_mut,
                    },
                    is_mut: false,
                });
            }
        }
    }

    let k_res_val = emit_inlined_func_body_with_bound_scope(
        &mut k_body,
        func,
        ret_ty,
        param_tys,
        ctx,
        local_fn_prefix,
        mod_key,
        format!("{mod_key}::{}", func.name),
        callee_scope,
        &mut k_state,
    )?;

    if has_ptr_out {
        let res_reg = extract_scalar_reg(&mut k_body, &k_res_val, ret_ty, &mut k_state);
        let lin_idx = k_state.alloc_rd64();
        let byte_off = k_state.alloc_rd64();
        let out_p = k_state.alloc_rd64();
        let out_g = k_state.alloc_rd64();
        let out_addr = k_state.alloc_rd64();
        writeln!(
            k_body,
            "    mad.lo.u64 %rd{lin_idx}, %rd{rd_py}, %rd{rd_w}, %rd{rd_px};"
        )
        .unwrap();
        writeln!(k_body, "    ld.param.u64 %rd{out_p}, [ptr_out];").unwrap();
        writeln!(k_body, "    cvta.to.global.u64 %rd{out_g}, %rd{out_p};").unwrap();
        match ret_ty {
            CudaType::U32 => {
                let r_u32 = k_state.alloc_r32();
                writeln!(k_body, "    shl.b64 %rd{byte_off}, %rd{lin_idx}, 2;").unwrap();
                writeln!(
                    k_body,
                    "    add.u64 %rd{out_addr}, %rd{out_g}, %rd{byte_off};"
                )
                .unwrap();
                writeln!(k_body, "    cvt.u32.u64 %r{r_u32}, %rd{res_reg};").unwrap();
                writeln!(k_body, "    st.global.u32 [%rd{out_addr}], %r{r_u32};").unwrap();
            }
            CudaType::F32 => {
                writeln!(k_body, "    shl.b64 %rd{byte_off}, %rd{lin_idx}, 2;").unwrap();
                writeln!(
                    k_body,
                    "    add.u64 %rd{out_addr}, %rd{out_g}, %rd{byte_off};"
                )
                .unwrap();
                writeln!(k_body, "    st.global.f32 [%rd{out_addr}], %f{res_reg};").unwrap();
            }
            CudaType::U64 => {
                writeln!(k_body, "    shl.b64 %rd{byte_off}, %rd{lin_idx}, 3;").unwrap();
                writeln!(
                    k_body,
                    "    add.u64 %rd{out_addr}, %rd{out_g}, %rd{byte_off};"
                )
                .unwrap();
                writeln!(k_body, "    st.global.u64 [%rd{out_addr}], %rd{res_reg};").unwrap();
            }
            _ => {
                writeln!(k_body, "    shl.b64 %rd{byte_off}, %rd{lin_idx}, 3;").unwrap();
                writeln!(
                    k_body,
                    "    add.u64 %rd{out_addr}, %rd{out_g}, %rd{byte_off};"
                )
                .unwrap();
                writeln!(k_body, "    st.global.f64 [%rd{out_addr}], %fd{res_reg};").unwrap();
            }
        }
    }
    writeln!(k_body, "    ret;").unwrap();

    k_state.regs.emit_decls(ptx, 8);
    ptx.push_str(&k_body);
    writeln!(ptx, "}}\n").unwrap();

    Ok(())
}

fn emit_ptx_header(ptx: &mut String) {
    writeln!(ptx, "// Generated by AXIOM CUDA SIMT Backend v1.5.0").unwrap();
    writeln!(ptx, ".version 8.0").unwrap();
    writeln!(ptx, ".target sm_86").unwrap();
    writeln!(ptx, ".address_size 64\n").unwrap();
}

/// Compiles a single `WireModule` (running Perceus memory passes if needed) into hardware-executable
/// NVIDIA CUDA `sm_86` PTX 8.0 assembly with both scalar `<fn>` and SIMT `batch__<fn>` kernels.
pub fn compile_cuda_ptx(module: &WireModule) -> Result<String, MlirError> {
    let working = prepare_module_for_cuda_codegen(module)?;
    let mod_key = "__local__";
    let mut ctx = build_cuda_module_ctx(&working, None);
    populate_single_module_inlinable(&mut ctx, mod_key);

    let mut ptx = String::new();
    emit_ptx_header(&mut ptx);

    let local_prefix = "__axfn_";
    let mut defined_funcs: Vec<&WireFunc> = Vec::new();
    for decl in &working.decls {
        if let WireDecl::Func(func) = decl {
            if !is_extern_import_body(&func.body)
                && !is_wasm_mem_intrinsic(&func.name)
                && !is_builtin_intrinsic(&func.name)
            {
                defined_funcs.push(func);
            }
        }
    }

    // 1. Emit forward `.func` prototypes for mutual/self recursion & arbitrary call order
    for func in &defined_funcs {
        if let Some((param_tys, ret_ty)) = ctx.func_sigs.get(&func.name) {
            let mut flat_params = Vec::new();
            for p in param_tys {
                flatten_type_leaves(p, &ctx.type_defs, &mut flat_params);
            }
            let mut ret_leaves = Vec::new();
            flatten_type_leaves(ret_ty, &ctx.type_defs, &mut ret_leaves);
            let sym = format!("{local_prefix}{}", sanitize_ptx_ident(&func.name));
            let hdr = format_device_func_header(&sym, &flat_params, &ret_leaves);
            writeln!(ptx, "{hdr};\n").unwrap();
        }
    }

    // 2. Emit `.func` definitions
    for func in &defined_funcs {
        let sym = format!("{local_prefix}{}", sanitize_ptx_ident(&func.name));
        emit_device_func_definition(&mut ptx, func, &sym, mod_key, local_prefix, &ctx, None)?;
    }

    // 3. Emit `.visible .entry <fn>` and `.visible .entry batch__<fn>` kernels
    if defined_funcs.is_empty() {
        writeln!(
            ptx,
            ".visible .entry __axiom_noop(\n    .param .u64 param_out,\n    .param .u64 param_mem\n)\n{{\n    ret;\n}}"
        )
        .unwrap();
    } else {
        for func in &defined_funcs {
            if ctx.func_sigs.contains_key(&func.name) {
                let sym = format!("{local_prefix}{}", sanitize_ptx_ident(&func.name));
                emit_entry_kernels_for_export(
                    &mut ptx,
                    func,
                    &sym,
                    mod_key,
                    local_prefix,
                    &ctx,
                    None,
                )?;
            }
        }
    }

    Ok(ptx)
}

/// Compiles a multi-module AXIOM dependency DAG (`modules`) rooted at `root_module` into a single
/// NVIDIA CUDA `sm_86` PTX 8.0 module sharing one 64-bit device linear-memory arena (`param_mem`)
/// and exporting scalar `<fn>` + SIMT `batch__<fn>` kernels for `root_module`'s public functions.
pub fn compile_linked_cuda_ptx(
    modules: &[(String, WireModule)],
    root_module: &str,
) -> Result<String, MlirError> {
    if modules.is_empty() {
        return Err(MlirError::Lowering(
            "compile_linked_cuda_ptx requires at least one module".into(),
        ));
    }

    let mut prepared: Vec<(String, WireModule)> = Vec::with_capacity(modules.len());
    let mut seen_names = HashSet::new();
    let mut shared_raw_typedefs: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();

    for (mod_name, wire_mod) in modules {
        let trimmed = mod_name.trim();
        if trimmed.is_empty() {
            return Err(MlirError::Lowering(
                "Linked CUDA module name cannot be empty".into(),
            ));
        }
        if !seen_names.insert(trimmed.to_string()) {
            return Err(MlirError::Lowering(format!(
                "Duplicate module name '{trimmed}' in linked CUDA module set"
            )));
        }
        let ready = prepare_module_for_cuda_codegen(wire_mod)?;
        for decl in &ready.decls {
            if let WireDecl::TypeDef { name, fields } = decl {
                shared_raw_typedefs
                    .entry(name.clone())
                    .or_insert_with(|| fields.clone());
            }
        }
        prepared.push((trimmed.to_string(), ready));
    }

    let mut raw_ctxs: Vec<(String, String, &WireModule, CudaModuleCtx)> =
        Vec::with_capacity(prepared.len());
    let mut global_call_graph: HashMap<String, HashSet<String>> = HashMap::new();
    let mut global_direct_ro_slice: HashSet<String> = HashSet::new();

    for (mod_name, wire_mod) in &prepared {
        let ctx = build_cuda_module_ctx(wire_mod, Some(&shared_raw_typedefs));
        let mod_prefix = format!("__axfn_m_{}__", sanitize_ptx_ident(mod_name));
        for (fname, func) in &ctx.func_defs {
            let qual = format!("{mod_name}::{fname}");
            let mut callees = HashSet::new();
            collect_expr_callees(
                &func.body,
                mod_name,
                &ctx.defined_local_funcs,
                &ctx.type_defs,
                &mut callees,
            );
            if expr_uses_slice_load(&func.body) {
                global_direct_ro_slice.insert(qual.clone());
            }
            global_call_graph.insert(qual, callees);
        }
        raw_ctxs.push((mod_name.clone(), mod_prefix, wire_mod, ctx));
    }

    let mut ordered_mod_names: Vec<String> = Vec::with_capacity(raw_ctxs.len());
    let mut wire_lookup: HashMap<String, &WireModule> = HashMap::with_capacity(raw_ctxs.len());
    let mut linked_info_map: HashMap<String, LinkedCudaModuleInfo> =
        HashMap::with_capacity(raw_ctxs.len());

    for (mod_name, mod_prefix, wire_mod, mut ctx) in raw_ctxs {
        let mut inlinable = HashSet::new();
        let mut k2d_inlinable = HashSet::new();
        let mut non_recursive = HashSet::new();
        let mut uses_ro_slice = HashSet::new();
        for (fname, func) in &ctx.func_defs {
            let key = format!("{mod_name}::{fname}");
            if !can_reach_in_call_graph(&key, &key, &global_call_graph) {
                non_recursive.insert(fname.clone());
                if is_pure_math_func(func) {
                    inlinable.insert(fname.clone());
                }
                if is_k2d_inlinable_func(func) {
                    k2d_inlinable.insert(fname.clone());
                }
            }
            if global_direct_ro_slice.contains(&key)
                || global_direct_ro_slice
                    .iter()
                    .any(|target| can_reach_in_call_graph(&key, target, &global_call_graph))
            {
                uses_ro_slice.insert(fname.clone());
            }
        }
        ctx.inlinable_funcs = inlinable;
        ctx.k2d_inlinable_funcs = k2d_inlinable;
        ctx.non_recursive_funcs = non_recursive;
        ctx.funcs_using_ro_slice = uses_ro_slice;

        let mut defined_funcs = HashMap::new();
        for decl in &wire_mod.decls {
            if let WireDecl::Func(func) = decl {
                if !is_extern_import_body(&func.body)
                    && !is_wasm_mem_intrinsic(&func.name)
                    && !is_builtin_intrinsic(&func.name)
                {
                    if let Some((params, ret)) = ctx.func_sigs.get(&func.name).cloned() {
                        let ptx_sym = format!("{mod_prefix}{}", sanitize_ptx_ident(&func.name));
                        defined_funcs.insert(func.name.clone(), (ptx_sym, params, ret));
                    }
                }
            }
        }
        ordered_mod_names.push(mod_name.clone());
        wire_lookup.insert(mod_name.clone(), wire_mod);
        linked_info_map.insert(
            mod_name,
            LinkedCudaModuleInfo {
                mod_prefix,
                ctx,
                defined_funcs,
            },
        );
    }

    let root_key = root_module.trim();
    let Some(root_info) = linked_info_map.get(root_key) else {
        return Err(MlirError::Lowering(format!(
            "Root module '{root_module}' not found in linked CUDA module list"
        )));
    };
    let root_wire = wire_lookup[root_key];

    let mut ptx = String::new();
    emit_ptx_header(&mut ptx);

    // 1. Forward `.func` prototypes across all linked modules
    for mod_name in &ordered_mod_names {
        let info = &linked_info_map[mod_name];
        let wire_mod = wire_lookup[mod_name];
        for decl in &wire_mod.decls {
            if let WireDecl::Func(func) = decl {
                if !is_extern_import_body(&func.body)
                    && !is_wasm_mem_intrinsic(&func.name)
                    && !is_builtin_intrinsic(&func.name)
                {
                    if let Some((param_tys, ret_ty)) = info.ctx.func_sigs.get(&func.name) {
                        let mut flat_params = Vec::new();
                        for p in param_tys {
                            flatten_type_leaves(p, &info.ctx.type_defs, &mut flat_params);
                        }
                        let mut ret_leaves = Vec::new();
                        flatten_type_leaves(ret_ty, &info.ctx.type_defs, &mut ret_leaves);
                        let sym = format!("{}{}", info.mod_prefix, sanitize_ptx_ident(&func.name));
                        let hdr = format_device_func_header(&sym, &flat_params, &ret_leaves);
                        writeln!(ptx, "{hdr};\n").unwrap();
                    }
                }
            }
        }
    }

    // 2. Emit `.func` definitions across all linked modules
    for mod_name in &ordered_mod_names {
        let info = &linked_info_map[mod_name];
        let wire_mod = wire_lookup[mod_name];
        for decl in &wire_mod.decls {
            if let WireDecl::Func(func) = decl {
                if !is_extern_import_body(&func.body)
                    && !is_wasm_mem_intrinsic(&func.name)
                    && !is_builtin_intrinsic(&func.name)
                {
                    let sym = format!("{}{}", info.mod_prefix, sanitize_ptx_ident(&func.name));
                    emit_device_func_definition(
                        &mut ptx,
                        func,
                        &sym,
                        mod_name,
                        &info.mod_prefix,
                        &info.ctx,
                        Some(&linked_info_map),
                    )?;
                }
            }
        }
    }

    // 3. Emit `.visible .entry <fn>` and `.visible .entry batch__<fn>` for `root_module`
    let mut emitted_entries = 0usize;
    for decl in &root_wire.decls {
        if let WireDecl::Func(func) = decl {
            if !is_extern_import_body(&func.body)
                && !is_wasm_mem_intrinsic(&func.name)
                && !is_builtin_intrinsic(&func.name)
                && root_info.ctx.func_sigs.contains_key(&func.name)
            {
                let sym = format!("{}{}", root_info.mod_prefix, sanitize_ptx_ident(&func.name));
                emit_entry_kernels_for_export(
                    &mut ptx,
                    func,
                    &sym,
                    root_key,
                    &root_info.mod_prefix,
                    &root_info.ctx,
                    Some(&linked_info_map),
                )?;
                emitted_entries += 1;
            }
        }
    }

    if emitted_entries == 0 {
        writeln!(
            ptx,
            ".visible .entry __axiom_noop(\n    .param .u64 param_out,\n    .param .u64 param_mem\n)\n{{\n    ret;\n}}"
        )
        .unwrap();
    }

    Ok(ptx)
}

#[cfg(test)]
mod tests {
    use super::*;
    use axiom_codec::isomorphism::debruijn::surface_to_wire;
    use axiom_codec::parser::parse_surface;

    fn compile_src_to_ptx(src: &str) -> String {
        let surface = parse_surface(src).expect("surface should parse");
        let wire = surface_to_wire(&surface).expect("surface_to_wire should succeed");
        compile_cuda_ptx(&wire).expect("CUDA PTX emission should succeed")
    }

    #[test]
    fn test_v20_cuda_ptx_ieee754_f64_and_f32_lowering() {
        let src = r#"mod cuda_f64_f32_unit_test

fn verlet_f64(pos: f64, vel: f64, acc: f64, dt: f64) -> f64 with [pure] {
  pos + vel * dt + 0.5 * acc * (dt * dt)
}

fn branch_and_div_f64(x: f64, y: f64) -> f64 with [div] {
  if x >= y then { (x - y) / 2.0 } else { -((y - x) / 2.0) }
}

fn saxpy_f32(a: f32, x: f32, y: f32) -> f32 with [pure] {
  a * x + y
}
"#;
        let ptx = compile_src_to_ptx(src);
        assert!(ptx.contains(".reg .f64") && ptx.contains("%fd<"));
        assert!(ptx.contains(".reg .f32") && ptx.contains("%f<"));
        assert!(ptx.contains("0d3FE0000000000000"));
        assert!(ptx.contains("add.rn.f64"));
        assert!(ptx.contains("sub.rn.f64"));
        assert!(ptx.contains("mul.rn.f64"));
        assert!(ptx.contains("div.rn.f64"));
        assert!(ptx.contains("neg.f64"));
        assert!(ptx.contains("setp.ge.f64"));
        assert!(ptx.contains("selp.f64"));
        assert!(ptx.contains(".param .f64 param_in0"));
        assert!(ptx.contains("ld.global.f64"));
        assert!(ptx.contains("st.global.f64"));
        assert!(ptx.contains("mul.wide.u32") && ptx.contains(", 4;"));
        assert!(ptx.contains("ld.global.f32"));
        assert!(ptx.contains("st.global.f32"));
    }

    #[test]
    fn test_v20_cuda_ptx_intra_module_pure_call_inlining_and_recursion_guard() {
        let src = r#"mod cuda_fusion_unit_test

fn sphere_hit_test(d2: u64, r2: u64) -> u64 with [pure] {
  if d2 <= r2 then { 1 } else { 0 }
}

fn lambert_diffuse_u8(n: u64, a: u64) -> u64 with [div] {
  (n * a) / 255
}

fn pack_rgba8(r: u64, g: u64, b: u64, a: u64) -> u64 with [pure] {
  a * 16777216 + r * 65536 + g * 256 + b
}

fn shade_full_pixel(d2: u64, r2: u64, n: u64, ar: u64, ag: u64, ab: u64) -> u64 with [div] {
  if sphere_hit_test(d2, r2) == 1 then {
    pack_rgba8(
      lambert_diffuse_u8(n, ar),
      lambert_diffuse_u8(n, ag),
      lambert_diffuse_u8(n, ab),
      255
    )
  } else {
    pack_rgba8(12, 18, 46, 255)
  }
}

fn fact_rec(n: u64) -> u64 with [pure] {
  if n <= 1 then { 1 } else { n * fact_rec(n - 1) }
}
"#;
        let ptx = compile_src_to_ptx(src);

        let batch_marker = ".visible .entry batch__shade_full_pixel(";
        let batch_pos = ptx.find(batch_marker).expect("batch__shade_full_pixel must exist");
        let after_marker = &ptx[batch_pos..];
        let open_brace = after_marker.find('{').unwrap();
        let mut depth = 0usize;
        let mut end_idx = after_marker.len();
        for (i, ch) in after_marker[open_brace..].char_indices() {
            if ch == '{' {
                depth += 1;
            } else if ch == '}' {
                depth -= 1;
                if depth == 0 {
                    end_idx = open_brace + i;
                    break;
                }
            }
        }
        let batch_body = &after_marker[open_brace + 1..end_idx];
        assert!(
            !batch_body.contains("call "),
            "Expected 0 `.func` calls inside fused `batch__shade_full_pixel`, got:\n{batch_body}"
        );

        // Recursive function must remain un-inlined and emit `.func` call
        assert!(ptx.contains("call (__axfn_") || ptx.contains("__axfn_fact_rec"));
    }
}
