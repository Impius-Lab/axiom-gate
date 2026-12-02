#![forbid(unsafe_code)]

use crate::ast::block::MlirBlock;
use crate::ast::module::MlirModule;
use crate::ast::ops::{MlirAttr, MlirOp};
use crate::ast::region::MlirRegion;
use crate::ast::types::MlirType;
use crate::ast::values::MlirValue;
use crate::dialects::arith::ArithDialect;
use crate::dialects::axiom::AxiomDialect;
use crate::error::MlirError;
use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use std::collections::HashMap;

#[derive(Debug, Clone)]
enum ScopeEntry {
    Imm(MlirValue, MlirType),
    MutSlot(MlirValue, MlirType),
}

struct LoweringCtx<'a> {
    type_defs: &'a HashMap<String, Vec<(String, String)>>,
    func_param_types: &'a HashMap<String, Vec<MlirType>>,
    func_ret_types: &'a HashMap<String, MlirType>,
    prefer_signed_lits: bool,
}

/// Returns `true` when `expr` is an `extern_import` external contract stub body.
pub fn is_extern_import_body(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::FreeVar(s) => s == "extern_import",
        WireExpr::Call(func, _) => func == "extern_import",
        WireExpr::Ret(inner) => is_extern_import_body(inner),
        WireExpr::Block(stmts) if !stmts.is_empty() => {
            stmts.last().is_some_and(is_extern_import_body)
                && stmts[..stmts.len() - 1].iter().all(|s| {
                    matches!(s, WireExpr::Dup(_) | WireExpr::Drop(_) | WireExpr::ConstUnit)
                })
        }
        _ => false,
    }
}

fn is_valid_wasm_ident(s: &str) -> bool {
    let Some(first) = s.bytes().next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == b'_')
        && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
}

/// Parses a canonical AXIOM v5.0 slice type (`"&[T]"` or `"&mut [T]"`), returning `Some((is_mut, elem_ty))`.
pub fn parse_slice_type(ty_str: &str) -> Option<(bool, &'static str)> {
    let trimmed = ty_str.trim();
    let rest = trimmed.strip_prefix('&')?.trim_start();
    let (is_mut, bracketed) = if let Some(after_mut) = rest.strip_prefix("mut") {
        let after_mut_trim = after_mut.trim_start();
        if !after_mut_trim.starts_with('[') {
            return None;
        }
        (true, after_mut_trim)
    } else {
        (false, rest)
    };
    let inner = bracketed.strip_prefix('[')?.strip_suffix(']')?.trim();
    let canonical_elem = match inner {
        "u8" => "u8",
        "u16" => "u16",
        "u32" => "u32",
        "u64" => "u64",
        "i8" => "i8",
        "i16" => "i16",
        "i32" => "i32",
        "i64" => "i64",
        "f32" => "f32",
        "f64" => "f64",
        "bool" => "bool",
        _ => return None,
    };
    Some((is_mut, canonical_elem))
}

/// Returns `true` when `ty_str` is a first-class slice type (`"&[T]"` or `"&mut [T]"`).
pub fn is_slice_type(ty_str: &str) -> bool {
    parse_slice_type(ty_str).is_some()
}

/// Returns `true` when `callee` is one of the 11 built-in AXIOM v5.0 multi-slice intrinsics.
pub fn is_multi_slice_intrinsic(callee: &str) -> bool {
    matches!(
        callee,
        "slice_len"
            | "slice_get_u64"
            | "slice_get_i64"
            | "slice_get_f64"
            | "slice_get_f32"
            | "slice_get_u8"
            | "slice_set_u64"
            | "slice_set_i64"
            | "slice_set_f64"
            | "slice_set_f32"
            | "slice_set_u8"
    )
}

/// Returns `true` when `callee` is a mutating AXIOM v5.0 multi-slice store intrinsic (`slice_set_*`).
pub fn is_multi_slice_mut_intrinsic(callee: &str) -> bool {
    matches!(
        callee,
        "slice_set_u64" | "slice_set_i64" | "slice_set_f64" | "slice_set_f32" | "slice_set_u8"
    )
}

/// Returns `true` when `expr` invokes any built-in AXIOM v5.0 multi-slice intrinsic.
pub fn expr_uses_multi_slices(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::Call(callee, args) => {
            is_multi_slice_intrinsic(callee) || args.iter().any(expr_uses_multi_slices)
        }
        WireExpr::Let(a, b) | WireExpr::LetMut(a, b) | WireExpr::AssignMut(_, a, b) => {
            expr_uses_multi_slices(a) || expr_uses_multi_slices(b)
        }
        WireExpr::Gamma(c, t, e) => {
            expr_uses_multi_slices(c) || expr_uses_multi_slices(t) || expr_uses_multi_slices(e)
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => expr_uses_multi_slices(l) || expr_uses_multi_slices(r),
        WireExpr::Unary(_, inner)
        | WireExpr::Ret(inner)
        | WireExpr::FieldAccess(inner, _)
        | WireExpr::RegionScope(_, inner) => expr_uses_multi_slices(inner),
        WireExpr::Block(items)
        | WireExpr::Reuse(_, _, items)
        | WireExpr::RegionAlloc(_, _, items) => items.iter().any(expr_uses_multi_slices),
        WireExpr::DialectOp { args, .. } => args.iter().any(expr_uses_multi_slices),
        _ => false,
    }
}

/// Returns `true` when `module` declares any `&[T]` / `&mut [T]` slice parameter or invokes any multi-slice intrinsic.
pub fn module_uses_multi_slices(module: &WireModule) -> bool {
    module.decls.iter().any(|d| match d {
        WireDecl::Func(f) => {
            f.params.iter().any(|p| is_slice_type(p))
                || is_slice_type(&f.ret_type)
                || is_multi_slice_intrinsic(&f.name)
                || (!is_extern_import_body(&f.body) && expr_uses_multi_slices(&f.body))
                || f.requires.iter().any(expr_uses_multi_slices)
                || f.ensures.iter().any(expr_uses_multi_slices)
        }
        _ => false,
    })
}

/// Returns `true` when `expr` invokes any `v7.0` `Vec<T>`, `Str`, or WASI 0.2 intrinsic or string literal.
pub fn expr_uses_v70_collections(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::StringLit(_) => true,
        WireExpr::Call(callee, args) => {
            axiom_codec::v70::is_v70_intrinsic(callee)
                || args.iter().any(expr_uses_v70_collections)
        }
        WireExpr::Let(a, b) | WireExpr::LetMut(a, b) | WireExpr::AssignMut(_, a, b) => {
            expr_uses_v70_collections(a) || expr_uses_v70_collections(b)
        }
        WireExpr::Gamma(c, t, e) => {
            expr_uses_v70_collections(c)
                || expr_uses_v70_collections(t)
                || expr_uses_v70_collections(e)
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => expr_uses_v70_collections(l) || expr_uses_v70_collections(r),
        WireExpr::Unary(_, inner)
        | WireExpr::Ret(inner)
        | WireExpr::FieldAccess(inner, _)
        | WireExpr::RegionScope(_, inner) => expr_uses_v70_collections(inner),
        WireExpr::Block(items)
        | WireExpr::Reuse(_, _, items)
        | WireExpr::RegionAlloc(_, _, items) => items.iter().any(expr_uses_v70_collections),
        WireExpr::DialectOp { args, .. } => args.iter().any(expr_uses_v70_collections),
        _ => false,
    }
}

/// Returns `true` when `module` uses `v7.0` owned collections (`Vec<T>`, `Str`) or WASI 0.2 capability I/O.
pub fn module_uses_v70_collections(module: &WireModule) -> bool {
    module.decls.iter().any(|d| match d {
        WireDecl::Func(f) => {
            f.params
                .iter()
                .any(|p| axiom_codec::v70::type_uses_v70_features(p))
                || axiom_codec::v70::type_uses_v70_features(&f.ret_type)
                || axiom_codec::v70::is_v70_intrinsic(&f.name)
                || (!is_extern_import_body(&f.body) && expr_uses_v70_collections(&f.body))
                || f.requires.iter().any(expr_uses_v70_collections)
                || f.ensures.iter().any(expr_uses_v70_collections)
        }
        WireDecl::TypeDef { fields, .. } => fields
            .iter()
            .any(|(_, fty)| axiom_codec::v70::type_uses_v70_features(fty)),
        _ => false,
    })
}

/// Returns `true` when `callee` is a built-in read-only symbolic slice load intrinsic (`slice_load_f32` / `slice_load_f64`).
pub fn is_slice_load_intrinsic(callee: &str) -> bool {
    matches!(callee, "slice_load_f32" | "slice_load_f64")
}

/// Returns `true` when `callee` is a built-in 64-bit word linear-memory or slice intrinsic.
pub fn is_word_mem_intrinsic(callee: &str) -> bool {
    matches!(
        callee,
        "mem_load_u64"
            | "mem_store_u64"
            | "mem_load_f64"
            | "mem_store_f64"
            | "mem_load_f32"
            | "mem_store_f32"
            | "slice_load_f32"
            | "slice_load_f64"
    )
}

/// Returns `true` when `callee` is a built-in Wasm linear-memory byte, word, or slice intrinsic.
pub fn is_wasm_mem_intrinsic(callee: &str) -> bool {
    is_word_mem_intrinsic(callee)
        || matches!(
            callee,
            "wasm_mem_load_u8" | "wasm_mem_store_u8" | "mem_load_u8" | "mem_store_u8"
        )
}

/// Returns `(param_types, ret_type)` for all canonical AXIOM built-in math, cast, pixel-pack, and memory/slice intrinsics.
pub fn builtin_intrinsic_sig(callee: &str) -> Option<(&'static [&'static str], &'static str)> {
    match callee {
        // Exact f64 math
        "abs_f64" | "floor_f64" | "sqrt_f64" | "rsqrt_f64" | "sin_f64" | "cos_f64" | "exp_f64" => {
            Some((&["f64"], "f64"))
        }
        "min_f64" | "max_f64" => Some((&["f64", "f64"], "f64")),
        "fma_f64" => Some((&["f64", "f64", "f64"], "f64")),

        // Fast shader f32 math
        "abs_f32" | "floor_f32" | "sqrt_f32" | "rsqrt_f32" | "sin_f32" | "cos_f32" | "exp_f32" => {
            Some((&["f32"], "f32"))
        }
        "min_f32" | "max_f32" => Some((&["f32", "f32"], "f32")),
        "fma_f32" => Some((&["f32", "f32", "f32"], "f32")),

        // Type casts & Win32/GPU pixel packer
        "f64_to_f32" => Some((&["f64"], "f32")),
        "f32_to_f64" => Some((&["f32"], "f64")),
        "i64_to_f64" => Some((&["i64"], "f64")),
        "u32_to_f32" => Some((&["u32"], "f32")),
        "u64_to_f32" => Some((&["u64"], "f32")),
        "f32_to_u32_sat" => Some((&["f32"], "u32")),
        "f32_to_u64_sat" => Some((&["f32"], "u64")),
        "pack_bgra8_f32" => Some((&["f32", "f32", "f32", "f32"], "u32")),

        // Typed linear memory & read-only symbolic slice intrinsics
        "mem_load_u64" => Some((&["u64"], "u64")),
        "mem_store_u64" => Some((&["u64", "u64"], "u64")),
        "mem_load_u8" | "wasm_mem_load_u8" => Some((&["u64"], "u64")),
        "mem_store_u8" | "wasm_mem_store_u8" => Some((&["u64", "u64"], "u64")),
        "mem_load_f64" => Some((&["u64"], "f64")),
        "mem_store_f64" => Some((&["u64", "f64"], "f64")),
        "mem_load_f32" => Some((&["u64"], "f32")),
        "mem_store_f32" => Some((&["u64", "f32"], "f32")),
        "slice_load_f32" => Some((&["u64", "u64"], "f32")),
        "slice_load_f64" => Some((&["u64", "u64"], "f64")),

        // v5.0 First-class multi-slice intrinsics
        "slice_len" => Some((&["u64"], "u64")),
        "slice_get_u64" => Some((&["u64", "u64"], "u64")),
        "slice_get_i64" => Some((&["u64", "u64"], "i64")),
        "slice_get_f64" => Some((&["u64", "u64"], "f64")),
        "slice_get_f32" => Some((&["u64", "u64"], "f32")),
        "slice_get_u8" => Some((&["u64", "u64"], "u64")),
        "slice_set_u64" => Some((&["u64", "u64", "u64"], "u64")),
        "slice_set_i64" => Some((&["u64", "u64", "i64"], "i64")),
        "slice_set_f64" => Some((&["u64", "u64", "f64"], "f64")),
        "slice_set_f32" => Some((&["u64", "u64", "f32"], "f32")),
        "slice_set_u8" => Some((&["u64", "u64", "u64"], "u64")),
        _ => None,
    }
}

/// Returns `true` when `callee` is any built-in AXIOM intrinsic.
pub fn is_builtin_intrinsic(callee: &str) -> bool {
    builtin_intrinsic_sig(callee).is_some()
}

/// Returns `true` when `callee` is one of the 27 AXIOM v7.0 `Vec<T>`, `Str`, or WASI 0.2 intrinsics.
pub fn is_v70_builtin_intrinsic(callee: &str) -> bool {
    axiom_codec::v70::is_v70_intrinsic(callee)
}

/// Splits a `<mod>__<fn>` cross-module symbol into `(imp_mod, imp_fn)` when valid.
/// Excludes internal runtime prefixes (`axiom_rt`, `axiom_internal`) and non-`__` helpers (`axiom_dup`).
pub fn split_wasm_import_symbol(callee: &str) -> Option<(&str, &str)> {
    let (imp_mod, imp_fn) = callee.split_once("__")?;
    if imp_mod.is_empty()
        || imp_fn.is_empty()
        || imp_mod.starts_with('_')
        || imp_fn.starts_with('_')
        || imp_mod == "axiom_rt"
        || imp_mod == "axiom_internal"
    {
        return None;
    }
    if is_valid_wasm_ident(imp_mod) && is_valid_wasm_ident(imp_fn) {
        Some((imp_mod, imp_fn))
    } else {
        None
    }
}

/// Lowers a post-Perceus `WireModule` to an `MlirModule` containing `axiom` MLIR operations.
pub fn lower_wire_module(module: &WireModule) -> Result<MlirModule, MlirError> {
    let mut mlir_mod = MlirModule::new("axiom_module");

    // Add blake3 digest attribute
    let hex_digest = blake3::Hash::from_bytes(module.hash).to_hex().to_string();
    mlir_mod
        .attributes
        .push(("blake3_digest".to_string(), MlirAttr::String(hex_digest)));

    let uses_v70 = module_uses_v70_collections(module);
    if module_uses_multi_slices(module) || uses_v70 {
        mlir_mod
            .attributes
            .push(("uses_multi_slices".to_string(), MlirAttr::Bool(true)));
    }
    if uses_v70 {
        mlir_mod
            .attributes
            .push(("uses_v70_collections".to_string(), MlirAttr::Bool(true)));
    }

    let mut type_defs = HashMap::new();

    // First pass: collect type definitions
    for decl in &module.decls {
        if let WireDecl::TypeDef { name, fields } = decl {
            type_defs.insert(name.clone(), fields.clone());
            let field_attrs: Vec<MlirAttr> = fields
                .iter()
                .map(|(f_name, f_type)| {
                    MlirAttr::Array(vec![
                        MlirAttr::String(f_name.clone()),
                        MlirAttr::String(f_type.clone()),
                    ])
                })
                .collect();
            mlir_mod
                .attributes
                .push((format!("typedef.{name}"), MlirAttr::Array(field_attrs)));
        }
    }

    // Collect function signatures for typed call lowering
    let mut func_param_types = HashMap::new();
    let mut func_ret_types = HashMap::new();
    for decl in &module.decls {
        if let WireDecl::Func(func) = decl {
            let p_tys: Vec<MlirType> = func
                .params
                .iter()
                .map(|p| parse_wire_type(p, &type_defs))
                .collect();
            func_param_types.insert(func.name.clone(), p_tys);
            func_ret_types.insert(
                func.name.clone(),
                parse_wire_type(&func.ret_type, &type_defs),
            );
        }
    }

    let ctx = LoweringCtx {
        type_defs: &type_defs,
        func_param_types: &func_param_types,
        func_ret_types: &func_ret_types,
        prefer_signed_lits: false,
    };

    // Second pass: lower functions
    for decl in &module.decls {
        if let WireDecl::Func(func) = decl {
            let func_op = lower_wire_func(func, &ctx)?;
            mlir_mod.push_op(func_op);
        }
    }

    Ok(mlir_mod)
}

fn parse_wire_type(ty_str: &str, type_defs: &HashMap<String, Vec<(String, String)>>) -> MlirType {
    if is_slice_type(ty_str) {
        return MlirType::I(64);
    }
    if let Some((_, elem)) = axiom_codec::v70::parse_vec_type(ty_str) {
        return MlirType::Custom(format!("!axiom.vec<{elem}>"));
    }
    if axiom_codec::v70::is_str_type(ty_str) {
        return MlirType::Custom("!axiom.str".to_string());
    }
    if let Some(cap) = axiom_codec::v70::parse_cap_type(ty_str) {
        return MlirType::Custom(format!("!axiom.cap<{cap}>"));
    }
    let clean = axiom_codec::v70::strip_mut_and_region(ty_str)
        .trim()
        .trim_start_matches('&')
        .trim();
    match clean {
        "unit" | "()" => MlirType::Unit,
        "bool" => MlirType::Bool,
        "i8" => MlirType::SI(8),
        "i16" => MlirType::SI(16),
        "i32" => MlirType::SI(32),
        "i64" => MlirType::SI(64),
        "u8" => MlirType::UI(8),
        "u16" => MlirType::UI(16),
        "u32" => MlirType::UI(32),
        "u64" => MlirType::UI(64),
        "f32" => MlirType::F32,
        "f64" => MlirType::F64,
        "index" => MlirType::Index,
        _ => {
            if let Some(inner) = clean.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
                if let Some((elem_str, len_str)) = inner.split_once(';') {
                    let elem_ty = parse_wire_type(elem_str.trim(), type_defs);
                    let dim = len_str.trim().parse::<u64>().ok();
                    return MlirType::Tensor {
                        shape: vec![dim],
                        elem_ty: Box::new(elem_ty),
                    };
                }
            }
            if type_defs.contains_key(clean) {
                MlirType::AxiomPtr(Box::new(MlirType::Custom(clean.to_string())))
            } else if let Some(inner) = clean
                .strip_prefix("Option<")
                .and_then(|s| s.strip_suffix('>'))
            {
                let norm = resolve_option_typedef(inner.trim(), type_defs);
                MlirType::AxiomPtr(Box::new(MlirType::Custom(norm)))
            } else if let Some(inner) = clean
                .strip_prefix("Result<")
                .and_then(|s| s.strip_suffix('>'))
            {
                let (ok_t, err_t) = inner
                    .split_once(',')
                    .map(|(a, b)| (a.trim(), b.trim()))
                    .unwrap_or((inner.trim(), "u64"));
                let norm = resolve_result_typedef(ok_t, err_t, type_defs);
                MlirType::AxiomPtr(Box::new(MlirType::Custom(norm)))
            } else if clean == "Option"
                || clean.starts_with("Option__inst__")
                || clean == "Result"
                || clean.starts_with("Result__inst__")
            {
                MlirType::AxiomPtr(Box::new(MlirType::Custom(clean.to_string())))
            } else {
                MlirType::Custom(clean.to_string())
            }
        }
    }
}

fn extract_vec_elem_from_mlir_ty(ty: &MlirType) -> Option<&str> {
    match ty {
        MlirType::Custom(s) => s.strip_prefix("!axiom.vec<")?.strip_suffix('>'),
        _ => None,
    }
}

fn resolve_option_typedef(
    elem_ty: &str,
    type_defs: &HashMap<String, Vec<(String, String)>>,
) -> String {
    let inst = format!("Option__inst__{elem_ty}");
    if type_defs.contains_key(&inst) {
        inst
    } else if type_defs.contains_key("Option") {
        "Option".to_string()
    } else {
        inst
    }
}

fn resolve_result_typedef(
    ok_ty: &str,
    err_ty: &str,
    type_defs: &HashMap<String, Vec<(String, String)>>,
) -> String {
    let inst = format!("Result__inst__{ok_ty}__{err_ty}");
    if type_defs.contains_key(&inst) {
        inst
    } else if type_defs.contains_key("Result") {
        "Result".to_string()
    } else {
        inst
    }
}

fn is_unsigned_type(ty: &MlirType) -> bool {
    matches!(ty, MlirType::UI(_))
}

fn unify_numeric_type(lhs: &MlirType, rhs: &MlirType) -> MlirType {
    match (lhs, rhs) {
        (MlirType::F64, _) | (_, MlirType::F64) => MlirType::F64,
        (MlirType::F32, _) | (_, MlirType::F32) => MlirType::F32,
        (MlirType::UI(w1), MlirType::UI(w2)) => MlirType::UI((*w1).max(*w2)),
        (MlirType::UI(w), _) | (_, MlirType::UI(w)) if !lhs.is_integer() || !rhs.is_integer() => {
            MlirType::UI(*w)
        }
        (MlirType::UI(w), MlirType::SI(_)) | (MlirType::SI(_), MlirType::UI(w)) => {
            MlirType::UI(*w)
        }
        (MlirType::SI(w1), MlirType::SI(w2)) => MlirType::SI((*w1).max(*w2)),
        (MlirType::I(w1), MlirType::I(w2)) => MlirType::I((*w1).max(*w2)),
        (MlirType::Bool, MlirType::Bool) => MlirType::Bool,
        _ => lhs.clone(),
    }
}

fn lower_wire_func(func: &WireFunc, ctx: &LoweringCtx<'_>) -> Result<MlirOp, MlirError> {
    let mut param_types = Vec::new();
    let mut entry_args = Vec::new();
    let mut ssa_scope = Vec::new();

    for (i, p_str) in func.params.iter().enumerate() {
        let ty = parse_wire_type(p_str, ctx.type_defs);
        let arg_val = MlirValue::Named(format!("arg{i}"));
        param_types.push(ty.clone());
        entry_args.push((arg_val.clone(), ty.clone()));
        ssa_scope.push(ScopeEntry::Imm(arg_val, ty));
    }

    let ret_type = parse_wire_type(&func.ret_type, ctx.type_defs);

    if is_extern_import_body(&func.body) {
        return Ok(AxiomDialect::lambda_extern(
            &func.name,
            param_types,
            ret_type,
            func.effects.clone(),
            func.param_borrows.clone(),
        ));
    }

    let has_ui = param_types.iter().any(is_unsigned_type) || is_unsigned_type(&ret_type);
    let has_si = param_types
        .iter()
        .any(|t| matches!(t, MlirType::SI(_)))
        || matches!(ret_type, MlirType::SI(_));
    let fn_ctx = LoweringCtx {
        type_defs: ctx.type_defs,
        func_param_types: ctx.func_param_types,
        func_ret_types: ctx.func_ret_types,
        prefer_signed_lits: has_si && !has_ui,
    };

    let mut body_block = MlirBlock::new("entry").with_args(entry_args);
    let mut next_ssa_id = 0u32;

    let (final_val, _final_ty) = lower_wire_expr_hinted(
        &func.body,
        &mut body_block,
        &mut ssa_scope,
        &mut next_ssa_id,
        &fn_ctx,
        Some(&ret_type),
    )?;

    if ret_type == MlirType::Unit {
        body_block.push_op(AxiomDialect::ret(None));
    } else {
        body_block.push_op(AxiomDialect::ret(Some(final_val)));
    }

    let region = MlirRegion::single_block(body_block);

    Ok(AxiomDialect::lambda(
        &func.name,
        param_types,
        ret_type,
        func.effects.clone(),
        func.param_borrows.clone(),
        region,
    ))
}

fn alloc_ssa(next_ssa_id: &mut u32) -> MlirValue {
    let id = *next_ssa_id;
    *next_ssa_id += 1;
    MlirValue::Ssa(id)
}

fn resolve_struct_name(ty: &MlirType) -> Option<&str> {
    match ty {
        MlirType::AxiomPtr(inner) | MlirType::AxiomBorrow(inner) | MlirType::AxiomMut(inner) => {
            resolve_struct_name(inner)
        }
        MlirType::Custom(name) => Some(name.trim_start_matches("!axiom.ptr<").trim_end_matches('>')),
        _ => None,
    }
}

fn is_float_lit_wire_expr(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::ConstF64(_) => true,
        WireExpr::Unary(op, inner) if op == "-" => is_float_lit_wire_expr(inner),
        WireExpr::Block(items) => items.last().is_some_and(is_float_lit_wire_expr),
        _ => false,
    }
}

fn lower_float_aware_pair(
    lhs: &WireExpr,
    rhs: &WireExpr,
    block: &mut MlirBlock,
    scope: &mut Vec<ScopeEntry>,
    next_ssa_id: &mut u32,
    ctx: &LoweringCtx<'_>,
    hint: Option<&MlirType>,
) -> Result<(MlirValue, MlirType, MlirValue, MlirType), MlirError> {
    let lhs_flit = is_float_lit_wire_expr(lhs);
    let rhs_flit = is_float_lit_wire_expr(rhs);
    if lhs_flit && !rhs_flit {
        let mut r_tmp_block = MlirBlock::new("rhs_probe");
        let mut r_tmp_scope = scope.clone();
        let mut probe_ssa = *next_ssa_id;
        let (_, r_probe_ty) =
            lower_wire_expr_hinted(rhs, &mut r_tmp_block, &mut r_tmp_scope, &mut probe_ssa, ctx, hint)?;
        let l_hint = if r_probe_ty == MlirType::F32 {
            Some(&MlirType::F32)
        } else {
            hint
        };
        let (l, l_ty) = lower_wire_expr_hinted(lhs, block, scope, next_ssa_id, ctx, l_hint)?;
        let (r, r_ty) = lower_wire_expr_hinted(rhs, block, scope, next_ssa_id, ctx, hint)?;
        return Ok((l, l_ty, r, r_ty));
    }
    let (l, l_ty) = lower_wire_expr_hinted(lhs, block, scope, next_ssa_id, ctx, hint)?;
    let r_hint = if rhs_flit && l_ty == MlirType::F32 {
        Some(&MlirType::F32)
    } else {
        hint
    };
    let (r, r_ty) = lower_wire_expr_hinted(rhs, block, scope, next_ssa_id, ctx, r_hint)?;
    Ok((l, l_ty, r, r_ty))
}

fn lower_wire_expr(
    expr: &WireExpr,
    block: &mut MlirBlock,
    scope: &mut Vec<ScopeEntry>,
    next_ssa_id: &mut u32,
    ctx: &LoweringCtx<'_>,
) -> Result<(MlirValue, MlirType), MlirError> {
    lower_wire_expr_hinted(expr, block, scope, next_ssa_id, ctx, None)
}

fn lower_wire_expr_hinted(
    expr: &WireExpr,
    block: &mut MlirBlock,
    scope: &mut Vec<ScopeEntry>,
    next_ssa_id: &mut u32,
    ctx: &LoweringCtx<'_>,
    hint: Option<&MlirType>,
) -> Result<(MlirValue, MlirType), MlirError> {
    match expr {
        WireExpr::Var(idx) => {
            let index = *idx as usize;
            if index >= scope.len() {
                return Err(MlirError::Lowering(format!(
                    "De Bruijn index {} out of scope (len {})",
                    index,
                    scope.len()
                )));
            }
            match &scope[scope.len() - 1 - index] {
                ScopeEntry::Imm(val, ty) => Ok((val.clone(), ty.clone())),
                ScopeEntry::MutSlot(slot, elem_ty) => {
                    let res = alloc_ssa(next_ssa_id);
                    let ty = elem_ty.clone();
                    block.push_op(AxiomDialect::load_mut(slot.clone(), res.clone(), ty.clone()));
                    Ok((res, ty))
                }
            }
        }
        WireExpr::FreeVar(name) => Ok((MlirValue::Named(name.clone()), MlirType::SI(64))),
        WireExpr::ConstU64(v) => {
            let res = alloc_ssa(next_ssa_id);
            let lit_ty = if ctx.prefer_signed_lits && *v <= i64::MAX as u64 {
                MlirType::SI(64)
            } else {
                MlirType::UI(64)
            };
            block.push_op(ArithDialect::constant_int(
                res.clone(),
                *v as i64,
                lit_ty.clone(),
            ));
            Ok((res, lit_ty))
        }
        WireExpr::ConstI64(v) => {
            let res = alloc_ssa(next_ssa_id);
            block.push_op(ArithDialect::constant_int(res.clone(), *v, MlirType::SI(64)));
            Ok((res, MlirType::SI(64)))
        }
        WireExpr::ConstF64(bits) => {
            let res = alloc_ssa(next_ssa_id);
            let val = f64::from_bits(*bits);
            if hint == Some(&MlirType::F32) {
                let f32_val = (val as f32) as f64;
                block.push_op(ArithDialect::constant_float(
                    res.clone(),
                    f32_val,
                    MlirType::F32,
                ));
                Ok((res, MlirType::F32))
            } else {
                block.push_op(ArithDialect::constant_float(res.clone(), val, MlirType::F64));
                Ok((res, MlirType::F64))
            }
        }
        WireExpr::ConstBool(b) => {
            let res = alloc_ssa(next_ssa_id);
            block.push_op(ArithDialect::constant_bool(res.clone(), *b));
            Ok((res, MlirType::Bool))
        }
        WireExpr::ConstUnit => {
            let res = alloc_ssa(next_ssa_id);
            let op = MlirOp::new("arith", "constant")
                .with_results(vec![(res.clone(), MlirType::Unit)])
                .with_attributes(vec![(
                    "value".to_string(),
                    MlirAttr::String("unit".to_string()),
                )]);
            block.push_op(op);
            Ok((res, MlirType::Unit))
        }
        WireExpr::StringLit(s) => {
            let res = alloc_ssa(next_ssa_id);
            let str_ty = MlirType::Custom("!axiom.str".to_string());
            let op = MlirOp::new("arith", "constant")
                .with_results(vec![(res.clone(), str_ty.clone())])
                .with_attributes(vec![("value".to_string(), MlirAttr::String(s.clone()))]);
            block.push_op(op);
            Ok((res, str_ty))
        }
        WireExpr::Let(val_expr, body_expr) => {
            let (val, val_ty) = lower_wire_expr(val_expr, block, scope, next_ssa_id, ctx)?;
            scope.push(ScopeEntry::Imm(val, val_ty));
            let body_res = lower_wire_expr_hinted(body_expr, block, scope, next_ssa_id, ctx, hint)?;
            scope.pop();
            Ok(body_res)
        }
        WireExpr::LetMut(val_expr, body_expr) => {
            let (val, elem_ty) = lower_wire_expr(val_expr, block, scope, next_ssa_id, ctx)?;
            let slot = alloc_ssa(next_ssa_id);
            block.push_op(AxiomDialect::var_mut(val, slot.clone(), elem_ty.clone()));
            scope.push(ScopeEntry::MutSlot(slot, elem_ty));
            let body_res = lower_wire_expr_hinted(body_expr, block, scope, next_ssa_id, ctx, hint)?;
            scope.pop();
            Ok(body_res)
        }
        WireExpr::AssignMut(idx, new_val_expr, body_expr) => {
            let index = *idx as usize;
            if index >= scope.len() {
                return Err(MlirError::Lowering(format!(
                    "AssignMut index {index} out of scope"
                )));
            }
            let (slot, slot_ty) = match &scope[scope.len() - 1 - index] {
                ScopeEntry::MutSlot(s, t) => (s.clone(), t.clone()),
                ScopeEntry::Imm(v, t) => (v.clone(), t.clone()),
            };
            let (new_val, _) =
                lower_wire_expr_hinted(new_val_expr, block, scope, next_ssa_id, ctx, Some(&slot_ty))?;
            block.push_op(AxiomDialect::assign_mut(slot, new_val));
            lower_wire_expr_hinted(body_expr, block, scope, next_ssa_id, ctx, hint)
        }
        WireExpr::Gamma(cond_expr, then_expr, else_expr) => {
            let (cond_val, _) = lower_wire_expr(cond_expr, block, scope, next_ssa_id, ctx)?;
            let then_flit = is_float_lit_wire_expr(then_expr);
            let else_flit = is_float_lit_wire_expr(else_expr);
            let mut then_hint = hint;
            if then_flit && !else_flit && then_hint.is_none() {
                let mut probe_b = MlirBlock::new("else_probe");
                let mut probe_s = scope.clone();
                let mut probe_id = *next_ssa_id;
                let (_, e_probe_ty) = lower_wire_expr_hinted(
                    else_expr,
                    &mut probe_b,
                    &mut probe_s,
                    &mut probe_id,
                    ctx,
                    hint,
                )?;
                if e_probe_ty == MlirType::F32 {
                    then_hint = Some(&MlirType::F32);
                }
            }

            // Then branch
            let mut then_block = MlirBlock::new("then");
            let mut then_scope = scope.clone();
            let (then_res, then_ty) = lower_wire_expr_hinted(
                then_expr,
                &mut then_block,
                &mut then_scope,
                next_ssa_id,
                ctx,
                then_hint,
            )?;
            if then_ty == MlirType::Unit {
                then_block.push_op(AxiomDialect::yield_op(vec![]));
            } else {
                then_block.push_op(AxiomDialect::yield_op(vec![then_res]));
            }
            let then_region = MlirRegion::single_block(then_block);

            // Else branch
            let else_hint = if else_flit && then_ty == MlirType::F32 {
                Some(&MlirType::F32)
            } else {
                hint
            };
            let mut else_block = MlirBlock::new("else");
            let mut else_scope = scope.clone();
            let (else_res, else_ty) = lower_wire_expr_hinted(
                else_expr,
                &mut else_block,
                &mut else_scope,
                next_ssa_id,
                ctx,
                else_hint,
            )?;
            if else_ty == MlirType::Unit {
                else_block.push_op(AxiomDialect::yield_op(vec![]));
            } else {
                else_block.push_op(AxiomDialect::yield_op(vec![else_res]));
            }
            let else_region = MlirRegion::single_block(else_block);

            let gamma_ty = unify_numeric_type(&then_ty, &else_ty);
            let res_val = alloc_ssa(next_ssa_id);
            block.push_op(AxiomDialect::gamma(
                cond_val,
                res_val.clone(),
                gamma_ty.clone(),
                then_region,
                else_region,
            ));
            Ok((res_val, gamma_ty))
        }
        WireExpr::Call(callee, args) => {
            if axiom_codec::v70::is_v70_intrinsic(callee) {
                let (base_callee, explicit_targs) =
                    axiom_codec::wire::ast::split_generic_header(callee);
                let mut lowered_args = Vec::with_capacity(args.len());
                let mut vec_elem: Option<String> = explicit_targs.first().cloned();
                if vec_elem.is_none() && base_callee == "vec_new" {
                    if let Some(h) = hint.and_then(extract_vec_elem_from_mlir_ty) {
                        vec_elem = Some(h.to_string());
                    }
                }
                for (i, arg) in args.iter().enumerate() {
                    let arg_hint_owned: Option<MlirType> = match (base_callee, i) {
                        ("vec_new", 0)
                        | ("vec_get", 1)
                        | ("vec_set", 1)
                        | ("vec_reserve", 1)
                        | ("str_byte_at", 1)
                        | ("str_slice", 1)
                        | ("str_slice", 2)
                        | ("str_from_u64", 0) => Some(MlirType::UI(64)),
                        ("vec_push", 1) | ("vec_set", 2) => {
                            vec_elem.as_deref().map(|e| parse_wire_type(e, ctx.type_defs))
                        }
                        _ => None,
                    };
                    let (arg_val, arg_ty) = lower_wire_expr_hinted(
                        arg,
                        block,
                        scope,
                        next_ssa_id,
                        ctx,
                        arg_hint_owned.as_ref(),
                    )?;
                    if i == 0 && vec_elem.is_none() {
                        if let Some(e) = extract_vec_elem_from_mlir_ty(&arg_ty) {
                            vec_elem = Some(e.to_string());
                        }
                    }
                    lowered_args.push(arg_val);
                }
                let resolved_elem = vec_elem.as_deref().unwrap_or("u64");
                let ret_ty = match base_callee {
                    "vec_new" => MlirType::Custom(format!("!axiom.vec<{resolved_elem}>")),
                    "vec_len"
                    | "vec_cap"
                    | "vec_push"
                    | "vec_set"
                    | "vec_clear"
                    | "vec_reserve"
                    | "str_len"
                    | "io_print"
                    | "clock_now_ms" => MlirType::UI(64),
                    "vec_as_slice" => MlirType::I(64),
                    "vec_get" => parse_wire_type(resolved_elem, ctx.type_defs),
                    "vec_pop" => {
                        let opt_name = resolve_option_typedef(resolved_elem, ctx.type_defs);
                        MlirType::AxiomPtr(Box::new(MlirType::Custom(opt_name)))
                    }
                    "str_from_utf8" | "fs_read_str" | "http_get" | "http_post" | "io_read_line" => {
                        let res_name = resolve_result_typedef("Str", "u64", ctx.type_defs);
                        MlirType::AxiomPtr(Box::new(MlirType::Custom(res_name)))
                    }
                    "str_parse_u64" | "fs_write_str" => {
                        let res_name = resolve_result_typedef("u64", "u64", ctx.type_defs);
                        MlirType::AxiomPtr(Box::new(MlirType::Custom(res_name)))
                    }
                    "str_byte_at" => MlirType::UI(8),
                    "str_eq" | "str_starts_with" => MlirType::Bool,
                    "str_concat" | "str_slice" | "str_from_u64" => {
                        MlirType::Custom("!axiom.str".to_string())
                    }
                    "str_find" => {
                        let opt_name = resolve_option_typedef("u64", ctx.type_defs);
                        MlirType::AxiomPtr(Box::new(MlirType::Custom(opt_name)))
                    }
                    _ => MlirType::UI(64),
                };
                let res = alloc_ssa(next_ssa_id);
                let results = vec![(res.clone(), ret_ty.clone())];
                let mut call_op = AxiomDialect::call(base_callee, lowered_args, results);
                if matches!(
                    base_callee,
                    "vec_new" | "vec_push" | "vec_pop" | "vec_get" | "vec_set"
                ) {
                    call_op.attributes.push((
                        "elem_type".to_string(),
                        MlirAttr::String(resolved_elem.to_string()),
                    ));
                }
                block.push_op(call_op);
                return Ok((res, ret_ty));
            }
            let expected_params: Option<Vec<MlirType>> =
                if let Some(p_tys) = ctx.func_param_types.get(callee) {
                    Some(p_tys.clone())
                } else if let Some((p_strs, _)) = builtin_intrinsic_sig(callee) {
                    Some(
                        p_strs
                            .iter()
                            .map(|s| parse_wire_type(s, ctx.type_defs))
                            .collect(),
                    )
                } else {
                    ctx.type_defs.get(callee).map(|fields| {
                        fields
                            .iter()
                            .map(|(_, f_ty)| parse_wire_type(f_ty, ctx.type_defs))
                            .collect()
                    })
                };

            let mut lowered_args = Vec::new();
            let mut lowered_arg_tys = Vec::new();
            for (i, arg) in args.iter().enumerate() {
                let arg_hint = expected_params.as_ref().and_then(|ps| ps.get(i));
                let (arg_val, arg_ty) =
                    lower_wire_expr_hinted(arg, block, scope, next_ssa_id, ctx, arg_hint)?;
                lowered_args.push(arg_val);
                lowered_arg_tys.push(arg_ty);
            }
            let ret_ty = if let Some(ty) = ctx.func_ret_types.get(callee) {
                ty.clone()
            } else if let Some((_, r_str)) = builtin_intrinsic_sig(callee) {
                parse_wire_type(r_str, ctx.type_defs)
            } else if ctx.type_defs.contains_key(callee) {
                MlirType::AxiomPtr(Box::new(MlirType::Custom(callee.clone())))
            } else if split_wasm_import_symbol(callee).is_some()
                && !lowered_arg_tys.is_empty()
                && lowered_arg_tys.iter().all(|t| matches!(t, MlirType::UI(_)))
            {
                MlirType::UI(64)
            } else {
                MlirType::SI(64)
            };
            let res = alloc_ssa(next_ssa_id);
            let results = if ret_ty == MlirType::Unit {
                vec![]
            } else {
                vec![(res.clone(), ret_ty.clone())]
            };
            block.push_op(AxiomDialect::call(callee, lowered_args, results));
            Ok((res, ret_ty))
        }
        WireExpr::Add(lhs, rhs) => {
            let (l, l_ty, r, r_ty) =
                lower_float_aware_pair(lhs, rhs, block, scope, next_ssa_id, ctx, hint)?;
            let ty = unify_numeric_type(&l_ty, &r_ty);
            let res = alloc_ssa(next_ssa_id);
            if ty.is_float() {
                block.push_op(ArithDialect::addf(l, r, res.clone(), ty.clone()));
            } else {
                block.push_op(ArithDialect::addi(l, r, res.clone(), ty.clone()));
            }
            Ok((res, ty))
        }
        WireExpr::Sub(lhs, rhs) => {
            let (l, l_ty, r, r_ty) =
                lower_float_aware_pair(lhs, rhs, block, scope, next_ssa_id, ctx, hint)?;
            let ty = unify_numeric_type(&l_ty, &r_ty);
            let res = alloc_ssa(next_ssa_id);
            if ty.is_float() {
                block.push_op(ArithDialect::subf(l, r, res.clone(), ty.clone()));
            } else {
                block.push_op(ArithDialect::subi(l, r, res.clone(), ty.clone()));
            }
            Ok((res, ty))
        }
        WireExpr::Mul(lhs, rhs) => {
            let (l, l_ty, r, r_ty) =
                lower_float_aware_pair(lhs, rhs, block, scope, next_ssa_id, ctx, hint)?;
            let ty = unify_numeric_type(&l_ty, &r_ty);
            let res = alloc_ssa(next_ssa_id);
            if ty.is_float() {
                block.push_op(ArithDialect::mulf(l, r, res.clone(), ty.clone()));
            } else {
                block.push_op(ArithDialect::muli(l, r, res.clone(), ty.clone()));
            }
            Ok((res, ty))
        }
        WireExpr::Le(lhs, rhs) => {
            let (l, l_ty, r, r_ty) =
                lower_float_aware_pair(lhs, rhs, block, scope, next_ssa_id, ctx, None)?;
            let op_ty = unify_numeric_type(&l_ty, &r_ty);
            let res = alloc_ssa(next_ssa_id);
            if op_ty.is_float() {
                block.push_op(ArithDialect::cmpf("ole", l, r, res.clone()));
            } else if is_unsigned_type(&op_ty) {
                block.push_op(ArithDialect::cmpi("ule", l, r, res.clone()));
            } else {
                block.push_op(ArithDialect::cmpi("sle", l, r, res.clone()));
            }
            Ok((res, MlirType::Bool))
        }
        WireExpr::Eq(lhs, rhs) => {
            let (l, l_ty, r, r_ty) =
                lower_float_aware_pair(lhs, rhs, block, scope, next_ssa_id, ctx, None)?;
            let op_ty = unify_numeric_type(&l_ty, &r_ty);
            let res = alloc_ssa(next_ssa_id);
            if op_ty.is_float() {
                block.push_op(ArithDialect::cmpf("oeq", l, r, res.clone()));
            } else {
                block.push_op(ArithDialect::cmpi("eq", l, r, res.clone()));
            }
            Ok((res, MlirType::Bool))
        }
        WireExpr::Binary(op, lhs, rhs) => {
            let sub_hint = match op.as_str() {
                "==" | "!=" | "<=" | "<" | ">=" | ">" | "&&" | "||" => None,
                _ => hint,
            };
            let (l, l_ty, r, r_ty) =
                lower_float_aware_pair(lhs, rhs, block, scope, next_ssa_id, ctx, sub_hint)?;
            let op_ty = unify_numeric_type(&l_ty, &r_ty);
            let res = alloc_ssa(next_ssa_id);
            match op.as_str() {
                "==" => {
                    if op_ty.is_float() {
                        block.push_op(ArithDialect::cmpf("oeq", l, r, res.clone()));
                    } else {
                        block.push_op(ArithDialect::cmpi("eq", l, r, res.clone()));
                    }
                    Ok((res, MlirType::Bool))
                }
                "!=" => {
                    if op_ty.is_float() {
                        block.push_op(ArithDialect::cmpf("une", l, r, res.clone()));
                    } else {
                        block.push_op(ArithDialect::cmpi("ne", l, r, res.clone()));
                    }
                    Ok((res, MlirType::Bool))
                }
                "<=" => {
                    if op_ty.is_float() {
                        block.push_op(ArithDialect::cmpf("ole", l, r, res.clone()));
                    } else if is_unsigned_type(&op_ty) {
                        block.push_op(ArithDialect::cmpi("ule", l, r, res.clone()));
                    } else {
                        block.push_op(ArithDialect::cmpi("sle", l, r, res.clone()));
                    }
                    Ok((res, MlirType::Bool))
                }
                "<" => {
                    if op_ty.is_float() {
                        block.push_op(ArithDialect::cmpf("olt", l, r, res.clone()));
                    } else if is_unsigned_type(&op_ty) {
                        block.push_op(ArithDialect::cmpi("ult", l, r, res.clone()));
                    } else {
                        block.push_op(ArithDialect::cmpi("slt", l, r, res.clone()));
                    }
                    Ok((res, MlirType::Bool))
                }
                ">=" => {
                    if op_ty.is_float() {
                        block.push_op(ArithDialect::cmpf("oge", l, r, res.clone()));
                    } else if is_unsigned_type(&op_ty) {
                        block.push_op(ArithDialect::cmpi("uge", l, r, res.clone()));
                    } else {
                        block.push_op(ArithDialect::cmpi("sge", l, r, res.clone()));
                    }
                    Ok((res, MlirType::Bool))
                }
                ">" => {
                    if op_ty.is_float() {
                        block.push_op(ArithDialect::cmpf("ogt", l, r, res.clone()));
                    } else if is_unsigned_type(&op_ty) {
                        block.push_op(ArithDialect::cmpi("ugt", l, r, res.clone()));
                    } else {
                        block.push_op(ArithDialect::cmpi("sgt", l, r, res.clone()));
                    }
                    Ok((res, MlirType::Bool))
                }
                "&&" => {
                    block.push_op(ArithDialect::binary_int(
                        "andi",
                        l,
                        r,
                        res.clone(),
                        MlirType::Bool,
                    ));
                    Ok((res, MlirType::Bool))
                }
                "||" => {
                    block.push_op(ArithDialect::binary_int(
                        "ori",
                        l,
                        r,
                        res.clone(),
                        MlirType::Bool,
                    ));
                    Ok((res, MlirType::Bool))
                }
                "+" => {
                    if op_ty.is_float() {
                        block.push_op(ArithDialect::addf(l, r, res.clone(), op_ty.clone()));
                    } else {
                        block.push_op(ArithDialect::addi(l, r, res.clone(), op_ty.clone()));
                    }
                    Ok((res, op_ty))
                }
                "-" => {
                    if op_ty.is_float() {
                        block.push_op(ArithDialect::subf(l, r, res.clone(), op_ty.clone()));
                    } else {
                        block.push_op(ArithDialect::subi(l, r, res.clone(), op_ty.clone()));
                    }
                    Ok((res, op_ty))
                }
                "*" => {
                    if op_ty.is_float() {
                        block.push_op(ArithDialect::mulf(l, r, res.clone(), op_ty.clone()));
                    } else {
                        block.push_op(ArithDialect::muli(l, r, res.clone(), op_ty.clone()));
                    }
                    Ok((res, op_ty))
                }
                "/" => {
                    if op_ty.is_float() {
                        block.push_op(ArithDialect::divf(l, r, res.clone(), op_ty.clone()));
                    } else {
                        let arith_op = if is_unsigned_type(&l_ty) || is_unsigned_type(&op_ty) {
                            "divui"
                        } else {
                            "divsi"
                        };
                        block.push_op(ArithDialect::binary_int(
                            arith_op,
                            l,
                            r,
                            res.clone(),
                            op_ty.clone(),
                        ));
                    }
                    Ok((res, op_ty))
                }
                "%" => {
                    let arith_op = if is_unsigned_type(&l_ty) || is_unsigned_type(&op_ty) {
                        "remui"
                    } else {
                        "remsi"
                    };
                    block.push_op(ArithDialect::binary_int(
                        arith_op,
                        l,
                        r,
                        res.clone(),
                        op_ty.clone(),
                    ));
                    Ok((res, op_ty))
                }
                "&" => {
                    block.push_op(ArithDialect::binary_int(
                        "andi",
                        l,
                        r,
                        res.clone(),
                        op_ty.clone(),
                    ));
                    Ok((res, op_ty))
                }
                "|" => {
                    block.push_op(ArithDialect::binary_int(
                        "ori",
                        l,
                        r,
                        res.clone(),
                        op_ty.clone(),
                    ));
                    Ok((res, op_ty))
                }
                "^" => {
                    block.push_op(ArithDialect::binary_int(
                        "xori",
                        l,
                        r,
                        res.clone(),
                        op_ty.clone(),
                    ));
                    Ok((res, op_ty))
                }
                "<<" => {
                    block.push_op(ArithDialect::binary_int(
                        "shli",
                        l,
                        r,
                        res.clone(),
                        l_ty.clone(),
                    ));
                    Ok((res, l_ty))
                }
                ">>" => {
                    let arith_op = if is_unsigned_type(&l_ty) {
                        "shrui"
                    } else {
                        "shrsi"
                    };
                    block.push_op(ArithDialect::binary_int(
                        arith_op,
                        l,
                        r,
                        res.clone(),
                        l_ty.clone(),
                    ));
                    Ok((res, l_ty))
                }
                other => Err(MlirError::Lowering(format!(
                    "Unsupported binary operator in MLIR lowering: '{other}'"
                ))),
            }
        }
        WireExpr::Unary(op, inner) => {
            let (val, inner_ty) =
                lower_wire_expr_hinted(inner, block, scope, next_ssa_id, ctx, hint)?;
            let res = alloc_ssa(next_ssa_id);
            match op.as_str() {
                "-" => {
                    if inner_ty.is_float() {
                        let zero = alloc_ssa(next_ssa_id);
                        block.push_op(ArithDialect::constant_float(
                            zero.clone(),
                            0.0,
                            inner_ty.clone(),
                        ));
                        block.push_op(ArithDialect::subf(zero, val, res.clone(), inner_ty.clone()));
                    } else {
                        let zero = alloc_ssa(next_ssa_id);
                        block.push_op(ArithDialect::constant_int(zero.clone(), 0, inner_ty.clone()));
                        block.push_op(ArithDialect::subi(zero, val, res.clone(), inner_ty.clone()));
                    }
                    Ok((res, inner_ty))
                }
                "!" => {
                    let one = alloc_ssa(next_ssa_id);
                    block.push_op(ArithDialect::constant_bool(one.clone(), true));
                    block.push_op(ArithDialect::binary_int(
                        "xori",
                        val,
                        one,
                        res.clone(),
                        MlirType::Bool,
                    ));
                    Ok((res, MlirType::Bool))
                }
                "~" => {
                    let all_ones = alloc_ssa(next_ssa_id);
                    block.push_op(ArithDialect::constant_int(
                        all_ones.clone(),
                        -1,
                        inner_ty.clone(),
                    ));
                    block.push_op(ArithDialect::binary_int(
                        "xori",
                        val,
                        all_ones,
                        res.clone(),
                        inner_ty.clone(),
                    ));
                    Ok((res, inner_ty))
                }
                other => Err(MlirError::Lowering(format!(
                    "Unsupported unary operator in MLIR lowering: '{other}'"
                ))),
            }
        }
        WireExpr::Block(exprs) => {
            if exprs.is_empty() {
                let res = alloc_ssa(next_ssa_id);
                let op = MlirOp::new("arith", "constant")
                    .with_results(vec![(res.clone(), MlirType::Unit)])
                    .with_attributes(vec![(
                        "value".to_string(),
                        MlirAttr::String("unit".to_string()),
                    )]);
                block.push_op(op);
                return Ok((res, MlirType::Unit));
            }
            for stmt in &exprs[..exprs.len() - 1] {
                lower_wire_expr(stmt, block, scope, next_ssa_id, ctx)?;
            }
            lower_wire_expr_hinted(
                exprs.last().unwrap(),
                block,
                scope,
                next_ssa_id,
                ctx,
                hint,
            )
        }
        WireExpr::Ret(inner) => {
            let (val, ty) = lower_wire_expr_hinted(inner, block, scope, next_ssa_id, ctx, hint)?;
            if ty == MlirType::Unit {
                block.push_op(AxiomDialect::ret(None));
            } else {
                block.push_op(AxiomDialect::ret(Some(val.clone())));
            }
            Ok((val, ty))
        }
        WireExpr::FieldAccess(inner, field) => {
            let (val, recv_ty) = lower_wire_expr(inner, block, scope, next_ssa_id, ctx)?;
            let mut field_ty = MlirType::SI(64);
            let mut byte_offset = 8i64;
            let mut resolved = false;
            if let Some(struct_name) = resolve_struct_name(&recv_ty) {
                if let Some(fields) = ctx.type_defs.get(struct_name) {
                    if let Some((idx, (_, f_ty_str))) =
                        fields.iter().enumerate().find(|(_, (n, _))| n == field)
                    {
                        field_ty = parse_wire_type(f_ty_str, ctx.type_defs);
                        byte_offset = 8 + (idx as i64) * 8;
                        resolved = true;
                    }
                }
                if !resolved
                    && (struct_name == "Option" || struct_name.starts_with("Option__inst__"))
                {
                    let elem_ty_str = struct_name
                        .strip_prefix("Option__inst__")
                        .unwrap_or("u64");
                    if field == "__axiom_enum_tag" {
                        field_ty = MlirType::UI(64);
                        byte_offset = 8;
                    } else if field.starts_with("__variant__0__") {
                        field_ty = MlirType::UI(64);
                        byte_offset = 16;
                    } else if field.starts_with("__variant__1__") || field == "val" {
                        field_ty = parse_wire_type(elem_ty_str, ctx.type_defs);
                        byte_offset = 24;
                    }
                } else if !resolved
                    && (struct_name == "Result" || struct_name.starts_with("Result__inst__"))
                {
                    let (ok_str, err_str) = struct_name
                        .strip_prefix("Result__inst__")
                        .and_then(|rest| rest.split_once("__"))
                        .unwrap_or(("u64", "u64"));
                    if field == "__axiom_enum_tag" {
                        field_ty = MlirType::UI(64);
                        byte_offset = 8;
                    } else if field.starts_with("__variant__0__") || field == "val" {
                        field_ty = parse_wire_type(ok_str, ctx.type_defs);
                        byte_offset = 16;
                    } else if field.starts_with("__variant__1__") || field == "err" {
                        field_ty = parse_wire_type(err_str, ctx.type_defs);
                        byte_offset = 24;
                    }
                }
            }
            let res = alloc_ssa(next_ssa_id);
            let op = MlirOp::new("axiom", "load_field")
                .with_operands(vec![val])
                .with_results(vec![(res.clone(), field_ty.clone())])
                .with_attributes(vec![
                    ("field".to_string(), MlirAttr::String(field.clone())),
                    (
                        "byte_offset".to_string(),
                        MlirAttr::Int(byte_offset, MlirType::Index),
                    ),
                ]);
            block.push_op(op);
            Ok((res, field_ty))
        }
        WireExpr::DropReuse(idx) => {
            let index = *idx as usize;
            if index >= scope.len() {
                return Err(MlirError::Lowering(format!(
                    "DropReuse index {index} out of scope"
                )));
            }
            let pos = scope.len() - 1 - index;
            let ptr = match &scope[pos] {
                ScopeEntry::Imm(v, _) | ScopeEntry::MutSlot(v, _) => v.clone(),
            };
            let tok = alloc_ssa(next_ssa_id);
            block.push_op(AxiomDialect::drop_reuse(ptr, tok.clone()));
            scope[pos] = ScopeEntry::Imm(tok.clone(), MlirType::AxiomTok);
            Ok((tok, MlirType::AxiomTok))
        }
        WireExpr::Reuse(tok_idx, ctor, args) => {
            let index = *tok_idx as usize;
            if index >= scope.len() {
                return Err(MlirError::Lowering(format!(
                    "Reuse index {index} out of scope"
                )));
            }
            let tok = match &scope[scope.len() - 1 - index] {
                ScopeEntry::Imm(v, _) | ScopeEntry::MutSlot(v, _) => v.clone(),
            };
            let td_fields = ctx.type_defs.get(ctor);
            let mut fields = Vec::new();
            for (i, arg) in args.iter().enumerate() {
                let f_hint_ty = td_fields
                    .and_then(|fs| fs.get(i))
                    .map(|(_, f_ty_str)| parse_wire_type(f_ty_str, ctx.type_defs));
                let (f_val, _) =
                    lower_wire_expr_hinted(arg, block, scope, next_ssa_id, ctx, f_hint_ty.as_ref())?;
                fields.push(f_val);
            }
            let res = alloc_ssa(next_ssa_id);
            let res_ty = MlirType::AxiomPtr(Box::new(MlirType::Custom(ctor.clone())));
            block.push_op(AxiomDialect::reuse(
                tok,
                ctor,
                fields,
                res.clone(),
                res_ty.clone(),
            ));
            Ok((res, res_ty))
        }
        WireExpr::Dup(idx) => {
            let index = *idx as usize;
            if index >= scope.len() {
                return Err(MlirError::Lowering(format!("Dup index {index} out of scope")));
            }
            let (ptr, ty) = match &scope[scope.len() - 1 - index] {
                ScopeEntry::Imm(v, t) => (v.clone(), t.clone()),
                ScopeEntry::MutSlot(s, elem_t) => {
                    let loaded = alloc_ssa(next_ssa_id);
                    block.push_op(AxiomDialect::load_mut(
                        s.clone(),
                        loaded.clone(),
                        elem_t.clone(),
                    ));
                    (loaded, elem_t.clone())
                }
            };
            block.push_op(AxiomDialect::dup_typed(ptr.clone(), ty.clone()));
            Ok((ptr, ty))
        }
        WireExpr::Drop(idx) => {
            let index = *idx as usize;
            if index >= scope.len() {
                return Err(MlirError::Lowering(format!("Drop index {index} out of scope")));
            }
            let (ptr, ty) = match &scope[scope.len() - 1 - index] {
                ScopeEntry::Imm(v, t) => (v.clone(), t.clone()),
                ScopeEntry::MutSlot(s, elem_t) => {
                    let loaded = alloc_ssa(next_ssa_id);
                    block.push_op(AxiomDialect::load_mut(
                        s.clone(),
                        loaded.clone(),
                        elem_t.clone(),
                    ));
                    (loaded, elem_t.clone())
                }
            };
            block.push_op(AxiomDialect::drop_typed(ptr.clone(), ty.clone()));
            Ok((ptr, ty))
        }
        WireExpr::RegionScope(name, body) => {
            let reg_val = alloc_ssa(next_ssa_id);
            block.push_op(AxiomDialect::alloc_region(reg_val.clone()));
            let body_res = lower_wire_expr_hinted(body, block, scope, next_ssa_id, ctx, hint)?;
            block.push_op(AxiomDialect::dealloc_region(reg_val));
            let _ = name;
            Ok(body_res)
        }
        WireExpr::RegionAlloc(r_name, ctor, args) => {
            let td_fields = ctx.type_defs.get(ctor);
            let mut fields = Vec::new();
            for (i, arg) in args.iter().enumerate() {
                let f_hint_ty = td_fields
                    .and_then(|fs| fs.get(i))
                    .map(|(_, f_ty_str)| parse_wire_type(f_ty_str, ctx.type_defs));
                let (f_val, _) =
                    lower_wire_expr_hinted(arg, block, scope, next_ssa_id, ctx, f_hint_ty.as_ref())?;
                fields.push(f_val);
            }
            let res = alloc_ssa(next_ssa_id);
            let res_ty = MlirType::AxiomPtr(Box::new(MlirType::Custom(ctor.clone())));
            let op = MlirOp::new("axiom", "region_alloc")
                .with_operands(fields)
                .with_results(vec![(res.clone(), res_ty.clone())])
                .with_attributes(vec![
                    ("region".to_string(), MlirAttr::String(r_name.clone())),
                    ("ctor".to_string(), MlirAttr::String(ctor.clone())),
                ]);
            block.push_op(op);
            Ok((res, res_ty))
        }
        WireExpr::DialectOp {
            dialect,
            op,
            args,
            attrs,
        } => {
            if dialect == "core" && op == "theta" && args.len() >= 3 && attrs.is_empty() {
                let k = args.len() - 2;
                let mut init_vals = Vec::with_capacity(k);
                let mut state_tys = Vec::with_capacity(k);
                for (j, init_e) in args[..k].iter().enumerate() {
                    let init_hint = if j + 1 == k { hint } else { None };
                    let (v, t) =
                        lower_wire_expr_hinted(init_e, block, scope, next_ssa_id, ctx, init_hint)?;
                    init_vals.push(v);
                    state_tys.push(t);
                }

                let mut cond_args = Vec::with_capacity(k);
                let mut cond_carried = Vec::with_capacity(k);
                let mut cond_scope = scope.clone();
                for st_ty in &state_tys {
                    let arg_v = alloc_ssa(next_ssa_id);
                    cond_args.push((arg_v.clone(), st_ty.clone()));
                    cond_carried.push(arg_v.clone());
                    cond_scope.push(ScopeEntry::Imm(arg_v, st_ty.clone()));
                }
                let mut cond_block = MlirBlock::new("before").with_args(cond_args);
                let (cond_val, _) = lower_wire_expr_hinted(
                    &args[k],
                    &mut cond_block,
                    &mut cond_scope,
                    next_ssa_id,
                    ctx,
                    Some(&MlirType::Bool),
                )?;
                cond_block.push_op(AxiomDialect::condition(cond_val, cond_carried));
                let cond_region = MlirRegion::single_block(cond_block);

                let mut step_args = Vec::with_capacity(k);
                let mut step_arg_vals = Vec::with_capacity(k);
                let mut step_scope = scope.clone();
                for st_ty in &state_tys {
                    let arg_v = alloc_ssa(next_ssa_id);
                    step_args.push((arg_v.clone(), st_ty.clone()));
                    step_arg_vals.push(arg_v.clone());
                    step_scope.push(ScopeEntry::Imm(arg_v, st_ty.clone()));
                }
                let mut step_block = MlirBlock::new("after").with_args(step_args);
                let step_vals = match &args[k + 1] {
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
                        let mut vals = Vec::with_capacity(k);
                        for (j, t_expr) in tuple_args.iter().enumerate() {
                            let (sv, _) = lower_wire_expr_hinted(
                                t_expr,
                                &mut step_block,
                                &mut step_scope,
                                next_ssa_id,
                                ctx,
                                Some(&state_tys[j]),
                            )?;
                            vals.push(sv);
                        }
                        vals
                    }
                    other => {
                        let last_ty = &state_tys[k - 1];
                        let (sv, _) = lower_wire_expr_hinted(
                            other,
                            &mut step_block,
                            &mut step_scope,
                            next_ssa_id,
                            ctx,
                            Some(last_ty),
                        )?;
                        if k == 1 {
                            vec![sv]
                        } else {
                            let mut vals = step_arg_vals[..k - 1].to_vec();
                            vals.push(sv);
                            vals
                        }
                    }
                };
                step_block.push_op(AxiomDialect::yield_op(step_vals));
                let step_region = MlirRegion::single_block(step_block);

                let mut results = Vec::with_capacity(k);
                for st_ty in &state_tys {
                    let res_v = alloc_ssa(next_ssa_id);
                    results.push((res_v, st_ty.clone()));
                }
                let exit_res = results[k - 1].clone();
                block.push_op(AxiomDialect::theta(
                    init_vals,
                    results,
                    cond_region,
                    step_region,
                ));
                return Ok(exit_res);
            }

            let mut lowered_args = Vec::new();
            let mut mlir_attrs = Vec::new();
            if dialect == "core" {
                if let Some(ctor_name) = op.strip_prefix("ctor_") {
                    if let Some(td_fields) = ctx.type_defs.get(ctor_name) {
                        let named_attrs = !attrs.is_empty()
                            && attrs.len() == args.len()
                            && attrs.iter().all(|(k, _)| k == "field");
                        if named_attrs {
                            let mut by_name: HashMap<&str, MlirValue> =
                                HashMap::with_capacity(args.len());
                            for ((_, f_name), arg) in attrs.iter().zip(args.iter()) {
                                let f_hint = td_fields
                                    .iter()
                                    .find(|(n, _)| n == f_name)
                                    .map(|(_, f_ty_str)| parse_wire_type(f_ty_str, ctx.type_defs));
                                let (a_val, _) = lower_wire_expr_hinted(
                                    arg,
                                    block,
                                    scope,
                                    next_ssa_id,
                                    ctx,
                                    f_hint.as_ref(),
                                )?;
                                by_name.insert(f_name.as_str(), a_val);
                            }
                            for (f_name, f_ty_str) in td_fields {
                                if let Some(val) = by_name.remove(f_name.as_str()) {
                                    lowered_args.push(val);
                                } else {
                                    let f_ty = parse_wire_type(f_ty_str, ctx.type_defs);
                                    let zero_v = alloc_ssa(next_ssa_id);
                                    match f_ty {
                                        MlirType::F64 => {
                                            block.push_op(ArithDialect::constant_float(
                                                zero_v.clone(),
                                                0.0,
                                                MlirType::F64,
                                            ));
                                        }
                                        MlirType::F32 => {
                                            block.push_op(ArithDialect::constant_float(
                                                zero_v.clone(),
                                                0.0,
                                                MlirType::F32,
                                            ));
                                        }
                                        MlirType::Bool => {
                                            block.push_op(ArithDialect::constant_bool(
                                                zero_v.clone(),
                                                false,
                                            ));
                                        }
                                        _ => {
                                            block.push_op(ArithDialect::constant_int(
                                                zero_v.clone(),
                                                0,
                                                f_ty,
                                            ));
                                        }
                                    }
                                    lowered_args.push(zero_v);
                                }
                            }
                        } else {
                            for (i, arg) in args.iter().enumerate() {
                                let f_hint = td_fields
                                    .get(i)
                                    .map(|(_, f_ty_str)| parse_wire_type(f_ty_str, ctx.type_defs));
                                let (a_val, _) = lower_wire_expr_hinted(
                                    arg,
                                    block,
                                    scope,
                                    next_ssa_id,
                                    ctx,
                                    f_hint.as_ref(),
                                )?;
                                lowered_args.push(a_val);
                            }
                        }
                        let res = alloc_ssa(next_ssa_id);
                        let res_ty =
                            MlirType::AxiomPtr(Box::new(MlirType::Custom(ctor_name.to_string())));
                        let op_node = MlirOp::new(dialect, op)
                            .with_operands(lowered_args)
                            .with_results(vec![(res.clone(), res_ty.clone())]);
                        block.push_op(op_node);
                        return Ok((res, res_ty));
                    }
                }
            }
            for arg in args {
                let (a_val, _) = lower_wire_expr(arg, block, scope, next_ssa_id, ctx)?;
                lowered_args.push(a_val);
            }
            let res = alloc_ssa(next_ssa_id);
            for (k, v) in attrs {
                mlir_attrs.push((k.clone(), MlirAttr::String(v.clone())));
            }
            let res_ty = if let Some(ctor_name) = op.strip_prefix("ctor_") {
                MlirType::AxiomPtr(Box::new(MlirType::Custom(ctor_name.to_string())))
            } else {
                MlirType::SI(64)
            };
            let op_node = MlirOp::new(dialect, op)
                .with_operands(lowered_args)
                .with_results(vec![(res.clone(), res_ty.clone())])
                .with_attributes(mlir_attrs);
            block.push_op(op_node);
            Ok((res, res_ty))
        }
    }
}
