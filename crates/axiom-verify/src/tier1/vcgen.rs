#![forbid(unsafe_code)]

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

pub const STRUCT_TAG_PREFIX: &str = "__axiom_struct__";
pub const RECORD_TAG_PREFIX: &str = "__axiom_record__";
pub const SLICE_TAG_PREFIX: &str = "__axiom_slice__";
pub const VEC_TAG_PREFIX: &str = "__axiom_vec__";
pub const STR_TAG_PREFIX: &str = "__axiom_str__";
/// Bounded 512 KiB linear word-buffer capacity (`65,536` `u64` words).
pub const LINEAR_MEM_MAX_WORDS: u64 = 65_536;
/// Maximum verified element count per slice (`<= 33,554,432` so `len * elem_bytes` never overflows 64 bits).
pub const MAX_SLICE_ELEMENTS: u64 = 33_554_432;
/// Maximum verified element count per `Vec<T>` (`<= 33,554,432` elements).
pub const MAX_VEC_ELEMENTS: u64 = 33_554_432;
/// Maximum verified byte length per `Str` (`<= 16 MiB`).
pub const MAX_STR_BYTES: u64 = 16 * 1024 * 1024;
const THETA_UNROLL_BOUND: usize = 32;
const FP64_CONST_PREFIX: &str = "__fp64_const:";
const FP32_CONST_PREFIX: &str = "__fp32_const:";
const FP_IS_NAN_FN: &str = "__fp_is_nan";
const FP_IS_INF_FN: &str = "__fp_is_infinite";
const SMT_SSA_EQ_FN: &str = "__smt_ssa_eq";
const FP_ABS_FN: &str = "__fp_abs";
const FP_MIN_FN: &str = "__fp_min";
const FP_MAX_FN: &str = "__fp_max";
const FP_FLOOR_FN: &str = "__fp_floor";
const FP_FMA_FN: &str = "__fp_fma";
const FP_SQRT_FN: &str = "__fp_sqrt";
const FP_F64_TO_F32_FN: &str = "__fp_f64_to_f32";
const FP_F32_TO_F64_FN: &str = "__fp_f32_to_f64";
const FP_I64_TO_F64_FN: &str = "__fp_i64_to_f64";
const FP_I32_TO_F64_FN: &str = "__fp_i32_to_f64";
const FP_U32_TO_F64_FN: &str = "__fp_u32_to_f64";
const FP_U64_TO_F64_FN: &str = "__fp_u64_to_f64";
const FP_I64_TO_F32_FN: &str = "__fp_i64_to_f32";
const FP_I32_TO_F32_FN: &str = "__fp_i32_to_f32";
const FP_U32_TO_F32_FN: &str = "__fp_u32_to_f32";
const FP_U64_TO_F32_FN: &str = "__fp_u64_to_f32";
const FP_F32_TO_U32_SAT_FN: &str = "__fp_f32_to_u32_sat";
const FP_F32_TO_U64_SAT_FN: &str = "__fp_f32_to_u64_sat";
const FP_F32_TO_I64_SAT_FN: &str = "__fp_f32_to_i64_sat";
const FP_F64_TO_U32_SAT_FN: &str = "__fp_f64_to_u32_sat";
const FP_F64_TO_U64_SAT_FN: &str = "__fp_f64_to_u64_sat";
const FP_F64_TO_I64_SAT_FN: &str = "__fp_f64_to_i64_sat";
const BV_ZEXT_32_TO_64_FN: &str = "__bv_zext_32_to_64";
const BV_SEXT_32_TO_64_FN: &str = "__bv_sext_32_to_64";
const BV_TRUNC_64_TO_32_FN: &str = "__bv_trunc_64_to_32";
const BV_REINTERP_64_FN: &str = "__bv_reinterp_64";
const BV_ZEXT_8_TO_64_FN: &str = "__bv_zext_8_to_64";
const BV_TRUNC_64_TO_8_FN: &str = "__bv_trunc_64_to_8";
const FP64_STEP_ENV_FN: &str = "__fp64_step_env";
const FP32_STEP_ENV_FN: &str = "__fp32_step_env";

fn is_fp_builtin_func_name(name: &str) -> bool {
    matches!(
        name,
        FP_ABS_FN
            | FP_MIN_FN
            | FP_MAX_FN
            | FP_FLOOR_FN
            | FP_FMA_FN
            | FP_SQRT_FN
            | FP_F64_TO_F32_FN
            | FP_F32_TO_F64_FN
            | FP_I64_TO_F64_FN
            | FP_I32_TO_F64_FN
            | FP_U32_TO_F64_FN
            | FP_U64_TO_F64_FN
            | FP_I64_TO_F32_FN
            | FP_I32_TO_F32_FN
            | FP_U32_TO_F32_FN
            | FP_U64_TO_F32_FN
            | FP_F32_TO_U32_SAT_FN
            | FP_F32_TO_U64_SAT_FN
            | FP_F32_TO_I64_SAT_FN
            | FP_F64_TO_U32_SAT_FN
            | FP_F64_TO_U64_SAT_FN
            | FP_F64_TO_I64_SAT_FN
            | FP64_STEP_ENV_FN
            | FP32_STEP_ENV_FN
    )
}

fn strip_axiom_type_suffix(ty: &str) -> &str {
    ty.split('@').next().unwrap_or(ty).trim()
}

fn is_pure_wire_func(f: &WireFunc) -> bool {
    f.effects.is_empty() || f.effects.iter().any(|s| s.trim() == "pure")
}

/// SMT Sorts supported by Tier 1 Verification
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SmtSort {
    BitVec(u32),
    SignedBitVec(u32),
    Float32,
    Float64,
    ArrayBv(u32),
    ArraySignedBv(u32),
    ArrayFloat32,
    ArrayFloat64,
    ArrayBool,
    ArrayBv64,
    Int,
    Bool,
}

impl SmtSort {
    pub fn smt_name(&self) -> String {
        match self {
            Self::BitVec(w) | Self::SignedBitVec(w) => format!("(_ BitVec {w})"),
            Self::Float32 => "(_ FloatingPoint 8 24)".to_string(),
            Self::Float64 => "(_ FloatingPoint 11 53)".to_string(),
            Self::ArrayBv(w) | Self::ArraySignedBv(w) => {
                format!("(Array (_ BitVec 64) (_ BitVec {w}))")
            }
            Self::ArrayFloat32 => "(Array (_ BitVec 64) (_ FloatingPoint 8 24))".to_string(),
            Self::ArrayFloat64 => "(Array (_ BitVec 64) (_ FloatingPoint 11 53))".to_string(),
            Self::ArrayBool => "(Array (_ BitVec 64) Bool)".to_string(),
            Self::ArrayBv64 => "(Array (_ BitVec 64) (_ BitVec 64))".to_string(),
            Self::Int => "Int".to_string(),
            Self::Bool => "Bool".to_string(),
        }
    }

    pub fn bit_width(&self) -> Option<u32> {
        match self {
            Self::BitVec(w) | Self::SignedBitVec(w) => Some(*w),
            _ => None,
        }
    }

    pub fn is_signed_bv(&self) -> bool {
        matches!(self, Self::SignedBitVec(_))
    }

    #[inline]
    pub fn is_bv_sort(&self) -> bool {
        matches!(self, Self::BitVec(_) | Self::SignedBitVec(_))
    }

    #[inline]
    pub fn is_float(&self) -> bool {
        matches!(self, Self::Float32 | Self::Float64)
    }

    #[inline]
    pub fn is_array_sort(&self) -> bool {
        matches!(
            self,
            Self::ArrayBv(_)
                | Self::ArraySignedBv(_)
                | Self::ArrayFloat32
                | Self::ArrayFloat64
                | Self::ArrayBool
                | Self::ArrayBv64
        )
    }

    #[inline]
    pub fn is_float_array(&self) -> bool {
        matches!(self, Self::ArrayFloat32 | Self::ArrayFloat64)
    }

    pub fn array_elem_sort(&self) -> Option<SmtSort> {
        match self {
            Self::ArrayBv(w) => Some(SmtSort::BitVec(*w)),
            Self::ArraySignedBv(w) => Some(SmtSort::SignedBitVec(*w)),
            Self::ArrayFloat32 => Some(SmtSort::Float32),
            Self::ArrayFloat64 => Some(SmtSort::Float64),
            Self::ArrayBool => Some(SmtSort::Bool),
            Self::ArrayBv64 => Some(SmtSort::BitVec(64)),
            _ => None,
        }
    }
}

/// Parses a canonical `v5.0` slice parameter type (`"&[T]"` or `"&mut [T]"`),
/// returning `Some((is_mut, elem_ty, array_smt_sort))`.
pub fn parse_slice_param_type(ty: &str) -> Option<(bool, &str, SmtSort)> {
    let clean = strip_axiom_type_suffix(ty);
    let (is_mut, elem) = if let Some(inner) = clean
        .strip_prefix("&mut [")
        .and_then(|s| s.strip_suffix(']'))
    {
        (true, inner.trim())
    } else {
        let inner = clean.strip_prefix("&[").and_then(|s| s.strip_suffix(']'))?;
        (false, inner.trim())
    };
    let arr_sort = match elem {
        "u8" => SmtSort::ArrayBv(8),
        "u16" => SmtSort::ArrayBv(16),
        "u32" => SmtSort::ArrayBv(32),
        "u64" => SmtSort::ArrayBv64,
        "i8" => SmtSort::ArraySignedBv(8),
        "i16" => SmtSort::ArraySignedBv(16),
        "i32" => SmtSort::ArraySignedBv(32),
        "i64" => SmtSort::ArraySignedBv(64),
        "f32" => SmtSort::ArrayFloat32,
        "f64" => SmtSort::ArrayFloat64,
        "bool" => SmtSort::ArrayBool,
        _ => return None,
    };
    Some((is_mut, elem, arr_sort))
}

/// Maps an element type name to its SMT array sort for `Vec<T>`.
pub fn vec_elem_array_sort(elem_ty: &str) -> SmtSort {
    match elem_ty.trim() {
        "u8" => SmtSort::ArrayBv(8),
        "u16" => SmtSort::ArrayBv(16),
        "u32" => SmtSort::ArrayBv(32),
        "u64" | "usize" => SmtSort::ArrayBv64,
        "i8" => SmtSort::ArraySignedBv(8),
        "i16" => SmtSort::ArraySignedBv(16),
        "i32" => SmtSort::ArraySignedBv(32),
        "i64" | "isize" => SmtSort::ArraySignedBv(64),
        "f32" => SmtSort::ArrayFloat32,
        "f64" => SmtSort::ArrayFloat64,
        "bool" => SmtSort::ArrayBool,
        _ => SmtSort::ArrayBv64,
    }
}

/// Parses a canonical `v7.0` `Vec<T>` / `mut Vec<T>` parameter type, returning `Some((is_mut, elem_ty, arr_sort))`.
pub fn parse_vec_param_type(ty: &str) -> Option<(bool, String, SmtSort)> {
    let (is_mut, elem) = axiom_codec::v70::parse_vec_type(ty)?;
    let arr_sort = vec_elem_array_sort(&elem);
    Some((is_mut, elem, arr_sort))
}

/// Returns `true` when `ty` is a canonical `v7.0` `Str` type (with optional `mut`/`@ r`).
pub fn is_str_param_type(ty: &str) -> bool {
    axiom_codec::v70::is_str_type(ty)
}

/// Returns `true` when `ty` is a canonical `v7.0` `Cap<"...">` capability token type.
pub fn is_cap_param_type(ty: &str) -> bool {
    axiom_codec::v70::is_cap_type(ty)
}

/// Maps an AXIOM surface/wire type name to its exact SMT sort and whether it requires `QF_BV`.
pub fn parse_axiom_type_sort(ty: &str, prefer_bitvectors: bool) -> (SmtSort, bool) {
    match ty.trim() {
        "u8" => (SmtSort::BitVec(8), true),
        "u16" => (SmtSort::BitVec(16), true),
        "u32" => (SmtSort::BitVec(32), true),
        "u64" | "usize" => (SmtSort::BitVec(64), true),
        "i8" => {
            if prefer_bitvectors {
                (SmtSort::SignedBitVec(8), true)
            } else {
                (SmtSort::Int, false)
            }
        }
        "i16" => {
            if prefer_bitvectors {
                (SmtSort::SignedBitVec(16), true)
            } else {
                (SmtSort::Int, false)
            }
        }
        "i32" => {
            if prefer_bitvectors {
                (SmtSort::SignedBitVec(32), true)
            } else {
                (SmtSort::Int, false)
            }
        }
        "i64" | "isize" => {
            if prefer_bitvectors {
                (SmtSort::SignedBitVec(64), true)
            } else {
                (SmtSort::Int, false)
            }
        }
        "f32" => (SmtSort::Float32, true),
        "f64" => (SmtSort::Float64, true),
        "bool" => (SmtSort::Bool, false),
        "unit" => {
            if prefer_bitvectors {
                (SmtSort::BitVec(1), false)
            } else {
                (SmtSort::Int, false)
            }
        }
        _ => {
            if prefer_bitvectors {
                (SmtSort::SignedBitVec(64), true)
            } else {
                (SmtSort::Int, false)
            }
        }
    }
}

fn fp64_const_term(bits: u64) -> SymTerm {
    SymTerm::FuncApp(
        format!("{FP64_CONST_PREFIX}{bits:016x}"),
        Vec::new(),
        SmtSort::Float64,
    )
}

fn fp32_const_term(bits: u32) -> SymTerm {
    SymTerm::FuncApp(
        format!("{FP32_CONST_PREFIX}{bits:08x}"),
        Vec::new(),
        SmtSort::Float32,
    )
}

fn is_fp_const_func_name(name: &str) -> bool {
    name.starts_with(FP64_CONST_PREFIX) || name.starts_with(FP32_CONST_PREFIX)
}

fn fp_is_finite_formula_raw(term: SymTerm) -> SymFormula {
    let is_nan = SymFormula::Eq(
        SymTerm::FuncApp(FP_IS_NAN_FN.into(), vec![term.clone()], SmtSort::Bool),
        SymTerm::ConstBool(true),
    );
    let is_inf = SymFormula::Eq(
        SymTerm::FuncApp(FP_IS_INF_FN.into(), vec![term], SmtSort::Bool),
        SymTerm::ConstBool(true),
    );
    SymFormula::Not(Box::new(is_nan)).and(SymFormula::Not(Box::new(is_inf)))
}

fn round_f64_to_fp_sort(v: f64, fp_sort: SmtSort) -> Option<f64> {
    let r = if fp_sort == SmtSort::Float32 {
        (v as f32) as f64
    } else {
        v
    };
    r.is_finite().then_some(r)
}

/// Recognizes two-sided finite constant clamps `min(max(x, C1), C2)` and `max(min(x, C1), C2)`
/// (in any operand order of `min`/`max`) under IEEE 754-2008 `minNum`/`maxNum` semantics and
/// returns `(lo, hi, c_inner, c_outer)` where `[lo, hi]` is the exact guaranteed finite interval.
fn extract_constant_clamp_info(term: &SymTerm) -> Option<(f64, f64, f64, f64)> {
    let SymTerm::FuncApp(outer_fn, outer_args, fp_sort) = term else {
        return None;
    };
    if outer_args.len() != 2 || !matches!(outer_fn.as_str(), FP_MIN_FN | FP_MAX_FN) {
        return None;
    }
    let expected_inner = if outer_fn == FP_MIN_FN {
        FP_MAX_FN
    } else {
        FP_MIN_FN
    };
    let try_pair =
        |inner_cand: &SymTerm, const_cand: &SymTerm| -> Option<(f64, f64, f64, f64)> {
            let c_outer = round_f64_to_fp_sort(extract_const_f64_term(const_cand)?, *fp_sort)?;
            let SymTerm::FuncApp(inner_fn, inner_args, _) = inner_cand else {
                return None;
            };
            if inner_fn != expected_inner || inner_args.len() != 2 {
                return None;
            }
            let c0 = extract_const_f64_term(&inner_args[0])
                .and_then(|v| round_f64_to_fp_sort(v, *fp_sort));
            let c1 = extract_const_f64_term(&inner_args[1])
                .and_then(|v| round_f64_to_fp_sort(v, *fp_sort));
            let c_inner = match (c0, c1) {
                (Some(a), Some(b)) => {
                    if expected_inner == FP_MAX_FN {
                        a.max(b)
                    } else {
                        a.min(b)
                    }
                }
                (Some(a), None) | (None, Some(a)) => a,
                (None, None) => return None,
            };
            let (lo, hi) = if outer_fn == FP_MIN_FN {
                if c_inner <= c_outer {
                    (c_inner, c_outer)
                } else {
                    (c_outer, c_outer)
                }
            } else if c_outer <= c_inner {
                (c_outer, c_inner)
            } else {
                (c_outer, c_outer)
            };
            Some((lo, hi, c_inner, c_outer))
        };
    try_pair(&outer_args[0], &outer_args[1]).or_else(|| try_pair(&outer_args[1], &outer_args[0]))
}

/// Recognizes two-sided finite constant clamps `min(max(x, C1), C2)` and `max(min(x, C1), C2)`
/// (in any operand order of `min`/`max`) and returns the exact guaranteed finite interval `[lo, hi]`.
fn extract_constant_clamp_bounds(term: &SymTerm) -> Option<(f64, f64)> {
    extract_constant_clamp_info(term).map(|(lo, hi, _, _)| (lo, hi))
}

fn term_is_trivially_finite_fp(term: &SymTerm) -> bool {
    if extract_const_f64_term(term).is_some() || extract_constant_clamp_bounds(term).is_some() {
        return true;
    }
    match term {
        SymTerm::Neg(inner) => term_is_trivially_finite_fp(inner),
        SymTerm::Ite(_, t1, t2) => {
            term_is_trivially_finite_fp(t1) && term_is_trivially_finite_fp(t2)
        }
        SymTerm::FuncApp(name, args, _) => match name.as_str() {
            FP_ABS_FN | FP_FLOOR_FN | FP_F32_TO_F64_FN if args.len() == 1 => {
                term_is_trivially_finite_fp(&args[0])
            }
            FP_I64_TO_F64_FN
            | FP_I32_TO_F64_FN
            | FP_U32_TO_F64_FN
            | FP_U64_TO_F64_FN
            | FP_I64_TO_F32_FN
            | FP_I32_TO_F32_FN
            | FP_U32_TO_F32_FN
            | FP_U64_TO_F32_FN
                if args.len() == 1 =>
            {
                true
            }
            _ => false,
        },
        _ => false,
    }
}

fn fp_is_finite_formula(term: SymTerm) -> SymFormula {
    if term_is_trivially_finite_fp(&term) {
        return SymFormula::True;
    }
    fp_is_finite_formula_raw(term)
}

fn smt_ssa_eq_formula(lhs: SymTerm, rhs: SymTerm) -> SymFormula {
    SymFormula::Eq(
        SymTerm::FuncApp(SMT_SSA_EQ_FN.into(), vec![lhs, rhs], SmtSort::Bool),
        SymTerm::ConstBool(true),
    )
}

fn expr_uses_float_ops(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::ConstF64(_) => true,
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => expr_uses_float_ops(l) || expr_uses_float_ops(r),
        WireExpr::Let(v, b) | WireExpr::LetMut(v, b) | WireExpr::AssignMut(_, v, b) => {
            expr_uses_float_ops(v) || expr_uses_float_ops(b)
        }
        WireExpr::Gamma(c, t, e) => {
            expr_uses_float_ops(c) || expr_uses_float_ops(t) || expr_uses_float_ops(e)
        }
        WireExpr::Unary(_, e)
        | WireExpr::Ret(e)
        | WireExpr::RegionScope(_, e)
        | WireExpr::FieldAccess(e, _) => expr_uses_float_ops(e),
        WireExpr::Call(callee, args) => {
            (crate::tier0::effect::is_v40_pure_intrinsic(callee)
                && !crate::tier0::effect::is_v40_pure_int_cast_intrinsic(callee))
                || callee.ends_with("_f64")
                || callee.ends_with("_f32")
                || args.iter().any(expr_uses_float_ops)
        }
        WireExpr::DialectOp { args, .. }
        | WireExpr::Reuse(_, _, args)
        | WireExpr::RegionAlloc(_, _, args) => args.iter().any(expr_uses_float_ops),
        WireExpr::Block(stmts) => stmts.iter().any(expr_uses_float_ops),
        _ => false,
    }
}

fn is_machine_numeric_type(ty: &str) -> bool {
    parse_slice_param_type(ty).is_some()
        || matches!(
            ty.trim(),
            "u8" | "u16"
                | "u32"
                | "u64"
                | "usize"
                | "i8"
                | "i16"
                | "i32"
                | "i64"
                | "isize"
                | "f32"
                | "f64"
        )
}

fn expr_uses_bv_ops(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::ConstU64(_) | WireExpr::ConstF64(_) => true,
        WireExpr::Binary(op, l, r) => {
            matches!(op.as_str(), "&" | "|" | "^" | "<<" | ">>")
                || expr_uses_bv_ops(l)
                || expr_uses_bv_ops(r)
        }
        WireExpr::Unary(op, e) => op == "~" || expr_uses_bv_ops(e),
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r) => expr_uses_bv_ops(l) || expr_uses_bv_ops(r),
        WireExpr::Let(v, b) | WireExpr::LetMut(v, b) | WireExpr::AssignMut(_, v, b) => {
            expr_uses_bv_ops(v) || expr_uses_bv_ops(b)
        }
        WireExpr::Gamma(c, t, e) => {
            expr_uses_bv_ops(c) || expr_uses_bv_ops(t) || expr_uses_bv_ops(e)
        }
        WireExpr::Ret(e) | WireExpr::RegionScope(_, e) | WireExpr::FieldAccess(e, _) => {
            expr_uses_bv_ops(e)
        }
        WireExpr::Call(callee, args) => {
            callee == "mem_load_u64"
                || callee == "mem_store_u64"
                || crate::tier0::effect::is_v40_pure_intrinsic(callee)
                || crate::tier0::effect::is_v40_mem_intrinsic(callee)
                || crate::tier0::effect::is_v50_pure_slice_intrinsic(callee)
                || crate::tier0::effect::is_v50_mem_slice_intrinsic(callee)
                || args.iter().any(expr_uses_bv_ops)
        }
        WireExpr::DialectOp { args, .. }
        | WireExpr::Reuse(_, _, args)
        | WireExpr::RegionAlloc(_, _, args) => args.iter().any(expr_uses_bv_ops),
        WireExpr::Block(stmts) => stmts.iter().any(expr_uses_bv_ops),
        _ => false,
    }
}

/// Returns `true` when `expr` invokes v5.0 multi-slice operations (`slice_len`, `slice_get_*`, `slice_set_*`).
pub fn expr_uses_v50_slices(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::Call(callee, args) => {
            crate::tier0::effect::is_v50_pure_slice_intrinsic(callee)
                || crate::tier0::effect::is_v50_mem_slice_intrinsic(callee)
                || args.iter().any(expr_uses_v50_slices)
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r)
        | WireExpr::Let(l, r)
        | WireExpr::LetMut(l, r)
        | WireExpr::AssignMut(_, l, r) => expr_uses_v50_slices(l) || expr_uses_v50_slices(r),
        WireExpr::Gamma(c, t, e) => {
            expr_uses_v50_slices(c) || expr_uses_v50_slices(t) || expr_uses_v50_slices(e)
        }
        WireExpr::Unary(_, e)
        | WireExpr::Ret(e)
        | WireExpr::RegionScope(_, e)
        | WireExpr::FieldAccess(e, _) => expr_uses_v50_slices(e),
        WireExpr::DialectOp { args, .. }
        | WireExpr::Reuse(_, _, args)
        | WireExpr::RegionAlloc(_, _, args)
        | WireExpr::Block(args) => args.iter().any(expr_uses_v50_slices),
        _ => false,
    }
}

/// Returns `true` when `expr` invokes any `v7.0` `Vec<T>`, `Str`, or WASI 0.2 intrinsic or string literal.
pub fn expr_uses_v70_collections(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::StringLit(_) => true,
        WireExpr::Call(callee, args) => {
            axiom_codec::v70::is_v70_intrinsic(callee)
                || args.iter().any(expr_uses_v70_collections)
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r)
        | WireExpr::Let(l, r)
        | WireExpr::LetMut(l, r)
        | WireExpr::AssignMut(_, l, r) => {
            expr_uses_v70_collections(l) || expr_uses_v70_collections(r)
        }
        WireExpr::Gamma(c, t, e) => {
            expr_uses_v70_collections(c)
                || expr_uses_v70_collections(t)
                || expr_uses_v70_collections(e)
        }
        WireExpr::Unary(_, e)
        | WireExpr::Ret(e)
        | WireExpr::RegionScope(_, e)
        | WireExpr::FieldAccess(e, _) => expr_uses_v70_collections(e),
        WireExpr::DialectOp { args, .. }
        | WireExpr::Reuse(_, _, args)
        | WireExpr::RegionAlloc(_, _, args)
        | WireExpr::Block(args) => args.iter().any(expr_uses_v70_collections),
        _ => false,
    }
}

/// Returns `true` when `func` declares `Vec<T>`/`Str`/`Cap<"...">` types or invokes `v7.0` intrinsics.
pub fn func_uses_v70_collections(func: &WireFunc) -> bool {
    func.params.iter().any(|p| axiom_codec::v70::type_uses_v70_features(p))
        || axiom_codec::v70::type_uses_v70_features(&func.ret_type)
        || func.requires.iter().any(expr_uses_v70_collections)
        || func.ensures.iter().any(expr_uses_v70_collections)
        || (!crate::is_extern_import_func(func) && expr_uses_v70_collections(&func.body))
}

/// Returns `true` when `func` declares slice parameters or calls `slice_*` intrinsics.
pub fn func_uses_v50_slices(func: &WireFunc) -> bool {
    func.params.iter().any(|p| parse_slice_param_type(p).is_some())
        || func.requires.iter().any(expr_uses_v50_slices)
        || func.ensures.iter().any(expr_uses_v50_slices)
        || (!crate::is_extern_import_func(func) && expr_uses_v50_slices(&func.body))
}

/// Returns `true` when `expr` invokes typed linear-memory operations (`mem_load_*` / `mem_store_*`).
pub fn expr_uses_linear_mem(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::Call(callee, args) => {
            callee == "mem_load_u64"
                || callee == "mem_store_u64"
                || crate::tier0::effect::is_v40_mem_intrinsic(callee)
                || args.iter().any(expr_uses_linear_mem)
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => expr_uses_linear_mem(l) || expr_uses_linear_mem(r),
        WireExpr::Let(v, b) | WireExpr::LetMut(v, b) | WireExpr::AssignMut(_, v, b) => {
            expr_uses_linear_mem(v) || expr_uses_linear_mem(b)
        }
        WireExpr::Gamma(c, t, e) => {
            expr_uses_linear_mem(c) || expr_uses_linear_mem(t) || expr_uses_linear_mem(e)
        }
        WireExpr::Unary(_, e)
        | WireExpr::Ret(e)
        | WireExpr::RegionScope(_, e)
        | WireExpr::FieldAccess(e, _) => expr_uses_linear_mem(e),
        WireExpr::DialectOp { args, .. }
        | WireExpr::Reuse(_, _, args)
        | WireExpr::RegionAlloc(_, _, args) => args.iter().any(expr_uses_linear_mem),
        WireExpr::Block(stmts) => stmts.iter().any(expr_uses_linear_mem),
        _ => false,
    }
}

/// Returns `true` when `func` references `mem_load_u64` or `mem_store_u64` in contracts or body.
pub fn func_uses_linear_mem(func: &WireFunc) -> bool {
    func.requires.iter().any(expr_uses_linear_mem)
        || func.ensures.iter().any(expr_uses_linear_mem)
        || (!crate::is_extern_import_func(func) && expr_uses_linear_mem(&func.body))
}

/// Returns `true` when `func` declares finite machine numeric types or bitvector operations.
pub fn func_uses_machine_integers(func: &WireFunc) -> bool {
    func.params.iter().any(|p| is_machine_numeric_type(p))
        || is_machine_numeric_type(&func.ret_type)
        || func.requires.iter().any(expr_uses_bv_ops)
        || func.ensures.iter().any(expr_uses_bv_ops)
        || expr_uses_bv_ops(&func.body)
}

/// SMT Logics supported by Z3 solver driver
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SmtLogic {
    QfBv,
    QfUfbv,
    QfAufbv,
    QfLia,
    QfNia,
    All,
}

impl SmtLogic {
    pub fn smt_name(&self) -> &'static str {
        match self {
            Self::QfBv => "QF_BV",
            Self::QfUfbv => "QF_UFBV",
            Self::QfAufbv => "QF_AUFBV",
            Self::QfLia => "QF_LIA",
            Self::QfNia => "QF_NIA",
            Self::All => "ALL",
        }
    }

    #[inline]
    pub fn is_bv(self) -> bool {
        matches!(self, Self::QfBv | Self::QfUfbv | Self::QfAufbv)
    }
}

/// Errors occurring during Verification Condition Generation
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VcError {
    UnsupportedExpr { expr_kind: String, reason: String },
    UnboundVariable { name: String },
    SortMismatch { expected: String, found: String },
    MissingType { var: String },
    InvalidContract { clause: String, reason: String },
    MissingLoopInvariant { loop_name: Option<String> },
    SubstitutionFailure { target: String, reason: String },
    RecursionDepthExceeded { max_depth: usize },
}

impl std::fmt::Display for VcError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::UnsupportedExpr { expr_kind, reason } => {
                write!(
                    f,
                    "VCgen error: unsupported expression '{expr_kind}': {reason}"
                )
            }
            Self::UnboundVariable { name } => write!(f, "VCgen error: unbound variable '{name}'"),
            Self::SortMismatch { expected, found } => {
                write!(f, "VCgen sort mismatch: expected {expected}, found {found}")
            }
            Self::MissingType { var } => write!(f, "VCgen error: missing type for '{var}'"),
            Self::InvalidContract { clause, reason } => {
                write!(f, "VCgen invalid contract clause '{clause}': {reason}")
            }
            Self::MissingLoopInvariant { loop_name } => {
                write!(
                    f,
                    "VCgen error: loop '{loop_name:?}' requires an invariant for Tier 1"
                )
            }
            Self::SubstitutionFailure { target, reason } => {
                write!(f, "VCgen substitution failed for '{target}': {reason}")
            }
            Self::RecursionDepthExceeded { max_depth } => {
                write!(f, "VCgen recursion limit ({max_depth}) exceeded")
            }
        }
    }
}

impl std::error::Error for VcError {}

/// Symbolic Terms evaluating to values
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SymTerm {
    Var(String, SmtSort),
    ConstInt(i64),
    ConstBv(u64, u32),
    SignedConstBv(u64, u32),
    ConstBool(bool),
    Add(Box<SymTerm>, Box<SymTerm>),
    Sub(Box<SymTerm>, Box<SymTerm>),
    Mul(Box<SymTerm>, Box<SymTerm>),
    Div(Box<SymTerm>, Box<SymTerm>),
    Mod(Box<SymTerm>, Box<SymTerm>),
    Neg(Box<SymTerm>),
    BitAnd(Box<SymTerm>, Box<SymTerm>),
    BitOr(Box<SymTerm>, Box<SymTerm>),
    BitXor(Box<SymTerm>, Box<SymTerm>),
    BitNot(Box<SymTerm>),
    Shl(Box<SymTerm>, Box<SymTerm>),
    Shr(Box<SymTerm>, Box<SymTerm>),
    Ite(Box<SymFormula>, Box<SymTerm>, Box<SymTerm>),
    FuncApp(String, Vec<SymTerm>, SmtSort),
}

impl SymTerm {
    pub fn substitute(&self, target: &str, replacement: &SymTerm) -> SymTerm {
        match self {
            Self::Var(name, _) if name == target => replacement.clone(),
            Self::Var(_, _)
            | Self::ConstInt(_)
            | Self::ConstBv(_, _)
            | Self::SignedConstBv(_, _)
            | Self::ConstBool(_) => self.clone(),
            Self::Add(l, r) => Self::Add(
                Box::new(l.substitute(target, replacement)),
                Box::new(r.substitute(target, replacement)),
            ),
            Self::Sub(l, r) => Self::Sub(
                Box::new(l.substitute(target, replacement)),
                Box::new(r.substitute(target, replacement)),
            ),
            Self::Mul(l, r) => Self::Mul(
                Box::new(l.substitute(target, replacement)),
                Box::new(r.substitute(target, replacement)),
            ),
            Self::Div(l, r) => Self::Div(
                Box::new(l.substitute(target, replacement)),
                Box::new(r.substitute(target, replacement)),
            ),
            Self::Mod(l, r) => Self::Mod(
                Box::new(l.substitute(target, replacement)),
                Box::new(r.substitute(target, replacement)),
            ),
            Self::Neg(e) => Self::Neg(Box::new(e.substitute(target, replacement))),
            Self::BitAnd(l, r) => Self::BitAnd(
                Box::new(l.substitute(target, replacement)),
                Box::new(r.substitute(target, replacement)),
            ),
            Self::BitOr(l, r) => Self::BitOr(
                Box::new(l.substitute(target, replacement)),
                Box::new(r.substitute(target, replacement)),
            ),
            Self::BitXor(l, r) => Self::BitXor(
                Box::new(l.substitute(target, replacement)),
                Box::new(r.substitute(target, replacement)),
            ),
            Self::BitNot(e) => Self::BitNot(Box::new(e.substitute(target, replacement))),
            Self::Shl(l, r) => Self::Shl(
                Box::new(l.substitute(target, replacement)),
                Box::new(r.substitute(target, replacement)),
            ),
            Self::Shr(l, r) => Self::Shr(
                Box::new(l.substitute(target, replacement)),
                Box::new(r.substitute(target, replacement)),
            ),
            Self::Ite(c, t, e) => Self::Ite(
                Box::new(c.substitute(target, replacement)),
                Box::new(t.substitute(target, replacement)),
                Box::new(e.substitute(target, replacement)),
            ),
            Self::FuncApp(name, args, ret_sort) => Self::FuncApp(
                name.clone(),
                args.iter()
                    .map(|a| a.substitute(target, replacement))
                    .collect(),
                *ret_sort,
            ),
        }
    }
}

/// Symbolic Boolean Formulas
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum SymFormula {
    True,
    False,
    Eq(SymTerm, SymTerm),
    Neq(SymTerm, SymTerm),
    Lt(SymTerm, SymTerm),
    Le(SymTerm, SymTerm),
    Gt(SymTerm, SymTerm),
    Ge(SymTerm, SymTerm),
    Not(Box<SymFormula>),
    And(Vec<SymFormula>),
    Or(Vec<SymFormula>),
    Implies(Box<SymFormula>, Box<SymFormula>),
}

fn clamp_cmp_always_true(op: char, nl: &SymTerm, nr: &SymTerm) -> bool {
    if let Some((c_lo, c_hi)) = extract_constant_clamp_bounds(nl) {
        let fp_sort = infer_term_sort(nl)
            .filter(SmtSort::is_float)
            .unwrap_or(SmtSort::Float64);
        if let Some(k) = extract_const_f64_term(nr).and_then(|v| round_f64_to_fp_sort(v, fp_sort)) {
            return match op {
                '<' => c_hi < k,
                'L' => c_hi <= k,
                '>' => c_lo > k,
                'G' => c_lo >= k,
                _ => false,
            };
        }
    } else if let Some((c_lo, c_hi)) = extract_constant_clamp_bounds(nr) {
        let fp_sort = infer_term_sort(nr)
            .filter(SmtSort::is_float)
            .unwrap_or(SmtSort::Float64);
        if let Some(k) = extract_const_f64_term(nl).and_then(|v| round_f64_to_fp_sort(v, fp_sort)) {
            return match op {
                '<' => k < c_lo,
                'L' => k <= c_lo,
                '>' => k > c_hi,
                'G' => k >= c_hi,
                _ => false,
            };
        }
    }
    false
}

fn extract_wire_finite_fp_const(expr: &WireExpr, fp_sort: SmtSort) -> Option<f64> {
    let raw = match expr {
        WireExpr::ConstF64(bits) => f64::from_bits(*bits),
        WireExpr::ConstU64(n) => *n as f64,
        WireExpr::ConstI64(n) => *n as f64,
        WireExpr::Unary(op, inner) if op == "-" => {
            return extract_wire_finite_fp_const(inner, fp_sort).map(|v| -v);
        }
        _ => return None,
    };
    round_f64_to_fp_sort(raw, fp_sort)
}

impl SymFormula {
    pub fn substitute(&self, target: &str, replacement: &SymTerm) -> SymFormula {
        match self {
            Self::True => Self::True,
            Self::False => Self::False,
            Self::Eq(l, r) => {
                let nl = l.substitute(target, replacement);
                let nr = r.substitute(target, replacement);
                if let (SymTerm::FuncApp(name, args, _), SymTerm::ConstBool(true)) = (&nl, &nr) {
                    if (name == FP_IS_NAN_FN || name == FP_IS_INF_FN)
                        && args.len() == 1
                        && term_is_trivially_finite_fp(&args[0])
                    {
                        return Self::False;
                    }
                }
                Self::Eq(nl, nr)
            }
            Self::Neq(l, r) => Self::Neq(
                l.substitute(target, replacement),
                r.substitute(target, replacement),
            ),
            Self::Lt(l, r) => {
                let nl = l.substitute(target, replacement);
                let nr = r.substitute(target, replacement);
                if (&nl != l || &nr != r) && clamp_cmp_always_true('<', &nl, &nr) {
                    return Self::True;
                }
                Self::Lt(nl, nr)
            }
            Self::Le(l, r) => {
                let nl = l.substitute(target, replacement);
                let nr = r.substitute(target, replacement);
                if (&nl != l || &nr != r) && clamp_cmp_always_true('L', &nl, &nr) {
                    return Self::True;
                }
                Self::Le(nl, nr)
            }
            Self::Gt(l, r) => {
                let nl = l.substitute(target, replacement);
                let nr = r.substitute(target, replacement);
                if (&nl != l || &nr != r) && clamp_cmp_always_true('>', &nl, &nr) {
                    return Self::True;
                }
                Self::Gt(nl, nr)
            }
            Self::Ge(l, r) => {
                let nl = l.substitute(target, replacement);
                let nr = r.substitute(target, replacement);
                if (&nl != l || &nr != r) && clamp_cmp_always_true('G', &nl, &nr) {
                    return Self::True;
                }
                Self::Ge(nl, nr)
            }
            Self::Not(f) => match f.substitute(target, replacement) {
                Self::True => Self::False,
                Self::False => Self::True,
                other => Self::Not(Box::new(other)),
            },
            Self::And(clauses) => {
                let mut acc = Self::True;
                for c in clauses {
                    acc = acc.and(c.substitute(target, replacement));
                }
                acc
            }
            Self::Or(clauses) => {
                let mut acc = Self::False;
                for c in clauses {
                    acc = acc.or(c.substitute(target, replacement));
                }
                acc
            }
            Self::Implies(p, q) => p
                .substitute(target, replacement)
                .implies(q.substitute(target, replacement)),
        }
    }

    pub fn and(self, other: SymFormula) -> SymFormula {
        match (self, other) {
            (Self::False, _) | (_, Self::False) => Self::False,
            (Self::True, f) | (f, Self::True) => f,
            (Self::And(mut a), Self::And(b)) => {
                a.extend(b);
                Self::And(a)
            }
            (Self::And(mut a), f) => {
                a.push(f);
                Self::And(a)
            }
            (f, Self::And(mut a)) => {
                a.insert(0, f);
                Self::And(a)
            }
            (a, b) => Self::And(vec![a, b]),
        }
    }

    pub fn or(self, other: SymFormula) -> SymFormula {
        match (self, other) {
            (Self::True, _) | (_, Self::True) => Self::True,
            (Self::False, f) | (f, Self::False) => f,
            (Self::Or(mut a), Self::Or(b)) => {
                a.extend(b);
                Self::Or(a)
            }
            (Self::Or(mut a), f) => {
                a.push(f);
                Self::Or(a)
            }
            (f, Self::Or(mut a)) => {
                a.insert(0, f);
                Self::Or(a)
            }
            (a, b) => Self::Or(vec![a, b]),
        }
    }

    pub fn implies(self, other: SymFormula) -> SymFormula {
        match (self, other) {
            (Self::False, _) | (_, Self::True) => Self::True,
            (Self::True, q) => q,
            (p, Self::False) => Self::Not(Box::new(p)),
            (p, q) => Self::Implies(Box::new(p), Box::new(q)),
        }
    }
}

/// Complete Verification Condition Obligation ready for SMT querying
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct VerificationCondition {
    pub func_name: String,
    pub obligation_name: String,
    pub clause_index: usize,
    pub clause_description: String,
    pub logic: SmtLogic,
    pub declarations: Vec<(String, SmtSort)>,
    pub formula: SymFormula,
    pub smt_lib2: String,
    pub blake3_digest: [u8; 32],
}

impl VerificationCondition {
    pub fn negated_formula_smt2(&self) -> String {
        self.smt_lib2.clone()
    }
}

pub trait VCGen {
    fn generate_vcs(&self, func: &WireFunc) -> Result<Vec<VerificationCondition>, VcError>;
}

const MAX_VC_DEPTH: usize = 256;

pub struct DijkstraWpEngine {
    pub prefer_bitvectors: bool,
    pub callee_sigs: BTreeMap<String, WireFunc>,
    pub type_defs: BTreeMap<String, Vec<(String, String)>>,
    pub(crate) ret_struct_term: Option<SymTerm>,
    pub(crate) ret_struct_type: Option<String>,
    pub(crate) slice_post_slots: Vec<(usize, String)>,
    pub(crate) mut_slice_param_indices: BTreeSet<usize>,
    pub(crate) vec_post_slots: Vec<(usize, String, String, String)>,
    pub(crate) mut_vec_param_indices: BTreeSet<usize>,
}

impl Default for DijkstraWpEngine {
    fn default() -> Self {
        Self::new(false)
    }
}

impl DijkstraWpEngine {
    pub fn new(prefer_bitvectors: bool) -> Self {
        Self {
            prefer_bitvectors,
            callee_sigs: BTreeMap::new(),
            type_defs: BTreeMap::new(),
            ret_struct_term: None,
            ret_struct_type: None,
            slice_post_slots: Vec::new(),
            mut_slice_param_indices: BTreeSet::new(),
            vec_post_slots: Vec::new(),
            mut_vec_param_indices: BTreeSet::new(),
        }
    }

    /// Constructs a `DijkstraWpEngine` using exact finite bitvector sorts whenever `func` uses machine integers.
    pub fn for_func(func: &WireFunc) -> Self {
        let mut engine = Self::new(
            func_uses_machine_integers(func) || func_uses_v70_collections(func),
        );
        for (k, p_ty) in func.params.iter().enumerate() {
            if matches!(parse_slice_param_type(p_ty), Some((true, _, _))) {
                engine.mut_slice_param_indices.insert(k);
            }
            if matches!(parse_vec_param_type(p_ty), Some((true, _, _))) {
                engine.mut_vec_param_indices.insert(k);
            }
        }
        if is_pure_wire_func(func) {
            engine.callee_sigs.insert(func.name.clone(), func.clone());
        }
        engine
    }

    /// Constructs a `DijkstraWpEngine` populated with intra-module `TypeDef`s and callee contracts.
    pub fn for_func_in_module(func: &WireFunc, module: &WireModule) -> Self {
        let mut engine = Self::for_func(func).with_module_callees(module);
        if !engine.prefer_bitvectors {
            let td_uses_bv = engine.type_defs.values().any(|fields| {
                fields.iter().any(|(_, fty)| is_machine_numeric_type(fty))
            });
            if td_uses_bv {
                engine.prefer_bitvectors = true;
            }
        }
        engine
    }

    /// Registers all function signatures, contracts, and `TypeDef` layouts from `module`.
    pub fn with_module_callees(mut self, module: &WireModule) -> Self {
        for decl in &module.decls {
            match decl {
                WireDecl::Func(f) => {
                    self.callee_sigs.insert(f.name.clone(), f.clone());
                }
                WireDecl::TypeDef { name, fields } => {
                    self.type_defs.insert(name.clone(), fields.clone());
                }
                _ => {}
            }
        }
        self
    }

    pub(crate) fn build_var_term_for_type(
        &self,
        prefix: &str,
        ty: &str,
        uses_bv: bool,
        declarations: &mut Vec<(String, SmtSort)>,
        emit_decl: bool,
    ) -> SymTerm {
        let base_ty = strip_axiom_type_suffix(ty);
        if let Some(td_fields) = self.type_defs.get(base_ty) {
            let mut field_terms = Vec::with_capacity(td_fields.len());
            for (fname, fty) in td_fields {
                let sub_prefix = format!("{prefix}__{fname}");
                field_terms.push(self.build_var_term_for_type(
                    &sub_prefix,
                    fty,
                    uses_bv,
                    declarations,
                    emit_decl,
                ));
            }
            let tag_sort = if uses_bv {
                SmtSort::SignedBitVec(64)
            } else {
                SmtSort::Int
            };
            SymTerm::FuncApp(format!("{STRUCT_TAG_PREFIX}{base_ty}"), field_terms, tag_sort)
        } else if let Some((_is_mut, elem_ty, arr_sort)) = parse_slice_param_type(base_ty) {
            let arr_name = format!("arr__field_{prefix}");
            let len_name = format!("len__param_field_{prefix}");
            if emit_decl {
                declarations.push((arr_name.clone(), arr_sort));
                declarations.push((len_name.clone(), SmtSort::BitVec(64)));
            }
            SymTerm::FuncApp(
                format!("{SLICE_TAG_PREFIX}{elem_ty}"),
                vec![
                    SymTerm::Var(arr_name, arr_sort),
                    SymTerm::Var(len_name, SmtSort::BitVec(64)),
                ],
                SmtSort::BitVec(64),
            )
        } else if let Some((_is_mut, elem_ty, arr_sort)) = parse_vec_param_type(ty) {
            let arr_name = format!("vec_arr__field_{prefix}");
            let len_name = format!("vec_len__field_{prefix}");
            let cap_name = format!("vec_cap__field_{prefix}");
            if emit_decl {
                declarations.push((arr_name.clone(), arr_sort));
                declarations.push((len_name.clone(), SmtSort::BitVec(64)));
                declarations.push((cap_name.clone(), SmtSort::BitVec(64)));
            }
            SymTerm::FuncApp(
                format!("{VEC_TAG_PREFIX}{elem_ty}"),
                vec![
                    SymTerm::Var(arr_name, arr_sort),
                    SymTerm::Var(len_name, SmtSort::BitVec(64)),
                    SymTerm::Var(cap_name, SmtSort::BitVec(64)),
                ],
                SmtSort::BitVec(64),
            )
        } else if is_str_param_type(ty) {
            let bytes_name = format!("str_bytes__field_{prefix}");
            let len_name = format!("str_len__field_{prefix}");
            let valid_name = format!("str_valid__field_{prefix}");
            if emit_decl {
                declarations.push((bytes_name.clone(), SmtSort::ArrayBv(8)));
                declarations.push((len_name.clone(), SmtSort::BitVec(64)));
                declarations.push((valid_name.clone(), SmtSort::Bool));
            }
            SymTerm::FuncApp(
                format!("{STR_TAG_PREFIX}{prefix}"),
                vec![
                    SymTerm::Var(bytes_name, SmtSort::ArrayBv(8)),
                    SymTerm::Var(len_name, SmtSort::BitVec(64)),
                    SymTerm::Var(valid_name, SmtSort::Bool),
                ],
                SmtSort::BitVec(64),
            )
        } else if is_cap_param_type(ty) {
            if emit_decl {
                declarations.push((prefix.to_string(), SmtSort::BitVec(64)));
            }
            SymTerm::Var(prefix.to_string(), SmtSort::BitVec(64))
        } else {
            let (sort, _) = parse_axiom_type_sort(base_ty, uses_bv);
            if emit_decl {
                declarations.push((prefix.to_string(), sort));
            }
            SymTerm::Var(prefix.to_string(), sort)
        }
    }

    fn is_composite_term(term: &SymTerm) -> bool {
        match term {
            SymTerm::FuncApp(tag, _, _) => {
                tag.starts_with(STRUCT_TAG_PREFIX)
                    || tag.starts_with(RECORD_TAG_PREFIX)
                    || tag.starts_with(SLICE_TAG_PREFIX)
                    || tag.starts_with(VEC_TAG_PREFIX)
                    || tag.starts_with(STR_TAG_PREFIX)
                    || tag == "__axiom_tuple__"
            }
            SymTerm::Ite(_, t1, t2) => Self::is_composite_term(t1) || Self::is_composite_term(t2),
            _ => false,
        }
    }

    fn instantiate_fresh_for_term(
        &self,
        val_term: &SymTerm,
        prefix: &str,
        ssa_counter: &mut usize,
    ) -> (SymTerm, Vec<(String, SymTerm)>) {
        match val_term {
            SymTerm::FuncApp(tag, args, _)
                if (tag.starts_with(SLICE_TAG_PREFIX) && args.len() == 2)
                    || ((tag.starts_with(VEC_TAG_PREFIX) || tag.starts_with(STR_TAG_PREFIX))
                        && args.len() == 3) =>
            {
                (val_term.clone(), Vec::new())
            }
            SymTerm::FuncApp(tag, args, sort)
                if tag.starts_with(STRUCT_TAG_PREFIX)
                    || tag.starts_with(RECORD_TAG_PREFIX)
                    || tag == "__axiom_tuple__" =>
            {
                let mut fresh_args = Vec::with_capacity(args.len());
                let mut substs = Vec::new();
                for (i, a) in args.iter().enumerate() {
                    let sub_p = format!("{prefix}_f{i}");
                    let (fa, sub_s) = self.instantiate_fresh_for_term(a, &sub_p, ssa_counter);
                    fresh_args.push(fa);
                    substs.extend(sub_s);
                }
                (SymTerm::FuncApp(tag.clone(), fresh_args, *sort), substs)
            }
            SymTerm::Ite(cond, t1, t2) if Self::is_composite_term(t1) => {
                if let SymTerm::FuncApp(tag, args1, sort) = t1.as_ref() {
                    if let SymTerm::FuncApp(tag2, args2, _) = t2.as_ref() {
                        if tag == tag2 && args1.len() == args2.len() {
                            let merged_args: Vec<SymTerm> = args1
                                .iter()
                                .zip(args2.iter())
                                .map(|(a1, a2)| Self::merge_ite_term(cond, a1, a2))
                                .collect();
                            let merged = SymTerm::FuncApp(tag.clone(), merged_args, *sort);
                            return self.instantiate_fresh_for_term(&merged, prefix, ssa_counter);
                        }
                    }
                }
                if Self::is_composite_term(t2) {
                    let (ft1, mut sub1) =
                        self.instantiate_fresh_for_term(t1, &format!("{prefix}_t"), ssa_counter);
                    let (ft2, sub2) =
                        self.instantiate_fresh_for_term(t2, &format!("{prefix}_e"), ssa_counter);
                    sub1.extend(sub2);
                    return (
                        SymTerm::Ite(cond.clone(), Box::new(ft1), Box::new(ft2)),
                        sub1,
                    );
                }
                let sort = infer_term_sort(val_term).unwrap_or_else(|| self.default_scalar_sort());
                let fresh = format!("{prefix}_{}", *ssa_counter);
                *ssa_counter += 1;
                (
                    SymTerm::Var(fresh.clone(), sort),
                    vec![(fresh, val_term.clone())],
                )
            }
            _ => {
                let sort = infer_term_sort(val_term).unwrap_or_else(|| self.default_scalar_sort());
                let fresh = format!("{prefix}_{}", *ssa_counter);
                *ssa_counter += 1;
                (
                    SymTerm::Var(fresh.clone(), sort),
                    vec![(fresh, val_term.clone())],
                )
            }
        }
    }

    fn alloc_ssa_for_state_term(
        &self,
        template: &SymTerm,
        prefix: &str,
        ssa_counter: &mut usize,
        extra_decls: &mut Vec<(String, SmtSort)>,
    ) -> SymTerm {
        match template {
            SymTerm::FuncApp(tag, args, sort)
                if tag.starts_with(SLICE_TAG_PREFIX) && args.len() == 2 =>
            {
                // Slice writes mutate ONLY the backing array `args[0]`; `args[1]` (`len__param_k`) is invariant!
                let fresh_arr = self.alloc_ssa_for_state_term(
                    &args[0],
                    &format!("{prefix}_arr"),
                    ssa_counter,
                    extra_decls,
                );
                SymTerm::FuncApp(tag.clone(), vec![fresh_arr, args[1].clone()], *sort)
            }
            SymTerm::FuncApp(tag, args, sort)
                if (tag.starts_with(VEC_TAG_PREFIX) || tag.starts_with(STR_TAG_PREFIX))
                    && args.len() == 3 =>
            {
                let a0 = self.alloc_ssa_for_state_term(
                    &args[0],
                    &format!("{prefix}_c0"),
                    ssa_counter,
                    extra_decls,
                );
                let a1 = self.alloc_ssa_for_state_term(
                    &args[1],
                    &format!("{prefix}_c1"),
                    ssa_counter,
                    extra_decls,
                );
                let a2 = self.alloc_ssa_for_state_term(
                    &args[2],
                    &format!("{prefix}_c2"),
                    ssa_counter,
                    extra_decls,
                );
                SymTerm::FuncApp(tag.clone(), vec![a0, a1, a2], *sort)
            }
            SymTerm::FuncApp(tag, args, sort)
                if tag.starts_with(STRUCT_TAG_PREFIX)
                    || tag.starts_with(RECORD_TAG_PREFIX)
                    || tag == "__axiom_tuple__" =>
            {
                let sub_args = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        self.alloc_ssa_for_state_term(
                            a,
                            &format!("{prefix}_f{i}"),
                            ssa_counter,
                            extra_decls,
                        )
                    })
                    .collect();
                SymTerm::FuncApp(tag.clone(), sub_args, *sort)
            }
            SymTerm::Ite(cond, t1, t2) if Self::is_composite_term(t1) => {
                if let (SymTerm::FuncApp(tag1, _, _), SymTerm::FuncApp(tag2, _, _)) =
                    (t1.as_ref(), t2.as_ref())
                {
                    if tag1 == tag2 {
                        return self.alloc_ssa_for_state_term(t1, prefix, ssa_counter, extra_decls);
                    }
                }
                if Self::is_composite_term(t2) {
                    let ft1 = self.alloc_ssa_for_state_term(
                        t1,
                        &format!("{prefix}_t"),
                        ssa_counter,
                        extra_decls,
                    );
                    let ft2 = self.alloc_ssa_for_state_term(
                        t2,
                        &format!("{prefix}_e"),
                        ssa_counter,
                        extra_decls,
                    );
                    return SymTerm::Ite(cond.clone(), Box::new(ft1), Box::new(ft2));
                }
                self.alloc_ssa_for_state_term(t1, prefix, ssa_counter, extra_decls)
            }
            _ => {
                let sort = infer_term_sort(template).unwrap_or_else(|| self.default_scalar_sort());
                let name = format!("{prefix}_{}", *ssa_counter);
                *ssa_counter += 1;
                extra_decls.push((name.clone(), sort));
                SymTerm::Var(name, sort)
            }
        }
    }

    pub(crate) fn flatten_state_leaves(term: &SymTerm, out: &mut Vec<SymTerm>) {
        match term {
            SymTerm::FuncApp(tag, args, _)
                if tag.starts_with(STRUCT_TAG_PREFIX)
                    || tag.starts_with(RECORD_TAG_PREFIX)
                    || tag.starts_with(SLICE_TAG_PREFIX)
                    || tag.starts_with(VEC_TAG_PREFIX)
                    || tag.starts_with(STR_TAG_PREFIX) =>
            {
                for a in args {
                    Self::flatten_state_leaves(a, out);
                }
            }
            SymTerm::Ite(c, t1, t2) if Self::is_composite_term(t1) && Self::is_composite_term(t2) => {
                let mut l1 = Vec::new();
                let mut l2 = Vec::new();
                Self::flatten_state_leaves(t1, &mut l1);
                Self::flatten_state_leaves(t2, &mut l2);
                if l1.len() == l2.len() {
                    for (a1, a2) in l1.into_iter().zip(l2) {
                        out.push(SymTerm::Ite(c.clone(), Box::new(a1), Box::new(a2)));
                    }
                } else {
                    out.push(term.clone());
                }
            }
            _ => out.push(term.clone()),
        }
    }

    pub(crate) fn project_sym_field(
        &self,
        target: &SymTerm,
        field: &str,
    ) -> Result<SymTerm, VcError> {
        match target {
            SymTerm::FuncApp(tag, args, _) => {
                if let Some(tname) = tag.strip_prefix(STRUCT_TAG_PREFIX) {
                    if let Some(td_fields) = self.type_defs.get(tname) {
                        if let Some(pos) = td_fields.iter().position(|(fname, _)| fname == field) {
                            if let Some(val) = args.get(pos) {
                                return Ok(val.clone());
                            }
                        }
                    }
                    return Err(VcError::InvalidContract {
                        clause: format!("{tname}.{field}"),
                        reason: format!("struct '{tname}' has no field '{field}'"),
                    });
                }
                if let Some(rest) = tag.strip_prefix(RECORD_TAG_PREFIX) {
                    if let Some((_ctor, fnames_csv)) = rest.split_once(':') {
                        if !fnames_csv.is_empty() {
                            for (pos, fname) in fnames_csv.split(',').enumerate() {
                                if fname == field {
                                    if let Some(val) = args.get(pos) {
                                        return Ok(val.clone());
                                    }
                                }
                            }
                        }
                    }
                    return Err(VcError::InvalidContract {
                        clause: format!("record.{field}"),
                        reason: format!("record literal has no field '{field}'"),
                    });
                }
                if let Some(sig_fn) = self.callee_sigs.get(tag) {
                    let base_ret = strip_axiom_type_suffix(&sig_fn.ret_type);
                    if let Some(td_fields) = self.type_defs.get(base_ret) {
                        if let Some((_, fty)) = td_fields.iter().find(|(n, _)| n == field) {
                            let (fsort, _) = parse_axiom_type_sort(fty, self.prefer_bitvectors);
                            return Ok(SymTerm::FuncApp(
                                format!("__proj_{base_ret}_{field}"),
                                vec![target.clone()],
                                fsort,
                            ));
                        }
                    }
                }
                let sort = self.default_scalar_sort();
                Ok(SymTerm::FuncApp(
                    format!("__field_{field}"),
                    vec![target.clone()],
                    sort,
                ))
            }
            SymTerm::Ite(cond, t_then, t_else) => {
                let p_then = self.project_sym_field(t_then, field)?;
                let p_else = self.project_sym_field(t_else, field)?;
                Ok(SymTerm::Ite(
                    cond.clone(),
                    Box::new(p_then),
                    Box::new(p_else),
                ))
            }
            SymTerm::Var(_, s) => Ok(SymTerm::FuncApp(
                format!("__field_{field}"),
                vec![target.clone()],
                *s,
            )),
            other => Err(VcError::UnsupportedExpr {
                expr_kind: format!("FieldAccess({other:?}.{field})"),
                reason: "cannot project field from non-record term".into(),
            }),
        }
    }

    fn substitute_struct_ret_rec(
        &self,
        formula: SymFormula,
        prefix: &str,
        ty: &str,
        ret_term: &SymTerm,
    ) -> Result<SymFormula, VcError> {
        let base_ty = strip_axiom_type_suffix(ty);
        if let Some(td_fields) = self.type_defs.get(base_ty) {
            let mut cur = formula;
            for (fname, fty) in td_fields {
                let proj = self.project_sym_field(ret_term, fname)?;
                let sub_prefix = format!("{prefix}__{fname}");
                cur = self.substitute_struct_ret_rec(cur, &sub_prefix, fty, &proj)?;
            }
            Ok(cur)
        } else if parse_vec_param_type(ty).is_some() {
            let (_elem, arr, len, cap) = Self::extract_vec_descriptor(ret_term)
                .or_else(|_| Self::extract_vec_descriptor(&self.default_zero_term_for_type(ty)))?;
            Ok(formula
                .substitute(&format!("vec_arr__field_{prefix}"), &arr)
                .substitute(&format!("vec_len__field_{prefix}"), &len)
                .substitute(&format!("vec_cap__field_{prefix}"), &cap))
        } else if is_str_param_type(ty) {
            let (bytes, len, valid) = Self::extract_str_descriptor(ret_term)
                .or_else(|_| Self::extract_str_descriptor(&self.default_zero_term_for_type(ty)))?;
            Ok(formula
                .substitute(&format!("str_bytes__field_{prefix}"), &bytes)
                .substitute(&format!("str_len__field_{prefix}"), &len)
                .substitute(&format!("str_valid__field_{prefix}"), &valid))
        } else {
            let (sort, _) = parse_axiom_type_sort(base_ty, self.prefer_bitvectors);
            let coerced = coerce_term_to_sort(ret_term, sort);
            Ok(formula.substitute(prefix, &coerced))
        }
    }

    fn substitute_ret_in_post(
        &self,
        post_ret: &SymFormula,
        raw_ret: &SymTerm,
        ret_sort: SmtSort,
    ) -> Result<SymFormula, VcError> {
        if let Some(ref rty) = self.ret_struct_type {
            let sub = self.substitute_struct_ret_rec(post_ret.clone(), "ret", rty, raw_ret)?;
            Ok(sub.substitute("ret", raw_ret))
        } else {
            let coerced = coerce_term_to_sort(raw_ret, ret_sort);
            Ok(post_ret.substitute("ret", &coerced))
        }
    }

    fn substitute_exit_in_post(
        &self,
        post_ret: &SymFormula,
        raw_ret: &SymTerm,
        exit_env: &[SymTerm],
        mem_curr: &SymTerm,
        ret_sort: SmtSort,
    ) -> Result<SymFormula, VcError> {
        let mut cur = self.substitute_ret_in_post(post_ret, raw_ret, ret_sort)?;
        for (slot_pos, post_arr_name) in &self.slice_post_slots {
            if let Some(slot_term) = exit_env.get(*slot_pos) {
                if let Ok((_, arr_term, _)) = Self::extract_slice_descriptor(slot_term) {
                    cur = cur.substitute(post_arr_name, &arr_term);
                }
            }
        }
        for (slot_pos, post_arr_name, post_len_name, post_cap_name) in &self.vec_post_slots {
            if let Some(slot_term) = exit_env.get(*slot_pos) {
                if let Ok((_, arr_t, len_t, cap_t)) = Self::extract_vec_descriptor(slot_term) {
                    cur = cur
                        .substitute(post_arr_name, &arr_t)
                        .substitute(post_len_name, &len_t)
                        .substitute(post_cap_name, &cap_t);
                }
            }
        }
        Ok(cur.substitute("__mem_post", mem_curr))
    }

    #[inline]
    pub(crate) fn is_builtin_mem_op(&self, callee: &str) -> bool {
        (callee == "mem_load_u64"
            || callee == "mem_store_u64"
            || crate::tier0::effect::is_v40_mem_intrinsic(callee))
            && self
                .callee_sigs
                .get(callee)
                .is_none_or(crate::is_extern_import_func)
    }

    #[inline]
    pub(crate) fn is_builtin_v40_pure_op(&self, callee: &str) -> bool {
        crate::tier0::effect::is_v40_pure_intrinsic(callee)
            && self
                .callee_sigs
                .get(callee)
                .is_none_or(crate::is_extern_import_func)
    }

    #[inline]
    pub(crate) fn is_builtin_v50_slice_op(&self, callee: &str) -> bool {
        (crate::tier0::effect::is_v50_pure_slice_intrinsic(callee)
            || crate::tier0::effect::is_v50_mem_slice_intrinsic(callee))
            && self
                .callee_sigs
                .get(callee)
                .is_none_or(crate::is_extern_import_func)
    }

    #[inline]
    pub(crate) fn is_builtin_v70_op(&self, callee: &str) -> bool {
        axiom_codec::v70::is_v70_intrinsic(callee)
            && self
                .callee_sigs
                .get(callee)
                .is_none_or(crate::is_extern_import_func)
    }

    pub(crate) fn parse_vec_tag(tag: &str) -> Option<(Option<usize>, &str)> {
        let rest = tag.strip_prefix(VEC_TAG_PREFIX)?;
        if let Some((k_str, elem_ty)) = rest.split_once("__") {
            if let Ok(k) = k_str.parse::<usize>() {
                return Some((Some(k), elem_ty));
            }
            return Some((None, elem_ty));
        }
        Some((None, rest))
    }

    pub(crate) fn extract_vec_descriptor(
        term: &SymTerm,
    ) -> Result<(String, SymTerm, SymTerm, SymTerm), VcError> {
        match term {
            SymTerm::FuncApp(tag, args, _) if args.len() == 3 => {
                if let Some((_pk, elem_ty)) = Self::parse_vec_tag(tag) {
                    return Ok((
                        elem_ty.to_string(),
                        args[0].clone(),
                        args[1].clone(),
                        args[2].clone(),
                    ));
                }
                Err(VcError::UnsupportedExpr {
                    expr_kind: format!("{term:?}"),
                    reason: "expected Vec<T> descriptor".into(),
                })
            }
            SymTerm::Ite(c, t1, t2) => {
                let (e1, a1, l1, c1) = Self::extract_vec_descriptor(t1)?;
                let (_e2, a2, l2, c2) = Self::extract_vec_descriptor(t2)?;
                Ok((
                    e1,
                    Self::merge_ite_term(c, &a1, &a2),
                    Self::merge_ite_term(c, &l1, &l2),
                    Self::merge_ite_term(c, &c1, &c2),
                ))
            }
            other => Err(VcError::UnsupportedExpr {
                expr_kind: format!("{other:?}"),
                reason: "expected Vec<T> descriptor".into(),
            }),
        }
    }

    #[allow(clippy::type_complexity)]
    pub(crate) fn extract_vec_leaves(
        term: &SymTerm,
        cur_guard: &SymFormula,
        out: &mut Vec<(Option<usize>, String, SymFormula, String, SymTerm, SymTerm, SymTerm)>,
    ) -> Result<(), VcError> {
        match term {
            SymTerm::FuncApp(tag, args, _) if args.len() == 3 => {
                if let Some((pk, elem_ty)) = Self::parse_vec_tag(tag) {
                    out.push((
                        pk,
                        tag.clone(),
                        cur_guard.clone(),
                        elem_ty.to_string(),
                        args[0].clone(),
                        args[1].clone(),
                        args[2].clone(),
                    ));
                    return Ok(());
                }
                Err(VcError::UnsupportedExpr {
                    expr_kind: format!("{term:?}"),
                    reason: "expected Vec<T> descriptor".into(),
                })
            }
            SymTerm::Ite(c, t1, t2) => {
                let g_then = cur_guard.clone().and(c.as_ref().clone());
                let g_else = cur_guard
                    .clone()
                    .and(SymFormula::Not(Box::new(c.as_ref().clone())));
                Self::extract_vec_leaves(t1, &g_then, out)?;
                Self::extract_vec_leaves(t2, &g_else, out)
            }
            other => Err(VcError::UnsupportedExpr {
                expr_kind: format!("{other:?}"),
                reason: "expected Vec<T> descriptor".into(),
            }),
        }
    }

    #[allow(clippy::type_complexity)]
    pub(crate) fn rewrite_vec_tag_in_term(
        term: &SymTerm,
        target_tag: &str,
        update: &dyn Fn(&SymTerm, &SymTerm, &SymTerm) -> (SymTerm, SymTerm, SymTerm),
    ) -> SymTerm {
        match term {
            SymTerm::FuncApp(tag, args, sort) if args.len() == 3 && tag == target_tag => {
                let (na, nl, nc) = update(&args[0], &args[1], &args[2]);
                SymTerm::FuncApp(tag.clone(), vec![na, nl, nc], *sort)
            }
            SymTerm::FuncApp(tag, args, sort)
                if tag.starts_with(STRUCT_TAG_PREFIX)
                    || tag.starts_with(RECORD_TAG_PREFIX)
                    || tag == "__axiom_tuple__" =>
            {
                let next_args = args
                    .iter()
                    .map(|a| Self::rewrite_vec_tag_in_term(a, target_tag, update))
                    .collect();
                SymTerm::FuncApp(tag.clone(), next_args, *sort)
            }
            SymTerm::Ite(c, t1, t2) => {
                let n1 = Self::rewrite_vec_tag_in_term(t1, target_tag, update);
                let n2 = Self::rewrite_vec_tag_in_term(t2, target_tag, update);
                Self::merge_ite_term(c, &n1, &n2)
            }
            _ => term.clone(),
        }
    }

    #[allow(clippy::type_complexity)]
    pub(crate) fn update_env_vec_tag(
        env: &mut [SymTerm],
        target_tag: &str,
        update: &dyn Fn(&SymTerm, &SymTerm, &SymTerm) -> (SymTerm, SymTerm, SymTerm),
    ) {
        for slot in env.iter_mut() {
            *slot = Self::rewrite_vec_tag_in_term(slot, target_tag, update);
        }
    }

    pub(crate) fn extract_str_descriptor(
        term: &SymTerm,
    ) -> Result<(SymTerm, SymTerm, SymTerm), VcError> {
        match term {
            SymTerm::FuncApp(tag, args, _) if tag.starts_with(STR_TAG_PREFIX) && args.len() == 3 => {
                Ok((args[0].clone(), args[1].clone(), args[2].clone()))
            }
            SymTerm::Ite(c, t1, t2) => {
                let (b1, l1, v1) = Self::extract_str_descriptor(t1)?;
                let (b2, l2, v2) = Self::extract_str_descriptor(t2)?;
                Ok((
                    Self::merge_ite_term(c, &b1, &b2),
                    Self::merge_ite_term(c, &l1, &l2),
                    Self::merge_ite_term(c, &v1, &v2),
                ))
            }
            other => Err(VcError::UnsupportedExpr {
                expr_kind: format!("{other:?}"),
                reason: "expected Str descriptor".into(),
            }),
        }
    }

    fn build_string_lit_sym_term(s: &str) -> SymTerm {
        let digest = blake3::hash(s.as_bytes()).to_hex();
        let tag_id = &digest.as_str()[..12];
        let base_arr = SymTerm::Var(format!("__v70_sym_strlit_{tag_id}"), SmtSort::ArrayBv(8));
        let bytes = s.as_bytes();
        let arr_term = if bytes.len() <= 64 {
            bytes.iter().enumerate().fold(base_arr, |acc, (i, &b)| {
                SymTerm::FuncApp(
                    "__smt_store".into(),
                    vec![
                        acc,
                        SymTerm::ConstBv(i as u64, 64),
                        SymTerm::ConstBv(b as u64, 8),
                    ],
                    SmtSort::ArrayBv(8),
                )
            })
        } else {
            base_arr
        };
        SymTerm::FuncApp(
            format!("{STR_TAG_PREFIX}lit_{tag_id}"),
            vec![
                arr_term,
                SymTerm::ConstBv(bytes.len() as u64, 64),
                SymTerm::ConstBool(true),
            ],
            SmtSort::BitVec(64),
        )
    }

    fn build_option_sym_term(
        &self,
        elem_ty: &str,
        is_some: SymFormula,
        some_val: SymTerm,
    ) -> SymTerm {
        let tag_term = SymTerm::Ite(
            Box::new(is_some),
            Box::new(SymTerm::ConstBv(1, 64)),
            Box::new(SymTerm::ConstBv(0, 64)),
        );
        let candidate_inst = format!("Option__inst__{elem_ty}");
        let td_name = if self.type_defs.contains_key(&candidate_inst) {
            Some(candidate_inst)
        } else if self.type_defs.contains_key("Option") {
            Some("Option".to_string())
        } else {
            self.type_defs
                .keys()
                .find(|k| k.starts_with("Option__inst__") && k.ends_with(elem_ty))
                .cloned()
        };
        if let Some(name) = td_name {
            if let Some(fields) = self.type_defs.get(&name) {
                let mut field_terms = Vec::with_capacity(fields.len());
                for (fname, fty) in fields {
                    if fname == "__axiom_enum_tag" {
                        field_terms.push(tag_term.clone());
                    } else if fname.starts_with("__variant__1__") || fname == "val" {
                        field_terms.push(some_val.clone());
                    } else {
                        field_terms.push(self.default_zero_term_for_type(fty));
                    }
                }
                return SymTerm::FuncApp(
                    format!("{STRUCT_TAG_PREFIX}{name}"),
                    field_terms,
                    SmtSort::BitVec(64),
                );
            }
        }
        SymTerm::FuncApp(
            format!("{RECORD_TAG_PREFIX}Option:__axiom_enum_tag,__variant__0____unit,__variant__1__val"),
            vec![tag_term, SymTerm::ConstBv(0, 64), some_val],
            SmtSort::BitVec(64),
        )
    }

    fn build_result_sym_term(
        &self,
        ok_ty: &str,
        err_ty: &str,
        is_ok: SymFormula,
        ok_val: SymTerm,
        err_val: SymTerm,
    ) -> SymTerm {
        let tag_term = SymTerm::Ite(
            Box::new(is_ok),
            Box::new(SymTerm::ConstBv(0, 64)),
            Box::new(SymTerm::ConstBv(1, 64)),
        );
        let candidate_inst = format!("Result__inst__{ok_ty}__{err_ty}");
        let td_name = if self.type_defs.contains_key(&candidate_inst) {
            Some(candidate_inst)
        } else if self.type_defs.contains_key("Result") {
            Some("Result".to_string())
        } else {
            self.type_defs
                .keys()
                .find(|k| {
                    k.starts_with("Result__inst__")
                        && k.contains(ok_ty)
                        && k.ends_with(err_ty)
                })
                .cloned()
        };
        if let Some(name) = td_name {
            if let Some(fields) = self.type_defs.get(&name) {
                let mut field_terms = Vec::with_capacity(fields.len());
                for (fname, fty) in fields {
                    if fname == "__axiom_enum_tag" {
                        field_terms.push(tag_term.clone());
                    } else if fname.starts_with("__variant__0__") || fname == "val" {
                        field_terms.push(ok_val.clone());
                    } else if fname.starts_with("__variant__1__") || fname == "err" {
                        field_terms.push(err_val.clone());
                    } else {
                        field_terms.push(self.default_zero_term_for_type(fty));
                    }
                }
                return SymTerm::FuncApp(
                    format!("{STRUCT_TAG_PREFIX}{name}"),
                    field_terms,
                    SmtSort::BitVec(64),
                );
            }
        }
        SymTerm::FuncApp(
            format!("{RECORD_TAG_PREFIX}Result:__axiom_enum_tag,__variant__0__val,__variant__1__err"),
            vec![tag_term, ok_val, err_val],
            SmtSort::BitVec(64),
        )
    }

    fn default_zero_term_for_sort(sort: SmtSort) -> SymTerm {
        match sort {
            SmtSort::BitVec(w) | SmtSort::SignedBitVec(w) => SymTerm::ConstBv(0, w),
            SmtSort::Float32 => fp32_const_term(0),
            SmtSort::Float64 => fp64_const_term(0),
            SmtSort::Bool => SymTerm::ConstBool(false),
            SmtSort::Int => SymTerm::ConstInt(0),
            SmtSort::ArrayBv(w) => SymTerm::Var(format!("__v70_sym_zero_arr_bv{w}"), sort),
            SmtSort::ArrayBv64 => SymTerm::Var("__v70_sym_zero_arr_bv64".into(), sort),
            SmtSort::ArraySignedBv(w) => SymTerm::Var(format!("__v70_sym_zero_arr_sbv{w}"), sort),
            SmtSort::ArrayFloat32 => SymTerm::Var("__v70_sym_zero_arr_f32".into(), sort),
            SmtSort::ArrayFloat64 => SymTerm::Var("__v70_sym_zero_arr_f64".into(), sort),
            SmtSort::ArrayBool => SymTerm::Var("__v70_sym_zero_arr_bool".into(), sort),
        }
    }

    fn default_zero_term_for_type(&self, ty: &str) -> SymTerm {
        let base_ty = strip_axiom_type_suffix(ty);
        if let Some(td_fields) = self.type_defs.get(base_ty) {
            let fterms = td_fields
                .iter()
                .map(|(_, fty)| self.default_zero_term_for_type(fty))
                .collect();
            SymTerm::FuncApp(
                format!("{STRUCT_TAG_PREFIX}{base_ty}"),
                fterms,
                self.default_scalar_sort(),
            )
        } else if let Some((_is_mut, elem_ty, arr_sort)) = parse_vec_param_type(ty) {
            SymTerm::FuncApp(
                format!("{VEC_TAG_PREFIX}zero__{elem_ty}"),
                vec![
                    Self::default_zero_term_for_sort(arr_sort),
                    SymTerm::ConstBv(0, 64),
                    SymTerm::ConstBv(0, 64),
                ],
                SmtSort::BitVec(64),
            )
        } else if is_str_param_type(ty) {
            SymTerm::FuncApp(
                format!("{STR_TAG_PREFIX}zero"),
                vec![
                    Self::default_zero_term_for_sort(SmtSort::ArrayBv(8)),
                    SymTerm::ConstBv(0, 64),
                    SymTerm::ConstBool(true),
                ],
                SmtSort::BitVec(64),
            )
        } else if let Some((_is_mut, elem_ty, arr_sort)) = parse_slice_param_type(base_ty) {
            SymTerm::FuncApp(
                format!("{SLICE_TAG_PREFIX}{elem_ty}"),
                vec![
                    Self::default_zero_term_for_sort(arr_sort),
                    SymTerm::ConstBv(0, 64),
                ],
                SmtSort::BitVec(64),
            )
        } else {
            let (s, _) = parse_axiom_type_sort(base_ty, self.prefer_bitvectors);
            Self::default_zero_term_for_sort(s)
        }
    }

    fn exact_u64_decimal_len_term(n: &SymTerm) -> SymTerm {
        let concrete = match n {
            SymTerm::ConstBv(v, _) => Some(*v),
            SymTerm::ConstInt(v) if *v >= 0 => Some(*v as u64),
            _ => None,
        };
        if let Some(mut v) = concrete {
            let mut digits: u64 = 1;
            while v >= 10 {
                v /= 10;
                digits += 1;
            }
            return SymTerm::ConstBv(digits, 64);
        }
        SymTerm::FuncApp(
            "__axiom_u64_dec_len".into(),
            vec![n.clone()],
            SmtSort::BitVec(64),
        )
    }

    pub(crate) fn parse_slice_tag(tag: &str) -> Option<(Option<usize>, &str)> {
        let rest = tag.strip_prefix(SLICE_TAG_PREFIX)?;
        if let Some((k_str, elem_ty)) = rest.split_once("__") {
            if let Ok(k) = k_str.parse::<usize>() {
                return Some((Some(k), elem_ty));
            }
        }
        Some((None, rest))
    }

    pub(crate) fn extract_slice_descriptor(
        term: &SymTerm,
    ) -> Result<(String, SymTerm, SymTerm), VcError> {
        match term {
            SymTerm::FuncApp(tag, args, _) if args.len() == 2 => {
                if let Some((_pk, elem_ty)) = Self::parse_slice_tag(tag) {
                    return Ok((elem_ty.to_string(), args[0].clone(), args[1].clone()));
                }
                Err(VcError::UnsupportedExpr {
                    expr_kind: format!("{term:?}"),
                    reason: "expected slice descriptor (&[T] or &mut [T])".into(),
                })
            }
            SymTerm::Ite(c, t1, t2) => {
                let (e1, a1, l1) = Self::extract_slice_descriptor(t1)?;
                let (e2, a2, l2) = Self::extract_slice_descriptor(t2)?;
                if e1 != e2 {
                    return Err(VcError::SortMismatch {
                        expected: format!("slice of {e1}"),
                        found: format!("slice of {e2}"),
                    });
                }
                Ok((
                    e1,
                    Self::merge_ite_term(c, &a1, &a2),
                    Self::merge_ite_term(c, &l1, &l2),
                ))
            }
            other => Err(VcError::UnsupportedExpr {
                expr_kind: format!("{other:?}"),
                reason: "expected slice descriptor (&[T] or &mut [T])".into(),
            }),
        }
    }

    pub(crate) fn extract_slice_leaves(
        term: &SymTerm,
        cur_guard: &SymFormula,
        out: &mut Vec<(Option<usize>, SymFormula, String, SymTerm, SymTerm)>,
    ) -> Result<(), VcError> {
        match term {
            SymTerm::FuncApp(tag, args, _) if args.len() == 2 => {
                if let Some((pk, elem_ty)) = Self::parse_slice_tag(tag) {
                    out.push((
                        pk,
                        cur_guard.clone(),
                        elem_ty.to_string(),
                        args[0].clone(),
                        args[1].clone(),
                    ));
                    return Ok(());
                }
                Err(VcError::UnsupportedExpr {
                    expr_kind: format!("{term:?}"),
                    reason: "expected slice descriptor (&[T] or &mut [T])".into(),
                })
            }
            SymTerm::Ite(c, t1, t2) => {
                let g_then = cur_guard.clone().and(c.as_ref().clone());
                let g_else = cur_guard
                    .clone()
                    .and(SymFormula::Not(Box::new(c.as_ref().clone())));
                Self::extract_slice_leaves(t1, &g_then, out)?;
                Self::extract_slice_leaves(t2, &g_else, out)
            }
            other => Err(VcError::UnsupportedExpr {
                expr_kind: format!("{other:?}"),
                reason: "expected slice descriptor (&[T] or &mut [T])".into(),
            }),
        }
    }

    pub(crate) fn rewrite_slice_root_in_term(
        term: &SymTerm,
        target_param_k: usize,
        update_arr: &dyn Fn(&SymTerm) -> SymTerm,
    ) -> SymTerm {
        match term {
            SymTerm::FuncApp(tag, args, sort) if args.len() == 2 => {
                if let Some((Some(pk), _elem_ty)) = Self::parse_slice_tag(tag) {
                    if pk == target_param_k {
                        let next_arr = update_arr(&args[0]);
                        return SymTerm::FuncApp(
                            tag.clone(),
                            vec![next_arr, args[1].clone()],
                            *sort,
                        );
                    }
                }
                term.clone()
            }
            SymTerm::FuncApp(tag, args, sort)
                if tag.starts_with(STRUCT_TAG_PREFIX)
                    || tag.starts_with(RECORD_TAG_PREFIX)
                    || tag == "__axiom_tuple__" =>
            {
                let next_args = args
                    .iter()
                    .map(|a| Self::rewrite_slice_root_in_term(a, target_param_k, update_arr))
                    .collect();
                SymTerm::FuncApp(tag.clone(), next_args, *sort)
            }
            SymTerm::Ite(c, t1, t2) => {
                let n1 = Self::rewrite_slice_root_in_term(t1, target_param_k, update_arr);
                let n2 = Self::rewrite_slice_root_in_term(t2, target_param_k, update_arr);
                Self::merge_ite_term(c, &n1, &n2)
            }
            _ => term.clone(),
        }
    }

    pub(crate) fn update_env_slice_root(
        env: &mut [SymTerm],
        target_param_k: usize,
        update_arr: &dyn Fn(&SymTerm) -> SymTerm,
    ) {
        for slot in env.iter_mut() {
            *slot = Self::rewrite_slice_root_in_term(slot, target_param_k, update_arr);
        }
    }

    pub(crate) fn make_call_havoc_array_term(
        callee: &str,
        param_k: usize,
        pre_arr: &SymTerm,
        arr_sort: SmtSort,
        flat_args: &[SymTerm],
    ) -> SymTerm {
        let mut hasher = blake3::Hasher::new();
        hasher.update(callee.as_bytes());
        hasher.update(&(param_k as u64).to_le_bytes());
        hasher.update(format!("{pre_arr:?}").as_bytes());
        hasher.update(format!("{flat_args:?}").as_bytes());
        let digest = hasher.finalize();
        let mut hex16 = String::with_capacity(16);
        for b in &digest.as_bytes()[..8] {
            use std::fmt::Write;
            let _ = write!(&mut hex16, "{b:02x}");
        }
        SymTerm::Var(format!("__call_arr_{param_k}_{hex16}"), arr_sort)
    }

    pub(crate) fn make_call_havoc_mem_term(
        callee: &str,
        pre_mem: &SymTerm,
        flat_args: &[SymTerm],
    ) -> SymTerm {
        let mut hasher = blake3::Hasher::new();
        hasher.update(callee.as_bytes());
        hasher.update(format!("{pre_mem:?}").as_bytes());
        hasher.update(format!("{flat_args:?}").as_bytes());
        let digest = hasher.finalize();
        let mut hex16 = String::with_capacity(16);
        for b in &digest.as_bytes()[..8] {
            use std::fmt::Write;
            let _ = write!(&mut hex16, "{b:02x}");
        }
        SymTerm::Var(format!("__call_mem_{hex16}"), SmtSort::ArrayBv64)
    }

    pub(crate) fn havoc_slice_term_for_call(
        callee: &str,
        term: &SymTerm,
        arr_sort: SmtSort,
        flat_args: &[SymTerm],
    ) -> Result<SymTerm, VcError> {
        match term {
            SymTerm::FuncApp(tag, args, sort) if args.len() == 2 => {
                if let Some((pk_opt, _elem_ty)) = Self::parse_slice_tag(tag) {
                    let pk = pk_opt.unwrap_or(0);
                    let fresh_arr =
                        Self::make_call_havoc_array_term(callee, pk, &args[0], arr_sort, flat_args);
                    return Ok(SymTerm::FuncApp(
                        tag.clone(),
                        vec![fresh_arr, args[1].clone()],
                        *sort,
                    ));
                }
                Err(VcError::UnsupportedExpr {
                    expr_kind: format!("{term:?}"),
                    reason: "expected slice descriptor (&mut [T])".into(),
                })
            }
            SymTerm::Ite(c, t1, t2) => {
                let h1 = Self::havoc_slice_term_for_call(callee, t1, arr_sort, flat_args)?;
                let h2 = Self::havoc_slice_term_for_call(callee, t2, arr_sort, flat_args)?;
                Ok(Self::merge_ite_term(c, &h1, &h2))
            }
            other => Err(VcError::UnsupportedExpr {
                expr_kind: format!("{other:?}"),
                reason: "expected slice descriptor (&mut [T])".into(),
            }),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn make_call_havoc_vec_terms(
        callee: &str,
        vec_tag: &str,
        pre_arr: &SymTerm,
        pre_len: &SymTerm,
        pre_cap: &SymTerm,
        arr_sort: SmtSort,
        may_resize: bool,
        flat_args: &[SymTerm],
    ) -> (SymTerm, SymTerm, SymTerm) {
        let mut hasher = blake3::Hasher::new();
        hasher.update(callee.as_bytes());
        hasher.update(vec_tag.as_bytes());
        hasher.update(format!("{pre_arr:?}").as_bytes());
        hasher.update(format!("{pre_len:?}").as_bytes());
        hasher.update(format!("{pre_cap:?}").as_bytes());
        hasher.update(format!("{flat_args:?}").as_bytes());
        let digest = hasher.finalize();
        let mut hex16 = String::with_capacity(16);
        for b in &digest.as_bytes()[..8] {
            use std::fmt::Write;
            let _ = write!(&mut hex16, "{b:02x}");
        }
        let fresh_arr = SymTerm::Var(format!("__v70_sym_call_vec_arr_{hex16}"), arr_sort);
        if may_resize {
            let fresh_len =
                SymTerm::Var(format!("__v70_sym_call_vec_len_{hex16}"), SmtSort::BitVec(64));
            let fresh_cap =
                SymTerm::Var(format!("__v70_sym_call_vec_cap_{hex16}"), SmtSort::BitVec(64));
            (fresh_arr, fresh_len, fresh_cap)
        } else {
            (fresh_arr, pre_len.clone(), pre_cap.clone())
        }
    }

    pub(crate) fn havoc_vec_term_for_call(
        callee: &str,
        term: &SymTerm,
        arr_sort: SmtSort,
        may_resize: bool,
        flat_args: &[SymTerm],
    ) -> Result<SymTerm, VcError> {
        match term {
            SymTerm::FuncApp(tag, args, sort) if args.len() == 3 => {
                if Self::parse_vec_tag(tag).is_some() {
                    let (na, nl, nc) = Self::make_call_havoc_vec_terms(
                        callee,
                        tag,
                        &args[0],
                        &args[1],
                        &args[2],
                        arr_sort,
                        may_resize,
                        flat_args,
                    );
                    return Ok(SymTerm::FuncApp(tag.clone(), vec![na, nl, nc], *sort));
                }
                Err(VcError::UnsupportedExpr {
                    expr_kind: format!("{term:?}"),
                    reason: "expected Vec<T> descriptor (mut Vec<T>)".into(),
                })
            }
            SymTerm::Ite(c, t1, t2) => {
                let h1 =
                    Self::havoc_vec_term_for_call(callee, t1, arr_sort, may_resize, flat_args)?;
                let h2 =
                    Self::havoc_vec_term_for_call(callee, t2, arr_sort, may_resize, flat_args)?;
                Ok(Self::merge_ite_term(c, &h1, &h2))
            }
            other => Err(VcError::UnsupportedExpr {
                expr_kind: format!("{other:?}"),
                reason: "expected Vec<T> descriptor (mut Vec<T>)".into(),
            }),
        }
    }

    fn expr_may_resize_vec(&self, expr: &WireExpr, visited: &mut BTreeSet<String>) -> bool {
        match expr {
            WireExpr::Call(callee, args) => {
                let base = callee.split('<').next().unwrap_or(callee.as_str());
                if matches!(base, "vec_push" | "vec_pop" | "vec_clear" | "vec_reserve") {
                    return true;
                }
                if !self.is_builtin_v70_op(callee)
                    && !self.is_builtin_v50_slice_op(callee)
                    && !self.is_builtin_v40_pure_op(callee)
                    && !self.is_builtin_mem_op(callee)
                {
                    if let Some(sub_fn) = self.callee_sigs.get(callee) {
                        let takes_mut_vec = sub_fn
                            .params
                            .iter()
                            .any(|p| matches!(parse_vec_param_type(p), Some((true, _, _))));
                        if takes_mut_vec {
                            if crate::is_extern_import_func(sub_fn) {
                                return true;
                            }
                            if visited.insert(callee.clone())
                                && self.expr_may_resize_vec(&sub_fn.body, visited)
                            {
                                return true;
                            }
                        }
                    } else {
                        return true;
                    }
                }
                args.iter().any(|a| self.expr_may_resize_vec(a, visited))
            }
            WireExpr::AssignMut(_, _, _) => true,
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r)
            | WireExpr::Let(l, r)
            | WireExpr::LetMut(l, r) => {
                self.expr_may_resize_vec(l, visited) || self.expr_may_resize_vec(r, visited)
            }
            WireExpr::Gamma(c, t, e) => {
                self.expr_may_resize_vec(c, visited)
                    || self.expr_may_resize_vec(t, visited)
                    || self.expr_may_resize_vec(e, visited)
            }
            WireExpr::Unary(_, e)
            | WireExpr::Ret(e)
            | WireExpr::RegionScope(_, e)
            | WireExpr::FieldAccess(e, _) => self.expr_may_resize_vec(e, visited),
            WireExpr::Block(stmts) => stmts.iter().any(|s| self.expr_may_resize_vec(s, visited)),
            WireExpr::RegionAlloc(_, _, args)
            | WireExpr::Reuse(_, _, args)
            | WireExpr::DialectOp { args, .. } => {
                args.iter().any(|a| self.expr_may_resize_vec(a, visited))
            }
            _ => false,
        }
    }

    pub(crate) fn callee_may_resize_vec(&self, sig_fn: &WireFunc) -> bool {
        if crate::is_extern_import_func(sig_fn) {
            return true;
        }
        let mut visited = BTreeSet::new();
        visited.insert(sig_fn.name.clone());
        self.expr_may_resize_vec(&sig_fn.body, &mut visited)
    }

    pub(crate) fn expr_has_body_aux_obligations_in_ctx(&self, expr: &WireExpr) -> bool {
        match expr {
            WireExpr::Call(callee, args) => {
                self.is_builtin_mem_op(callee)
                    || self.is_builtin_v40_pure_op(callee)
                    || self.is_builtin_v50_slice_op(callee)
                    || axiom_codec::v70::is_v70_intrinsic(callee)
                    || args
                        .iter()
                        .any(|a| self.expr_has_body_aux_obligations_in_ctx(a))
            }
            WireExpr::DialectOp {
                dialect, op, args, ..
            } => {
                (dialect == "core" && op == "theta")
                    || args
                        .iter()
                        .any(|a| self.expr_has_body_aux_obligations_in_ctx(a))
            }
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r)
            | WireExpr::Let(l, r)
            | WireExpr::LetMut(l, r)
            | WireExpr::AssignMut(_, l, r) => {
                self.expr_has_body_aux_obligations_in_ctx(l)
                    || self.expr_has_body_aux_obligations_in_ctx(r)
            }
            WireExpr::Gamma(c, t, e) => {
                self.expr_has_body_aux_obligations_in_ctx(c)
                    || self.expr_has_body_aux_obligations_in_ctx(t)
                    || self.expr_has_body_aux_obligations_in_ctx(e)
            }
            WireExpr::Unary(_, e)
            | WireExpr::Ret(e)
            | WireExpr::RegionScope(_, e)
            | WireExpr::FieldAccess(e, _) => self.expr_has_body_aux_obligations_in_ctx(e),
            WireExpr::Reuse(_, _, args) | WireExpr::RegionAlloc(_, _, args) => args
                .iter()
                .any(|a| self.expr_has_body_aux_obligations_in_ctx(a)),
            WireExpr::Block(stmts) => stmts
                .iter()
                .any(|s| self.expr_has_body_aux_obligations_in_ctx(s)),
            _ => false,
        }
    }

    pub(crate) fn expr_uses_linear_mem_in_ctx(&self, expr: &WireExpr) -> bool {
        match expr {
            WireExpr::Call(callee, args) => {
                self.is_builtin_mem_op(callee)
                    || args.iter().any(|a| self.expr_uses_linear_mem_in_ctx(a))
            }
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                self.expr_uses_linear_mem_in_ctx(l) || self.expr_uses_linear_mem_in_ctx(r)
            }
            WireExpr::Let(v, b) | WireExpr::LetMut(v, b) | WireExpr::AssignMut(_, v, b) => {
                self.expr_uses_linear_mem_in_ctx(v) || self.expr_uses_linear_mem_in_ctx(b)
            }
            WireExpr::Gamma(c, t, e) => {
                self.expr_uses_linear_mem_in_ctx(c)
                    || self.expr_uses_linear_mem_in_ctx(t)
                    || self.expr_uses_linear_mem_in_ctx(e)
            }
            WireExpr::Unary(_, e)
            | WireExpr::Ret(e)
            | WireExpr::RegionScope(_, e)
            | WireExpr::FieldAccess(e, _) => self.expr_uses_linear_mem_in_ctx(e),
            WireExpr::DialectOp { args, .. }
            | WireExpr::Reuse(_, _, args)
            | WireExpr::RegionAlloc(_, _, args) => {
                args.iter().any(|a| self.expr_uses_linear_mem_in_ctx(a))
            }
            WireExpr::Block(stmts) => stmts.iter().any(|s| self.expr_uses_linear_mem_in_ctx(s)),
            _ => false,
        }
    }

    pub(crate) fn func_uses_linear_mem_in_ctx(&self, func: &WireFunc) -> bool {
        func.requires
            .iter()
            .any(|e| self.expr_uses_linear_mem_in_ctx(e))
            || func
                .ensures
                .iter()
                .any(|e| self.expr_uses_linear_mem_in_ctx(e))
            || (!crate::is_extern_import_func(func) && self.expr_uses_linear_mem_in_ctx(&func.body))
    }

    fn expr_contains_ret(expr: &WireExpr) -> bool {
        match expr {
            WireExpr::Ret(_) => true,
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r)
            | WireExpr::Let(l, r)
            | WireExpr::LetMut(l, r)
            | WireExpr::AssignMut(_, l, r) => {
                Self::expr_contains_ret(l) || Self::expr_contains_ret(r)
            }
            WireExpr::Gamma(c, t, e) => {
                Self::expr_contains_ret(c)
                    || Self::expr_contains_ret(t)
                    || Self::expr_contains_ret(e)
            }
            WireExpr::Unary(_, e) | WireExpr::RegionScope(_, e) | WireExpr::FieldAccess(e, _) => {
                Self::expr_contains_ret(e)
            }
            WireExpr::Block(stmts)
            | WireExpr::Call(_, stmts)
            | WireExpr::Reuse(_, _, stmts)
            | WireExpr::RegionAlloc(_, _, stmts)
            | WireExpr::DialectOp { args: stmts, .. } => stmts.iter().any(Self::expr_contains_ret),
            _ => false,
        }
    }

    fn expr_contains_theta(expr: &WireExpr) -> bool {
        match expr {
            WireExpr::DialectOp {
                dialect, op, args, ..
            } => (dialect == "core" && op == "theta") || args.iter().any(Self::expr_contains_theta),
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r)
            | WireExpr::Let(l, r)
            | WireExpr::LetMut(l, r)
            | WireExpr::AssignMut(_, l, r) => {
                Self::expr_contains_theta(l) || Self::expr_contains_theta(r)
            }
            WireExpr::Gamma(c, t, e) => {
                Self::expr_contains_theta(c)
                    || Self::expr_contains_theta(t)
                    || Self::expr_contains_theta(e)
            }
            WireExpr::Unary(_, e)
            | WireExpr::Ret(e)
            | WireExpr::RegionScope(_, e)
            | WireExpr::FieldAccess(e, _) => Self::expr_contains_theta(e),
            WireExpr::Block(stmts)
            | WireExpr::Call(_, stmts)
            | WireExpr::Reuse(_, _, stmts)
            | WireExpr::RegionAlloc(_, _, stmts) => stmts.iter().any(Self::expr_contains_theta),
            _ => false,
        }
    }

    fn build_eq_or_neq_formula(tl: SymTerm, tr: SymTerm, is_neq: bool) -> SymFormula {
        match (&tl, &tr) {
            (SymTerm::FuncApp(tag_l, args_l, _), SymTerm::FuncApp(tag_r, args_r, _))
                if (((tag_l.starts_with(STRUCT_TAG_PREFIX) || tag_l.starts_with(RECORD_TAG_PREFIX))
                    && tag_l == tag_r)
                    || (tag_l.starts_with(VEC_TAG_PREFIX) && tag_r.starts_with(VEC_TAG_PREFIX))
                    || (tag_l.starts_with(STR_TAG_PREFIX) && tag_r.starts_with(STR_TAG_PREFIX)))
                    && args_l.len() == args_r.len() =>
            {
                if is_neq {
                    args_l
                        .iter()
                        .zip(args_r.iter())
                        .fold(SymFormula::False, |acc, (a, b)| {
                            acc.or(Self::build_eq_or_neq_formula(a.clone(), b.clone(), true))
                        })
                } else {
                    args_l
                        .iter()
                        .zip(args_r.iter())
                        .fold(SymFormula::True, |acc, (a, b)| {
                            acc.and(Self::build_eq_or_neq_formula(a.clone(), b.clone(), false))
                        })
                }
            }
            (SymTerm::Ite(c, t1, t2), other) if Self::is_composite_term(&tl) => c
                .as_ref()
                .clone()
                .implies(Self::build_eq_or_neq_formula(t1.as_ref().clone(), other.clone(), is_neq))
                .and(
                    SymFormula::Not(c.clone()).implies(Self::build_eq_or_neq_formula(
                        t2.as_ref().clone(),
                        other.clone(),
                        is_neq,
                    )),
                ),
            (other, SymTerm::Ite(c, t1, t2)) if Self::is_composite_term(&tr) => c
                .as_ref()
                .clone()
                .implies(Self::build_eq_or_neq_formula(other.clone(), t1.as_ref().clone(), is_neq))
                .and(
                    SymFormula::Not(c.clone()).implies(Self::build_eq_or_neq_formula(
                        other.clone(),
                        t2.as_ref().clone(),
                        is_neq,
                    )),
                ),
            _ => {
                let (al, ar) = align_rel_pair(tl, tr);
                if is_neq {
                    SymFormula::Neq(al, ar)
                } else {
                    SymFormula::Eq(al, ar)
                }
            }
        }
    }

    fn default_scalar_sort(&self) -> SmtSort {
        if self.prefer_bitvectors {
            SmtSort::SignedBitVec(64)
        } else {
            SmtSort::Int
        }
    }

    fn untyped_env_to_sym(&self, env: &[String]) -> Vec<SymTerm> {
        let sort = self.default_scalar_sort();
        env.iter()
            .map(|name| SymTerm::Var(name.clone(), sort))
            .collect()
    }

    /// Computes `wp(expr, post)` over `WireExpr` AST with untyped variable names.
    pub fn compute_wp(
        &self,
        expr: &WireExpr,
        post: &SymFormula,
        env: &[String],
    ) -> Result<SymFormula, VcError> {
        let sym_env = self.untyped_env_to_sym(env);
        let ret_sort = self.default_scalar_sort();
        let mem_0 = SymTerm::Var("__mem_0".into(), SmtSort::ArrayBv64);
        let mut ssa_counter = env.len() + 1;
        let mut extra_decls = Vec::new();
        let mut aux_vcs = Vec::new();
        self.compute_wp_typed(
            expr,
            post,
            post,
            true,
            &sym_env,
            &mem_0,
            &SymFormula::True,
            ret_sort,
            true,
            &mut ssa_counter,
            &mut extra_decls,
            &mut aux_vcs,
            0,
        )
    }

    pub(crate) fn collect_theta_mutated_outer_positions(
        expr: &WireExpr,
        outer_len: usize,
        inner_binders: usize,
        out: &mut BTreeSet<usize>,
    ) {
        let mut alias_stack: Vec<BTreeSet<usize>> = (0..outer_len)
            .map(|p| BTreeSet::from([p]))
            .chain((0..inner_binders).map(|_| BTreeSet::new()))
            .collect();
        Self::collect_theta_mutated_with_aliases(expr, outer_len, &mut alias_stack, None, None, out);
    }

    pub(crate) fn collect_theta_mutated_outer_positions_with_inits(
        &self,
        init_exprs: &[WireExpr],
        step_expr: &WireExpr,
        outer_len: usize,
        out: &mut BTreeSet<usize>,
    ) {
        let mut alias_stack: Vec<BTreeSet<usize>> =
            (0..outer_len).map(|p| BTreeSet::from([p])).collect();
        let mut carrier_aliases = Vec::with_capacity(init_exprs.len());
        for init_e in init_exprs {
            carrier_aliases.push(Self::expr_outer_alias_roots(init_e, &alias_stack));
        }
        alias_stack.extend(carrier_aliases);
        Self::collect_theta_mutated_with_aliases(
            step_expr,
            outer_len,
            &mut alias_stack,
            Some(&self.callee_sigs),
            Some(&self.mut_slice_param_indices),
            out,
        );
    }

    fn expr_outer_alias_roots(
        expr: &WireExpr,
        alias_stack: &[BTreeSet<usize>],
    ) -> BTreeSet<usize> {
        match expr {
            WireExpr::Var(idx) | WireExpr::Dup(idx) => {
                let i = *idx as usize;
                if i < alias_stack.len() {
                    alias_stack[alias_stack.len() - 1 - i].clone()
                } else {
                    BTreeSet::new()
                }
            }
            WireExpr::Gamma(_, t_b, e_b) => {
                let mut r = Self::expr_outer_alias_roots(t_b, alias_stack);
                r.extend(Self::expr_outer_alias_roots(e_b, alias_stack));
                r
            }
            WireExpr::Block(stmts) => stmts
                .last()
                .map(|last| Self::expr_outer_alias_roots(last, alias_stack))
                .unwrap_or_default(),
            WireExpr::Let(v, b) | WireExpr::LetMut(v, b) => {
                let mut sub = alias_stack.to_vec();
                let vr = Self::expr_outer_alias_roots(v, &sub);
                sub.push(vr);
                Self::expr_outer_alias_roots(b, &sub)
            }
            WireExpr::Ret(inner) | WireExpr::RegionScope(_, inner) => {
                Self::expr_outer_alias_roots(inner, alias_stack)
            }
            _ => BTreeSet::new(),
        }
    }

    fn collect_theta_mutated_with_aliases(
        expr: &WireExpr,
        outer_len: usize,
        alias_stack: &mut Vec<BTreeSet<usize>>,
        callee_sigs: Option<&BTreeMap<String, WireFunc>>,
        mut_slice_params: Option<&BTreeSet<usize>>,
        out: &mut BTreeSet<usize>,
    ) {
        match expr {
            WireExpr::AssignMut(target, val, body) => {
                Self::collect_theta_mutated_with_aliases(
                    val,
                    outer_len,
                    alias_stack,
                    callee_sigs,
                    mut_slice_params,
                    out,
                );
                let val_roots = Self::expr_outer_alias_roots(val, alias_stack);
                let t = *target as usize;
                if t < alias_stack.len() {
                    let pos = alias_stack.len() - 1 - t;
                    if pos < outer_len {
                        out.insert(pos);
                    }
                    alias_stack[pos].extend(val_roots);
                }
                Self::collect_theta_mutated_with_aliases(
                    body,
                    outer_len,
                    alias_stack,
                    callee_sigs,
                    mut_slice_params,
                    out,
                );
            }
            WireExpr::Let(v, b) | WireExpr::LetMut(v, b) => {
                Self::collect_theta_mutated_with_aliases(
                    v,
                    outer_len,
                    alias_stack,
                    callee_sigs,
                    mut_slice_params,
                    out,
                );
                let vr = Self::expr_outer_alias_roots(v, alias_stack);
                alias_stack.push(vr);
                Self::collect_theta_mutated_with_aliases(
                    b,
                    outer_len,
                    alias_stack,
                    callee_sigs,
                    mut_slice_params,
                    out,
                );
                alias_stack.pop();
            }
            WireExpr::Gamma(c, t, e) => {
                Self::collect_theta_mutated_with_aliases(
                    c,
                    outer_len,
                    alias_stack,
                    callee_sigs,
                    mut_slice_params,
                    out,
                );
                let mut t_stack = alias_stack.clone();
                Self::collect_theta_mutated_with_aliases(
                    t,
                    outer_len,
                    &mut t_stack,
                    callee_sigs,
                    mut_slice_params,
                    out,
                );
                let mut e_stack = alias_stack.clone();
                Self::collect_theta_mutated_with_aliases(
                    e,
                    outer_len,
                    &mut e_stack,
                    callee_sigs,
                    mut_slice_params,
                    out,
                );
                for (slot, (ts, es)) in alias_stack
                    .iter_mut()
                    .zip(t_stack.into_iter().zip(e_stack))
                {
                    slot.extend(ts);
                    slot.extend(es);
                }
            }
            WireExpr::Block(stmts) => {
                for s in stmts {
                    Self::collect_theta_mutated_with_aliases(
                        s,
                        outer_len,
                        alias_stack,
                        callee_sigs,
                        mut_slice_params,
                        out,
                    );
                }
            }
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                Self::collect_theta_mutated_with_aliases(
                    l,
                    outer_len,
                    alias_stack,
                    callee_sigs,
                    mut_slice_params,
                    out,
                );
                Self::collect_theta_mutated_with_aliases(
                    r,
                    outer_len,
                    alias_stack,
                    callee_sigs,
                    mut_slice_params,
                    out,
                );
            }
            WireExpr::Unary(_, inner)
            | WireExpr::Ret(inner)
            | WireExpr::RegionScope(_, inner)
            | WireExpr::FieldAccess(inner, _) => {
                Self::collect_theta_mutated_with_aliases(
                    inner,
                    outer_len,
                    alias_stack,
                    callee_sigs,
                    mut_slice_params,
                    out,
                );
            }
            WireExpr::Call(callee, args) => {
                if crate::tier0::effect::is_v50_mem_slice_intrinsic(callee)
                    || axiom_codec::v70::is_vec_mut_intrinsic(callee)
                {
                    if let Some(first_arg) = args.first() {
                        out.extend(Self::expr_outer_alias_roots(first_arg, alias_stack));
                    }
                } else if !crate::tier0::effect::is_v50_pure_slice_intrinsic(callee)
                    && !crate::tier0::effect::is_v40_pure_intrinsic(callee)
                    && !crate::tier0::effect::is_v70_collection_intrinsic(callee)
                {
                    if let Some(sig_fn) = callee_sigs.and_then(|sigs| sigs.get(callee)) {
                        if !is_pure_wire_func(sig_fn) {
                            for (a, p_ty) in args.iter().zip(sig_fn.params.iter()) {
                                if matches!(parse_slice_param_type(p_ty), Some((true, _, _))) {
                                    out.extend(Self::expr_outer_alias_roots(a, alias_stack));
                                }
                            }
                        }
                    } else if let Some(mut_slices) = mut_slice_params {
                        for a in args {
                            for root in Self::expr_outer_alias_roots(a, alias_stack) {
                                if mut_slices.contains(&root) {
                                    out.insert(root);
                                }
                            }
                        }
                    }
                }
                for a in args {
                    Self::collect_theta_mutated_with_aliases(
                        a,
                        outer_len,
                        alias_stack,
                        callee_sigs,
                        mut_slice_params,
                        out,
                    );
                }
            }
            WireExpr::Reuse(_, _, args) | WireExpr::RegionAlloc(_, _, args) => {
                for a in args {
                    Self::collect_theta_mutated_with_aliases(
                        a,
                        outer_len,
                        alias_stack,
                        callee_sigs,
                        mut_slice_params,
                        out,
                    );
                }
            }
            WireExpr::DialectOp {
                dialect, op, args, ..
            } => {
                if dialect == "core" && op == "theta" && args.len() >= 2 {
                    let k = args.len() - 2;
                    let mut c_roots = Vec::with_capacity(k);
                    for a in &args[..k] {
                        Self::collect_theta_mutated_with_aliases(
                            a,
                            outer_len,
                            alias_stack,
                            callee_sigs,
                            mut_slice_params,
                            out,
                        );
                        c_roots.push(Self::expr_outer_alias_roots(a, alias_stack));
                    }
                    alias_stack.extend(c_roots);
                    Self::collect_theta_mutated_with_aliases(
                        &args[k],
                        outer_len,
                        alias_stack,
                        callee_sigs,
                        mut_slice_params,
                        out,
                    );
                    Self::collect_theta_mutated_with_aliases(
                        &args[k + 1],
                        outer_len,
                        alias_stack,
                        callee_sigs,
                        mut_slice_params,
                        out,
                    );
                    for _ in 0..k {
                        alias_stack.pop();
                    }
                } else {
                    for a in args {
                        Self::collect_theta_mutated_with_aliases(
                            a,
                            outer_len,
                            alias_stack,
                            callee_sigs,
                            mut_slice_params,
                            out,
                        );
                    }
                }
            }
            _ => {}
        }
    }

    fn merge_ite_term(cond: &SymFormula, t_then: &SymTerm, t_else: &SymTerm) -> SymTerm {
        if t_then == t_else {
            return t_then.clone();
        }
        if let (SymTerm::FuncApp(tag1, args1, s1), SymTerm::FuncApp(tag2, args2, _)) =
            (t_then, t_else)
        {
            if (tag1.starts_with(STRUCT_TAG_PREFIX)
                || tag1.starts_with(RECORD_TAG_PREFIX)
                || tag1.starts_with(SLICE_TAG_PREFIX)
                || tag1.starts_with(VEC_TAG_PREFIX)
                || tag1.starts_with(STR_TAG_PREFIX)
                || tag1 == "__axiom_tuple__")
                && tag1 == tag2
                && args1.len() == args2.len()
            {
                let merged: Vec<SymTerm> = args1
                    .iter()
                    .zip(args2.iter())
                    .map(|(a, b)| Self::merge_ite_term(cond, a, b))
                    .collect();
                return SymTerm::FuncApp(tag1.clone(), merged, *s1);
            }
        }
        SymTerm::Ite(
            Box::new(cond.clone()),
            Box::new(t_then.clone()),
            Box::new(t_else.clone()),
        )
    }

    pub(crate) fn eval_sym_expr_with_mutations(
        &self,
        expr: &WireExpr,
        env: &[SymTerm],
        ret_sort: Option<SmtSort>,
        depth: usize,
    ) -> Result<(SymTerm, Vec<SymTerm>), VcError> {
        let mem_init = SymTerm::Var(
            if ret_sort.is_some() {
                "__mem_post"
            } else {
                "__mem_0"
            }
            .into(),
            SmtSort::ArrayBv64,
        );
        let mut dummy_vcs = Vec::new();
        let (t, next_env, _) = self.eval_sym_expr_stateful(
            expr,
            env,
            &mem_init,
            &SymFormula::True,
            ret_sort,
            false,
            &mut dummy_vcs,
            depth,
        )?;
        Ok((t, next_env))
    }

    fn is_unit_step_plus_one(curr: &SymTerm, next: &SymTerm) -> bool {
        let is_one = |t: &SymTerm| {
            matches!(
                t,
                SymTerm::ConstInt(1) | SymTerm::ConstBv(1, _) | SymTerm::SignedConstBv(1, _)
            )
        };
        match next {
            SymTerm::Add(l, r) => {
                (l.as_ref() == curr && is_one(r)) || (r.as_ref() == curr && is_one(l))
            }
            _ => false,
        }
    }

    fn is_unit_step_minus_one(curr: &SymTerm, next: &SymTerm) -> bool {
        let is_one = |t: &SymTerm| {
            matches!(
                t,
                SymTerm::ConstInt(1) | SymTerm::ConstBv(1, _) | SymTerm::SignedConstBv(1, _)
            )
        };
        matches!(next, SymTerm::Sub(l, r) if l.as_ref() == curr && is_one(r))
    }

    fn is_zero_sym_term(t: &SymTerm) -> bool {
        matches!(
            t,
            SymTerm::ConstInt(0) | SymTerm::ConstBv(0, _) | SymTerm::SignedConstBv(0, _)
        )
    }

    fn term_mentions_any_var(t: &SymTerm, vars: &BTreeSet<String>) -> bool {
        match t {
            SymTerm::Var(n, _) => vars.contains(n),
            SymTerm::Add(l, r)
            | SymTerm::Sub(l, r)
            | SymTerm::Mul(l, r)
            | SymTerm::Div(l, r)
            | SymTerm::Mod(l, r)
            | SymTerm::BitAnd(l, r)
            | SymTerm::BitOr(l, r)
            | SymTerm::BitXor(l, r)
            | SymTerm::Shl(l, r)
            | SymTerm::Shr(l, r) => {
                Self::term_mentions_any_var(l, vars) || Self::term_mentions_any_var(r, vars)
            }
            SymTerm::Neg(e) | SymTerm::BitNot(e) => Self::term_mentions_any_var(e, vars),
            SymTerm::Ite(c, t1, t2) => {
                Self::formula_mentions_any_var(c, vars)
                    || Self::term_mentions_any_var(t1, vars)
                    || Self::term_mentions_any_var(t2, vars)
            }
            SymTerm::FuncApp(_, args, _) => {
                args.iter().any(|a| Self::term_mentions_any_var(a, vars))
            }
            _ => false,
        }
    }

    fn formula_mentions_any_var(f: &SymFormula, vars: &BTreeSet<String>) -> bool {
        match f {
            SymFormula::True | SymFormula::False => false,
            SymFormula::Eq(l, r)
            | SymFormula::Neq(l, r)
            | SymFormula::Lt(l, r)
            | SymFormula::Le(l, r)
            | SymFormula::Gt(l, r)
            | SymFormula::Ge(l, r) => {
                Self::term_mentions_any_var(l, vars) || Self::term_mentions_any_var(r, vars)
            }
            SymFormula::Not(inner) => Self::formula_mentions_any_var(inner, vars),
            SymFormula::And(cs) | SymFormula::Or(cs) => {
                cs.iter().any(|c| Self::formula_mentions_any_var(c, vars))
            }
            SymFormula::Implies(p, q) => {
                Self::formula_mentions_any_var(p, vars) || Self::formula_mentions_any_var(q, vars)
            }
        }
    }

    fn extract_count_up_bound(
        cond: &SymFormula,
        c_arb: &SymTerm,
        arb_var_names: &BTreeSet<String>,
    ) -> Option<(SymTerm, bool)> {
        match cond {
            SymFormula::Lt(l, r)
                if l == c_arb && !Self::term_mentions_any_var(r, arb_var_names) =>
            {
                Some((r.clone(), false))
            }
            SymFormula::Le(l, r)
                if l == c_arb && !Self::term_mentions_any_var(r, arb_var_names) =>
            {
                Some((r.clone(), true))
            }
            SymFormula::Gt(l, r)
                if r == c_arb && !Self::term_mentions_any_var(l, arb_var_names) =>
            {
                Some((l.clone(), false))
            }
            SymFormula::Ge(l, r)
                if r == c_arb && !Self::term_mentions_any_var(l, arb_var_names) =>
            {
                Some((l.clone(), true))
            }
            SymFormula::And(cs) => cs
                .iter()
                .find_map(|sub| Self::extract_count_up_bound(sub, c_arb, arb_var_names)),
            _ => None,
        }
    }

    fn extract_count_down_bound(
        cond: &SymFormula,
        c_arb: &SymTerm,
        arb_var_names: &BTreeSet<String>,
    ) -> Option<SymTerm> {
        match cond {
            SymFormula::Gt(l, r) | SymFormula::Neq(l, r)
                if l == c_arb && !Self::term_mentions_any_var(r, arb_var_names) =>
            {
                Some(r.clone())
            }
            SymFormula::Lt(l, r) | SymFormula::Neq(l, r)
                if r == c_arb && !Self::term_mentions_any_var(l, arb_var_names) =>
            {
                Some(l.clone())
            }
            SymFormula::And(cs) => cs
                .iter()
                .find_map(|sub| Self::extract_count_down_bound(sub, c_arb, arb_var_names)),
            _ => None,
        }
    }

    fn extract_const_u64_bound(term: &SymTerm) -> Option<u64> {
        match term {
            SymTerm::ConstBv(u, _) => Some(*u),
            SymTerm::SignedConstBv(raw, w) => {
                let shift = 64u32.saturating_sub(*w);
                let signed = if *w == 0 {
                    0
                } else {
                    ((*raw << shift) as i64) >> shift
                };
                (signed >= 0).then_some(signed as u64)
            }
            SymTerm::ConstInt(n) if *n >= 0 => Some(*n as u64),
            _ => None,
        }
    }

    fn is_float_plus_zero(a_arb: &SymTerm, a_next: &SymTerm) -> bool {
        match a_next {
            SymTerm::Add(l, r) => {
                (l.as_ref() == a_arb && extract_const_f64_term(r) == Some(0.0))
                    || (r.as_ref() == a_arb && extract_const_f64_term(l) == Some(0.0))
            }
            SymTerm::Sub(l, r) => l.as_ref() == a_arb && extract_const_f64_term(r) == Some(0.0),
            _ => false,
        }
    }

    fn extract_float_additive_delta(a_arb: &SymTerm, a_next: &SymTerm) -> Option<(SymTerm, bool)> {
        match a_next {
            SymTerm::Add(l, r) if l.as_ref() == a_arb => Some((*r.clone(), false)),
            SymTerm::Add(l, r) if r.as_ref() == a_arb => Some((*l.clone(), false)),
            SymTerm::Sub(l, r) if l.as_ref() == a_arb => {
                Some((SymTerm::Neg(r.clone()), false))
            }
            SymTerm::Ite(_, t1, t2) if t1.as_ref() == a_arb => {
                let (d, _) = Self::extract_float_additive_delta(a_arb, t2)?;
                Some((d, true))
            }
            SymTerm::Ite(_, t1, t2) if t2.as_ref() == a_arb => {
                let (d, _) = Self::extract_float_additive_delta(a_arb, t1)?;
                Some((d, true))
            }
            _ => None,
        }
    }

    fn callee_ensures_const_fp_bounds(&self, callee: &str) -> (Option<f64>, Option<f64>) {
        let Some(sig) = self.callee_sigs.get(callee) else {
            return (None, None);
        };
        let mut lo: Option<f64> = None;
        let mut hi: Option<f64> = None;
        let mut upd_lo = |v: f64| {
            lo = Some(lo.map_or(v, |c| c.max(v)));
        };
        let mut upd_hi = |v: f64| {
            hi = Some(hi.map_or(v, |c| c.min(v)));
        };
        fn visit_ens(
            e: &WireExpr,
            upd_lo: &mut dyn FnMut(f64),
            upd_hi: &mut dyn FnMut(f64),
        ) {
            let expr_const = |x: &WireExpr| -> Option<f64> {
                match x {
                    WireExpr::ConstF64(b) => {
                        let v = f64::from_bits(*b);
                        v.is_finite().then_some(v)
                    }
                    WireExpr::ConstI64(n) => Some(*n as f64),
                    WireExpr::ConstU64(u) => Some(*u as f64),
                    WireExpr::Unary(op, inner) if op == "-" => match inner.as_ref() {
                        WireExpr::ConstF64(b) => {
                            let v = -f64::from_bits(*b);
                            v.is_finite().then_some(v)
                        }
                        WireExpr::ConstI64(n) => Some(-(*n as f64)),
                        _ => None,
                    },
                    _ => None,
                }
            };
            match e {
                WireExpr::Binary(op, l, r) if op == "&&" || op == "and" => {
                    visit_ens(l, upd_lo, upd_hi);
                    visit_ens(r, upd_lo, upd_hi);
                }
                WireExpr::Le(l, r) => {
                    if matches!(l.as_ref(), WireExpr::FreeVar(n) if n == "ret") {
                        if let Some(c) = expr_const(r) {
                            upd_hi(c);
                        }
                    } else if matches!(r.as_ref(), WireExpr::FreeVar(n) if n == "ret") {
                        if let Some(c) = expr_const(l) {
                            upd_lo(c);
                        }
                    }
                }
                WireExpr::Binary(op, l, r) => match op.as_str() {
                    ">=" | ">" => {
                        if matches!(l.as_ref(), WireExpr::FreeVar(n) if n == "ret") {
                            if let Some(c) = expr_const(r) {
                                upd_lo(c);
                            }
                        } else if matches!(r.as_ref(), WireExpr::FreeVar(n) if n == "ret") {
                            if let Some(c) = expr_const(l) {
                                upd_hi(c);
                            }
                        }
                    }
                    "<=" | "<" => {
                        if matches!(l.as_ref(), WireExpr::FreeVar(n) if n == "ret") {
                            if let Some(c) = expr_const(r) {
                                upd_hi(c);
                            }
                        } else if matches!(r.as_ref(), WireExpr::FreeVar(n) if n == "ret") {
                            if let Some(c) = expr_const(l) {
                                upd_lo(c);
                            }
                        }
                    }
                    _ => {}
                },
                _ => {}
            }
        }
        for ens in &sig.ensures {
            visit_ens(ens, &mut upd_lo, &mut upd_hi);
        }
        (lo, hi)
    }

    fn static_fp_half_bounds(
        &self,
        t: &SymTerm,
        var_map: &BTreeMap<String, (Option<f64>, Option<f64>)>,
    ) -> (Option<f64>, Option<f64>) {
        if let Some(c) = extract_const_f64_term(t) {
            return (Some(c), Some(c));
        }
        match t {
            SymTerm::Var(name, _) => var_map.get(name).copied().unwrap_or((None, None)),
            SymTerm::Neg(e) => {
                let (lo, hi) = self.static_fp_half_bounds(e, var_map);
                (hi.map(|v| -v), lo.map(|v| -v))
            }
            SymTerm::Ite(_, t1, t2) => {
                let (l1, h1) = self.static_fp_half_bounds(t1, var_map);
                let (l2, h2) = self.static_fp_half_bounds(t2, var_map);
                (
                    l1.zip(l2).map(|(a, b)| a.min(b)),
                    h1.zip(h2).map(|(a, b)| a.max(b)),
                )
            }
            SymTerm::Add(l, r) => {
                let (l1, h1) = self.static_fp_half_bounds(l, var_map);
                let (l2, h2) = self.static_fp_half_bounds(r, var_map);
                let lo = l1
                    .zip(l2)
                    .map(|(a, b)| a + b)
                    .filter(|v| v.is_finite() && v.abs() <= 1e30);
                let hi = h1
                    .zip(h2)
                    .map(|(a, b)| a + b)
                    .filter(|v| v.is_finite() && v.abs() <= 1e30);
                (lo, hi)
            }
            SymTerm::Sub(l, r) => {
                let (l1, h1) = self.static_fp_half_bounds(l, var_map);
                let (l2, h2) = self.static_fp_half_bounds(r, var_map);
                let lo = l1
                    .zip(h2)
                    .map(|(a, b)| a - b)
                    .filter(|v| v.is_finite() && v.abs() <= 1e30);
                let hi = h1
                    .zip(l2)
                    .map(|(a, b)| a - b)
                    .filter(|v| v.is_finite() && v.abs() <= 1e30);
                (lo, hi)
            }
            SymTerm::Mul(l, r) => {
                let (Some(l1), Some(h1)) = self.static_fp_half_bounds(l, var_map) else {
                    return (None, None);
                };
                let (Some(l2), Some(h2)) = self.static_fp_half_bounds(r, var_map) else {
                    return (None, None);
                };
                let p = [l1 * l2, l1 * h2, h1 * l2, h1 * h2];
                if p.iter().any(|v| !v.is_finite() || v.abs() > 1e30) {
                    return (None, None);
                }
                let mut lo = p.iter().copied().fold(f64::INFINITY, f64::min);
                let hi = p.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                if l == r && l1 <= 0.0 && h1 >= 0.0 {
                    lo = 0.0;
                }
                (Some(lo), Some(hi))
            }
            SymTerm::Div(l, r) => {
                let (Some(l1), Some(h1)) = self.static_fp_half_bounds(l, var_map) else {
                    return (None, None);
                };
                let (Some(l2), Some(h2)) = self.static_fp_half_bounds(r, var_map) else {
                    return (None, None);
                };
                if l2 <= 0.0 && h2 >= 0.0 {
                    return (None, None);
                }
                let p = [l1 / l2, l1 / h2, h1 / l2, h1 / h2];
                if p.iter().any(|v| !v.is_finite() || v.abs() > 1e30) {
                    return (None, None);
                }
                (
                    Some(p.iter().copied().fold(f64::INFINITY, f64::min)),
                    Some(p.iter().copied().fold(f64::NEG_INFINITY, f64::max)),
                )
            }
            SymTerm::FuncApp(name, args, _) => match name.as_str() {
                FP_ABS_FN if args.len() == 1 => {
                    let (lo, hi) = self.static_fp_half_bounds(&args[0], var_map);
                    match (lo, hi) {
                        (Some(l), Some(h)) if l >= 0.0 => (Some(l), Some(h)),
                        (Some(l), Some(h)) if h <= 0.0 => (Some(-h), Some(-l)),
                        (Some(l), Some(h)) => (Some(0.0), Some((-l).max(h))),
                        _ => (Some(0.0), None),
                    }
                }
                FP_MIN_FN if args.len() == 2 => {
                    let (l1, h1) = self.static_fp_half_bounds(&args[0], var_map);
                    let (l2, h2) = self.static_fp_half_bounds(&args[1], var_map);
                    let lo = l1.zip(l2).map(|(a, b)| a.min(b));
                    let hi = match (h1, h2) {
                        (Some(a), Some(b)) => Some(a.min(b)),
                        (Some(a), None) => Some(a),
                        (None, Some(b)) => Some(b),
                        (None, None) => None,
                    };
                    (lo, hi)
                }
                FP_MAX_FN if args.len() == 2 => {
                    let (l1, h1) = self.static_fp_half_bounds(&args[0], var_map);
                    let (l2, h2) = self.static_fp_half_bounds(&args[1], var_map);
                    let lo = match (l1, l2) {
                        (Some(a), Some(b)) => Some(a.max(b)),
                        (Some(a), None) => Some(a),
                        (None, Some(b)) => Some(b),
                        (None, None) => None,
                    };
                    let hi = h1.zip(h2).map(|(a, b)| a.max(b));
                    (lo, hi)
                }
                FP_FLOOR_FN if args.len() == 1 => {
                    let (lo, hi) = self.static_fp_half_bounds(&args[0], var_map);
                    (lo.map(f64::floor), hi.map(f64::floor))
                }
                FP_SQRT_FN if args.len() == 1 => {
                    let (_, hi) = self.static_fp_half_bounds(&args[0], var_map);
                    (
                        Some(0.0),
                        hi.filter(|&h| h >= 0.0).map(|h| h.sqrt() * 1.000_976_562_5),
                    )
                }
                FP_FMA_FN if args.len() == 3 => {
                    let prod = SymTerm::Mul(Box::new(args[0].clone()), Box::new(args[1].clone()));
                    let sum = SymTerm::Add(Box::new(prod), Box::new(args[2].clone()));
                    self.static_fp_half_bounds(&sum, var_map)
                }
                FP_F32_TO_F64_FN | FP_F64_TO_F32_FN if args.len() == 1 => {
                    self.static_fp_half_bounds(&args[0], var_map)
                }
                "__axiom_sin_f64" | "__axiom_sin_f32" | "__axiom_cos_f64" | "__axiom_cos_f32" => {
                    (Some(-1.0), Some(1.0))
                }
                "__axiom_exp_f64" | "__axiom_exp_f32" if args.len() == 1 => {
                    let (_, hi) = self.static_fp_half_bounds(&args[0], var_map);
                    let exp_hi = hi.and_then(|h| {
                        if h <= 0.0 {
                            Some(1.0)
                        } else if h <= 80.0 {
                            let v = h.exp() * 1.001_953_125;
                            (v.is_finite() && v <= 1e30).then_some(v)
                        } else {
                            None
                        }
                    });
                    (Some(0.0), exp_hi)
                }
                "__axiom_rsqrt_f64" | "__axiom_rsqrt_f32" if args.len() == 1 => {
                    let (lo, _) = self.static_fp_half_bounds(&args[0], var_map);
                    let rsqrt_hi = lo.and_then(|l| {
                        if l >= 1.0 {
                            Some(1.0)
                        } else if l > 0.0 {
                            let v = (1.0 / l.sqrt()) * 1.001_953_125;
                            (v.is_finite() && v <= 1e30).then_some(v)
                        } else {
                            None
                        }
                    });
                    (Some(0.0), rsqrt_hi)
                }
                other => self.callee_ensures_const_fp_bounds(other),
            },
            _ => (None, None),
        }
    }

    fn ceil_dyadic_fp(val: f64, max_mag: f64) -> f64 {
        let scale = if max_mag <= 65_536.0 {
            256.0
        } else {
            let exp = max_mag.abs().log2().ceil() as i32;
            2.0_f64.powi(16 - exp)
        };
        if scale > 0.0 && scale.is_finite() {
            (val * scale).ceil() / scale
        } else {
            val.ceil()
        }
    }

    fn floor_dyadic_fp(val: f64, max_mag: f64) -> f64 {
        let scale = if max_mag <= 65_536.0 {
            256.0
        } else {
            let exp = max_mag.abs().log2().ceil() as i32;
            2.0_f64.powi(16 - exp)
        };
        if scale > 0.0 && scale.is_finite() {
            (val * scale).floor() / scale
        } else {
            val.floor()
        }
    }

    fn build_binary_search_invariant_formula(
        &self,
        init_leaves: &[SymTerm],
        arb_leaves: &[SymTerm],
        next_leaves: &[SymTerm],
        cond_arb: &SymFormula,
        target_leaves: &[SymTerm],
    ) -> Option<SymFormula> {
        fn find_lt_pair(f: &SymFormula, arb_leaves: &[SymTerm]) -> Option<(usize, usize)> {
            match f {
                SymFormula::Lt(l, r) | SymFormula::Gt(r, l) => {
                    let li = arb_leaves.iter().position(|a| a == l)?;
                    let ri = arb_leaves.iter().position(|a| a == r)?;
                    (li != ri).then_some((li, ri))
                }
                SymFormula::And(cs) => cs.iter().find_map(|c| find_lt_pair(c, arb_leaves)),
                _ => None,
            }
        }
        let (lo_idx, hi_idx) = find_lt_pair(cond_arb, arb_leaves)?;
        let sort = infer_term_sort(&arb_leaves[lo_idx])?;
        if !sort.is_bv_sort() || infer_term_sort(&arb_leaves[hi_idx]) != Some(sort) {
            return None;
        }
        let lo_init = coerce_term_to_sort(&init_leaves[lo_idx], sort);
        let hi_init = coerce_term_to_sort(&init_leaves[hi_idx], sort);
        let lo_tgt = coerce_term_to_sort(&target_leaves[lo_idx], sort);
        let hi_tgt = coerce_term_to_sort(&target_leaves[hi_idx], sort);

        let range_ok = SymFormula::Le(lo_init.clone(), lo_tgt.clone())
            .and(SymFormula::Le(lo_tgt.clone(), hi_tgt.clone()))
            .and(SymFormula::Le(hi_tgt, hi_init.clone()));
        let mut inv = SymFormula::Le(lo_init.clone(), hi_init.clone())
            .implies(range_ok)
            .and(
                SymFormula::Lt(hi_init.clone(), lo_init.clone()).implies(
                    SymFormula::Eq(lo_tgt, lo_init).and(SymFormula::Eq(
                        coerce_term_to_sort(&target_leaves[hi_idx], sort),
                        hi_init.clone(),
                    )),
                ),
            );

        for idx in 0..arb_leaves.len() {
            if idx == lo_idx || idx == hi_idx {
                continue;
            }
            let a_sort = infer_term_sort(&arb_leaves[idx]).unwrap_or(sort);
            if a_sort.is_array_sort() {
                if next_leaves[idx] == arb_leaves[idx] {
                    inv = inv.and(SymFormula::Eq(
                        target_leaves[idx].clone(),
                        init_leaves[idx].clone(),
                    ));
                }
                continue;
            }
            if next_leaves[idx] == arb_leaves[idx] {
                let ai = coerce_term_to_sort(&init_leaves[idx], a_sort);
                let at = coerce_term_to_sort(&target_leaves[idx], a_sort);
                inv = inv.and(SymFormula::Eq(at, ai));
            } else if a_sort == sort {
                let ai = coerce_term_to_sort(&init_leaves[idx], sort);
                let at = coerce_term_to_sort(&target_leaves[idx], sort);
                if ai == hi_init || Self::is_zero_sym_term(&ai) {
                    inv = inv.and(SymFormula::Le(at, hi_init.clone()));
                }
            }
        }
        Some(inv)
    }

    #[allow(clippy::too_many_arguments)]
    fn build_state_invariant_formula(
        &self,
        init_leaves: &[SymTerm],
        arb_leaves: &[SymTerm],
        next_leaves: &[SymTerm],
        cond_arb: &SymFormula,
        arb_var_names: &BTreeSet<String>,
        target_leaves: &[SymTerm],
    ) -> Option<SymFormula> {
        if init_leaves.is_empty()
            || init_leaves.len() != arb_leaves.len()
            || arb_leaves.len() != next_leaves.len()
            || arb_leaves.len() != target_leaves.len()
        {
            return None;
        }

        // Identify primary progressing counter leaf `idx_c` (supporting compound `&&` guards!)
        let mut counter_info: Option<(usize, bool, SymTerm, bool)> = None;
        for idx in 0..arb_leaves.len() {
            let c_arb = &arb_leaves[idx];
            let c_next = &next_leaves[idx];
            if Self::is_unit_step_plus_one(c_arb, c_next) {
                if let Some((bound, incl)) =
                    Self::extract_count_up_bound(cond_arb, c_arb, arb_var_names)
                {
                    counter_info = Some((idx, true, bound, incl));
                    break;
                }
            } else if Self::is_unit_step_minus_one(c_arb, c_next) {
                if let Some(bound) = Self::extract_count_down_bound(cond_arb, c_arb, arb_var_names)
                {
                    counter_info = Some((idx, false, bound, false));
                    break;
                }
            }
        }

        let Some((c_idx, is_count_up, raw_bound, inclusive_le)) = counter_info else {
            if let Some(bs_inv) = self.build_binary_search_invariant_formula(
                init_leaves,
                arb_leaves,
                next_leaves,
                cond_arb,
                target_leaves,
            ) {
                return Some(bs_inv);
            }
            // Generalized symbolic/large-bound variable-step count-up range invariant
            // (e.g., line/token scanners `pos = 0; pos < n; if line_end < n then line_end + 1 else n`).
            // Keep small constant-bound non-unit loops on exact bounded unrolling.
            let has_modified_float = arb_leaves.iter().enumerate().any(|(i, a)| {
                infer_term_sort(a).is_some_and(|s| s.is_float()) && next_leaves[i] != *a
            });
            if !has_modified_float {
                for idx in 0..arb_leaves.len() {
                    let c_arb = &arb_leaves[idx];
                    let c_next = &next_leaves[idx];
                    if c_next == c_arb {
                        continue;
                    }
                    let c_sort =
                        infer_term_sort(c_arb).unwrap_or_else(|| self.default_scalar_sort());
                    if !(c_sort.is_bv_sort() || c_sort == SmtSort::Int) {
                        continue;
                    }
                    if let Some((raw_bound, inclusive_le)) =
                        Self::extract_count_up_bound(cond_arb, c_arb, arb_var_names)
                    {
                        if Self::extract_const_u64_bound(&raw_bound)
                            .is_some_and(|b| b <= THETA_UNROLL_BOUND as u64)
                        {
                            continue;
                        }
                        let one_c = coerce_term_to_sort(&SymTerm::ConstInt(1), c_sort);
                        let eff_bound = if inclusive_le {
                            SymTerm::Add(
                                Box::new(coerce_term_to_sort(&raw_bound, c_sort)),
                                Box::new(one_c),
                            )
                        } else {
                            coerce_term_to_sort(&raw_bound, c_sort)
                        };
                        let init_c = coerce_term_to_sort(&init_leaves[idx], c_sort);
                        let tgt_c = coerce_term_to_sort(&target_leaves[idx], c_sort);
                        let mut inv = SymFormula::Le(init_c.clone(), eff_bound.clone())
                            .implies(
                                SymFormula::Le(init_c.clone(), tgt_c.clone())
                                    .and(SymFormula::Le(tgt_c.clone(), eff_bound.clone())),
                            )
                            .and(
                                SymFormula::Lt(eff_bound, init_c.clone())
                                    .implies(SymFormula::Eq(tgt_c, init_c)),
                            );
                        for j in 0..arb_leaves.len() {
                            if j == idx || next_leaves[j] != arb_leaves[j] {
                                continue;
                            }
                            let a_sort = infer_term_sort(&arb_leaves[j])
                                .unwrap_or_else(|| self.default_scalar_sort());
                            if a_sort.is_array_sort() {
                                inv = inv.and(SymFormula::Eq(
                                    target_leaves[j].clone(),
                                    init_leaves[j].clone(),
                                ));
                            } else {
                                let ai = coerce_term_to_sort(&init_leaves[j], a_sort);
                                let at = coerce_term_to_sort(&target_leaves[j], a_sort);
                                inv = inv.and(SymFormula::Eq(at.clone(), ai));
                                if a_sort.is_float() {
                                    inv = inv.and(fp_is_finite_formula(at));
                                }
                            }
                        }
                        return Some(inv);
                    }
                }
            }
            return None;
        };
        let c_init = &init_leaves[c_idx];
        let c_arb = &arb_leaves[c_idx];
        let c_tgt = &target_leaves[c_idx];
        let c_sort = infer_term_sort(c_arb).unwrap_or_else(|| self.default_scalar_sort());
        let one_c = coerce_term_to_sort(&SymTerm::ConstInt(1), c_sort);
        let two_c = coerce_term_to_sort(&SymTerm::ConstInt(2), c_sort);
        let has_compound_early_exit = matches!(cond_arb, SymFormula::And(_));
        let const_up_budget: Option<u64> = if is_count_up {
            let raw_b_upper = Self::extract_const_u64_bound(&raw_bound).or_else(|| {
                if let SymTerm::Var(vn, SmtSort::BitVec(64)) = &raw_bound {
                    if vn.starts_with("len__param_") {
                        return Some(MAX_SLICE_ELEMENTS);
                    }
                }
                None
            });
            raw_b_upper.map(|b_val| {
                let i_val = Self::extract_const_u64_bound(c_init).unwrap_or(0);
                let eff = if inclusive_le {
                    b_val.saturating_add(1)
                } else {
                    b_val
                };
                eff.saturating_sub(i_val)
            })
        } else {
            None
        };

        let mut inv = if is_count_up {
            let eff_bound = if inclusive_le {
                SymTerm::Add(
                    Box::new(coerce_term_to_sort(&raw_bound, c_sort)),
                    Box::new(one_c.clone()),
                )
            } else {
                coerce_term_to_sort(&raw_bound, c_sort)
            };
            let init_coerced = coerce_term_to_sort(c_init, c_sort);
            let tgt_coerced = coerce_term_to_sort(c_tgt, c_sort);
            SymFormula::Le(init_coerced.clone(), eff_bound.clone())
                .implies(
                    SymFormula::Le(init_coerced.clone(), tgt_coerced.clone())
                        .and(SymFormula::Le(tgt_coerced.clone(), eff_bound.clone())),
                )
                .and(
                    SymFormula::Lt(eff_bound, init_coerced.clone())
                        .implies(SymFormula::Eq(tgt_coerced, init_coerced)),
                )
        } else {
            let bound_coerced = coerce_term_to_sort(&raw_bound, c_sort);
            let init_coerced = coerce_term_to_sort(c_init, c_sort);
            let tgt_coerced = coerce_term_to_sort(c_tgt, c_sort);
            SymFormula::Le(bound_coerced.clone(), init_coerced.clone())
                .implies(
                    SymFormula::Le(bound_coerced.clone(), tgt_coerced.clone())
                        .and(SymFormula::Le(tgt_coerced.clone(), init_coerced.clone())),
                )
                .and(
                    SymFormula::Lt(init_coerced.clone(), bound_coerced)
                        .implies(SymFormula::Eq(tgt_coerced, init_coerced)),
                )
        };

        // Pre-compute joint convex/clamped float carrier intervals via Kleene fixed-point
        let float_indices: Vec<usize> = (0..arb_leaves.len())
            .filter(|&i| {
                i != c_idx && infer_term_sort(&arb_leaves[i]).is_some_and(|s| s.is_float())
            })
            .collect();
        let mut fp_box_bounds: BTreeMap<usize, (f64, f64)> = BTreeMap::new();
        if !float_indices.is_empty() {
            let mut init_boxes: BTreeMap<usize, (f64, f64)> = BTreeMap::new();
            let empty_map = BTreeMap::new();
            for &fi in &float_indices {
                if let (Some(lo), Some(hi)) = self.static_fp_half_bounds(&init_leaves[fi], &empty_map)
                {
                    init_boxes.insert(fi, (lo, hi));
                }
            }
            // Collect finite float constant thresholds from init & next leaves for Cousot threshold widening
            fn collect_sym_fp_thresholds(t: &SymTerm, out: &mut Vec<f64>) {
                if let Some(c) = extract_const_f64_term(t) {
                    if c.is_finite() && c.abs() <= 1e30 {
                        out.push(c);
                    }
                }
                match t {
                    SymTerm::Add(l, r)
                    | SymTerm::Sub(l, r)
                    | SymTerm::Mul(l, r)
                    | SymTerm::Div(l, r)
                    | SymTerm::Mod(l, r)
                    | SymTerm::BitAnd(l, r)
                    | SymTerm::BitOr(l, r)
                    | SymTerm::BitXor(l, r)
                    | SymTerm::Shl(l, r)
                    | SymTerm::Shr(l, r) => {
                        collect_sym_fp_thresholds(l, out);
                        collect_sym_fp_thresholds(r, out);
                    }
                    SymTerm::Neg(e) | SymTerm::BitNot(e) => collect_sym_fp_thresholds(e, out),
                    SymTerm::Ite(_, t1, t2) => {
                        collect_sym_fp_thresholds(t1, out);
                        collect_sym_fp_thresholds(t2, out);
                    }
                    SymTerm::FuncApp(_, args, _) => {
                        for a in args {
                            collect_sym_fp_thresholds(a, out);
                        }
                    }
                    _ => {}
                }
            }

            let mut thresholds: Vec<f64> = Vec::new();
            for &(ilo, ihi) in init_boxes.values() {
                thresholds.push(ilo);
                thresholds.push(ihi);
            }
            for &fi in &float_indices {
                collect_sym_fp_thresholds(&next_leaves[fi], &mut thresholds);
            }
            // Also compute global convex hull [min_init, max_init] for bisection-style coupled carriers
            let hull = if init_boxes.len() >= 2 {
                let gl = init_boxes
                    .values()
                    .map(|(l, _)| *l)
                    .fold(f64::INFINITY, f64::min);
                let gh = init_boxes
                    .values()
                    .map(|(_, h)| *h)
                    .fold(f64::NEG_INFINITY, f64::max);
                thresholds.push(gl);
                thresholds.push(gh);
                Some((gl, gh))
            } else {
                None
            };
            thresholds.sort_by(|a, b| a.total_cmp(b));
            thresholds.dedup_by(|a, b| a.to_bits() == b.to_bits());

            let mut cand_var_map: BTreeMap<String, (Option<f64>, Option<f64>)> = BTreeMap::new();
            for &fi in &float_indices {
                if let (SymTerm::Var(vname, _), Some(&(ilo, ihi))) =
                    (&arb_leaves[fi], init_boxes.get(&fi))
                {
                    cand_var_map.insert(vname.clone(), (Some(ilo), Some(ihi)));
                }
            }
            for round in 0..5 {
                let mut changed = false;
                for &fi in &float_indices {
                    let SymTerm::Var(vname, _) = &arb_leaves[fi] else {
                        continue;
                    };
                    let Some((cur_lo, cur_hi)) =
                        cand_var_map.get(vname).and_then(|&(a, b)| a.zip(b))
                    else {
                        continue;
                    };
                    let (n_lo, n_hi) = self.static_fp_half_bounds(&next_leaves[fi], &cand_var_map);
                    match (n_lo, n_hi) {
                        (Some(nl), Some(nh)) if nl >= cur_lo && nh <= cur_hi => {}
                        (Some(nl), Some(nh))
                            if nl.is_finite() && nh.is_finite() && nl.abs() <= 1e30 && nh.abs() <= 1e30 =>
                        {
                            let (new_lo, new_hi) = if round == 0 {
                                (cur_lo.min(nl), cur_hi.max(nh))
                            } else {
                                let w_lo = if nl < cur_lo {
                                    thresholds
                                        .iter()
                                        .rev()
                                        .copied()
                                        .find(|&t| t <= nl && t < cur_lo)
                                        .unwrap_or(nl)
                                } else {
                                    cur_lo
                                };
                                let w_hi = if nh > cur_hi {
                                    thresholds
                                        .iter()
                                        .copied()
                                        .find(|&t| t >= nh && t > cur_hi)
                                        .unwrap_or(nh)
                                } else {
                                    cur_hi
                                };
                                (w_lo, w_hi)
                            };
                            cand_var_map.insert(vname.clone(), (Some(new_lo), Some(new_hi)));
                            changed = true;
                        }
                        _ => {
                            if let Some((gl, gh)) = hull {
                                if cur_lo > gl || cur_hi < gh {
                                    cand_var_map.insert(vname.clone(), (Some(gl), Some(gh)));
                                    changed = true;
                                }
                            }
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            // Admit ONLY carriers whose intervals form a genuine inductive post-fixpoint!
            for &fi in &float_indices {
                if let SymTerm::Var(vname, _) = &arb_leaves[fi] {
                    if let Some((Some(lo), Some(hi))) = cand_var_map.get(vname).copied() {
                        let (n_lo, n_hi) =
                            self.static_fp_half_bounds(&next_leaves[fi], &cand_var_map);
                        if let (Some(nl), Some(nh)) = (n_lo, n_hi) {
                            if nl >= lo && nh <= hi {
                                fp_box_bounds.insert(fi, (lo, hi));
                            }
                        }
                    }
                }
            }
        }

        // Synthesize relational invariants for auxiliary accumulators / unchanged variables
        for idx in 0..arb_leaves.len() {
            if idx == c_idx {
                continue;
            }
            let a_init = &init_leaves[idx];
            let a_arb = &arb_leaves[idx];
            let a_next = &next_leaves[idx];
            let a_tgt = &target_leaves[idx];
            let a_sort = infer_term_sort(a_arb).unwrap_or_else(|| self.default_scalar_sort());
            if a_sort.is_array_sort() {
                if a_next == a_arb {
                    inv = inv.and(SymFormula::Eq(a_tgt.clone(), a_init.clone()));
                }
                continue;
            }
            let a_init_c = coerce_term_to_sort(a_init, a_sort);
            let a_tgt_c = coerce_term_to_sort(a_tgt, a_sort);

            if a_sort.is_float() {
                if a_next == a_arb || Self::is_float_plus_zero(a_arb, a_next) {
                    inv = inv
                        .and(fp_is_finite_formula(a_tgt_c.clone()))
                        .and(SymFormula::Eq(a_tgt_c, a_init_c));
                } else if let Some(&(lo, hi)) = fp_box_bounds.get(&idx) {
                    inv = inv
                        .and(fp_is_finite_formula(a_tgt_c.clone()))
                        .and(SymFormula::Ge(
                            a_tgt_c.clone(),
                            fp_const_from_f64(lo, a_sort),
                        ))
                        .and(SymFormula::Le(a_tgt_c, fp_const_from_f64(hi, a_sort)));
                } else if let (Some(budget), Some((delta_term, _is_cond)), true) = (
                    const_up_budget.filter(|&b| b <= MAX_SLICE_ELEMENTS),
                    Self::extract_float_additive_delta(a_arb, a_next),
                    Self::is_zero_sym_term(c_init),
                ) {
                    // Step-indexed dyadic/pow2 envelope for bounded-step accumulation (`acc + d`)
                    let empty_map = BTreeMap::new();
                    let (Some(i_lo), Some(i_hi)) = self.static_fp_half_bounds(a_init, &empty_map)
                    else {
                        return None;
                    };
                    let mut known_map: BTreeMap<String, (Option<f64>, Option<f64>)> =
                        BTreeMap::new();
                    for (&fi, &(blo, bhi)) in &fp_box_bounds {
                        if let SymTerm::Var(vn, _) = &arb_leaves[fi] {
                            known_map.insert(vn.clone(), (Some(blo), Some(bhi)));
                        }
                    }
                    let (Some(d_lo), Some(d_hi)) =
                        self.static_fp_half_bounds(&delta_term, &known_map)
                    else {
                        return None;
                    };
                    let est_max = (i_hi.abs() + d_hi.abs().max(d_lo.abs()) * (budget as f64)).max(1.0);
                    if !est_max.is_finite() || est_max > 1e30 {
                        return None;
                    }
                    let use_pow2 = budget > 65_536 && c_sort == SmtSort::BitVec(64);
                    if use_pow2 {
                        // Zero-shift IEEE-754 mantissa-step envelope (`O(1)` Z3 bit-blasting without `to_fp_unsigned` or `fp.mul`):
                        // U64(k) = to_fp_64((bias + s_exp + 26) << 52 + (k << 26)) = 2^(s_exp + 26) + 2^s_exp * k
                        // U32(k) = to_fp_32((bias + s_exp + 23) << 23 + k[31:0])
                        let max_mag = i_lo
                            .abs()
                            .max(i_hi.abs())
                            .max(d_lo.abs())
                            .max(d_hi.abs())
                            .max(1.0);
                        let s_exp = max_mag.log2().ceil() as i32;
                        let step_bv = coerce_term_to_sort(c_tgt, SmtSort::BitVec(64));
                        let env_ub = if a_sort == SmtSort::Float32 {
                            if s_exp > 90 {
                                return None;
                            }
                            let biased = (127 + s_exp + 23) as u32;
                            let base_bits32 = (biased << 23) as u64;
                            SymTerm::FuncApp(
                                FP32_STEP_ENV_FN.into(),
                                vec![SymTerm::ConstBv(base_bits32, 32), step_bv],
                                SmtSort::Float32,
                            )
                        } else {
                            if s_exp > 950 {
                                return None;
                            }
                            let biased = (1023 + s_exp + 26) as u64;
                            let base_bits64 = biased << 52;
                            SymTerm::FuncApp(
                                FP64_STEP_ENV_FN.into(),
                                vec![SymTerm::ConstBv(base_bits64, 64), step_bv],
                                SmtSort::Float64,
                            )
                        };
                        inv = inv
                            .and(fp_is_finite_formula(a_tgt_c.clone()))
                            .and(SymFormula::Ge(
                                a_tgt_c.clone(),
                                SymTerm::Neg(Box::new(env_ub.clone())),
                            ))
                            .and(SymFormula::Le(a_tgt_c, env_ub));
                        continue;
                    }
                    let i_lo_d = Self::floor_dyadic_fp(i_lo, est_max);
                    let i_hi_d = Self::ceil_dyadic_fp(i_hi, est_max);
                    let step_fp = c_tgt.clone();
                    inv = inv.and(fp_is_finite_formula(a_tgt_c.clone()));
                    if d_lo >= 0.0 {
                        inv = inv.and(SymFormula::Ge(
                            a_tgt_c.clone(),
                            fp_const_from_f64(i_lo_d, a_sort),
                        ));
                    } else {
                        let slope_down = Self::ceil_dyadic_fp(-d_lo, est_max);
                        let lb_expr = SymTerm::Sub(
                            Box::new(fp_const_from_f64(i_lo_d, a_sort)),
                            Box::new(SymTerm::Mul(
                                Box::new(fp_const_from_f64(slope_down, a_sort)),
                                Box::new(step_fp.clone()),
                            )),
                        );
                        inv = inv.and(SymFormula::Ge(a_tgt_c.clone(), lb_expr));
                    }
                    if d_hi <= 0.0 {
                        inv = inv.and(SymFormula::Le(a_tgt_c, fp_const_from_f64(i_hi_d, a_sort)));
                    } else {
                        let slope_up = Self::ceil_dyadic_fp(d_hi, est_max);
                        let ub_expr = SymTerm::Add(
                            Box::new(fp_const_from_f64(i_hi_d, a_sort)),
                            Box::new(SymTerm::Mul(
                                Box::new(fp_const_from_f64(slope_up, a_sort)),
                                Box::new(step_fp),
                            )),
                        );
                        inv = inv.and(SymFormula::Le(a_tgt_c, ub_expr));
                    }
                } else {
                    // Modified float carrier without sound finite invariant: fall back to bounded unroll if <= 32
                    return None;
                }
                continue;
            }

            if a_sort == SmtSort::Bool {
                if a_next == a_arb {
                    inv = inv.and(SymFormula::Eq(a_tgt_c, a_init_c));
                }
                continue;
            }

            if a_next == a_arb {
                inv = inv.and(SymFormula::Eq(a_tgt_c, a_init_c));
            } else if is_count_up && a_sort == c_sort && !has_compound_early_exit {
                let delta_steps = SymTerm::Sub(
                    Box::new(coerce_term_to_sort(c_tgt, a_sort)),
                    Box::new(coerce_term_to_sort(c_init, a_sort)),
                );
                if let SymTerm::Add(l, r) = a_next {
                    let added = if l.as_ref() == a_arb {
                        Some(r.as_ref())
                    } else if r.as_ref() == a_arb {
                        Some(l.as_ref())
                    } else {
                        None
                    };
                    if let Some(inc_term) = added {
                        if !Self::term_mentions_any_var(inc_term, arb_var_names) {
                            let inc_c = coerce_term_to_sort(inc_term, a_sort);
                            let expected = SymTerm::Add(
                                Box::new(a_init_c),
                                Box::new(SymTerm::Mul(Box::new(delta_steps), Box::new(inc_c))),
                            );
                            inv = inv.and(SymFormula::Eq(a_tgt_c, expected));
                        } else if inc_term == c_arb && Self::is_zero_sym_term(c_init) {
                            let ct = coerce_term_to_sort(c_tgt, a_sort);
                            let tri = SymTerm::Div(
                                Box::new(SymTerm::Mul(
                                    Box::new(ct.clone()),
                                    Box::new(SymTerm::Sub(
                                        Box::new(ct.clone()),
                                        Box::new(one_c.clone()),
                                    )),
                                )),
                                Box::new(two_c.clone()),
                            );
                            let expected = SymTerm::Add(Box::new(a_init_c.clone()), Box::new(tri));
                            let zero_a = coerce_term_to_sort(&SymTerm::ConstInt(0), a_sort);
                            inv = inv.and(
                                SymFormula::Eq(ct.clone(), zero_a.clone())
                                    .implies(SymFormula::Eq(a_tgt_c.clone(), a_init_c))
                                    .and(
                                        SymFormula::Gt(ct, zero_a)
                                            .implies(SymFormula::Eq(a_tgt_c, expected)),
                                    ),
                            );
                        } else if Self::is_unit_step_plus_one(c_arb, inc_term)
                            && Self::is_zero_sym_term(c_init)
                        {
                            let ct = coerce_term_to_sort(c_tgt, a_sort);
                            let tri = SymTerm::Div(
                                Box::new(SymTerm::Mul(
                                    Box::new(ct.clone()),
                                    Box::new(SymTerm::Add(Box::new(ct), Box::new(one_c.clone()))),
                                )),
                                Box::new(two_c.clone()),
                            );
                            let expected = SymTerm::Add(Box::new(a_init_c), Box::new(tri));
                            inv = inv.and(SymFormula::Eq(a_tgt_c, expected));
                        }
                    }
                } else if let SymTerm::Sub(l, r) = a_next {
                    if l.as_ref() == a_arb && !Self::term_mentions_any_var(r, arb_var_names) {
                        let dec_c = coerce_term_to_sort(r, a_sort);
                        let expected = SymTerm::Sub(
                            Box::new(a_init_c),
                            Box::new(SymTerm::Mul(Box::new(delta_steps), Box::new(dec_c))),
                        );
                        inv = inv.and(SymFormula::Eq(a_tgt_c, expected));
                    }
                }
            } else if !is_count_up && a_sort == c_sort && !has_compound_early_exit {
                let delta_steps = SymTerm::Sub(
                    Box::new(coerce_term_to_sort(c_init, a_sort)),
                    Box::new(coerce_term_to_sort(c_tgt, a_sort)),
                );
                if let SymTerm::Add(l, r) = a_next {
                    let added = if l.as_ref() == a_arb {
                        Some(r.as_ref())
                    } else if r.as_ref() == a_arb {
                        Some(l.as_ref())
                    } else {
                        None
                    };
                    if let Some(inc_term) = added {
                        if !Self::term_mentions_any_var(inc_term, arb_var_names) {
                            let inc_c = coerce_term_to_sort(inc_term, a_sort);
                            let expected = SymTerm::Add(
                                Box::new(a_init_c),
                                Box::new(SymTerm::Mul(Box::new(delta_steps), Box::new(inc_c))),
                            );
                            inv = inv.and(SymFormula::Eq(a_tgt_c, expected));
                        }
                    }
                }
            }
        }

        Some(inv)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn collect_theta_callee_obligations_and_ens(
        &self,
        expr: &WireExpr,
        sym_env: &[SymTerm],
        path_cond: &SymFormula,
        emit_req_vcs: bool,
        aux_vcs: &mut Vec<(String, SymFormula)>,
        ens_out: &mut SymFormula,
        depth: usize,
    ) -> Result<(), VcError> {
        if depth > MAX_VC_DEPTH {
            return Ok(());
        }
        match expr {
            WireExpr::Call(callee, args) => {
                for a in args {
                    self.collect_theta_callee_obligations_and_ens(
                        a,
                        sym_env,
                        path_cond,
                        emit_req_vcs,
                        aux_vcs,
                        ens_out,
                        depth + 1,
                    )?;
                }
                if self.is_builtin_mem_op(callee) || self.is_builtin_v40_pure_op(callee) {
                    return Ok(());
                }
                if let Some(sig_fn) = self.callee_sigs.get(callee) {
                    if args.len() != sig_fn.params.len() {
                        return Ok(());
                    }
                    let mut callee_env = Vec::with_capacity(args.len());
                    let mut flat_arg_terms = Vec::with_capacity(args.len());
                    for (a, p_ty) in args.iter().zip(sig_fn.params.iter()) {
                        let base_pty = strip_axiom_type_suffix(p_ty);
                        if self.type_defs.contains_key(base_pty)
                            || parse_slice_param_type(base_pty).is_some()
                            || parse_vec_param_type(p_ty).is_some()
                            || is_str_param_type(p_ty)
                        {
                            let raw_arg =
                                self.sym_expr_to_term_depth(a, sym_env, None, depth + 1)?;
                            Self::flatten_state_leaves(&raw_arg, &mut flat_arg_terms);
                            callee_env.push(raw_arg);
                        } else {
                            let (expected_sort, _) =
                                parse_axiom_type_sort(base_pty, self.prefer_bitvectors);
                            let raw_arg = self.sym_expr_to_term_depth(
                                a,
                                sym_env,
                                Some(expected_sort),
                                depth + 1,
                            )?;
                            let coerced = coerce_term_to_sort(&raw_arg, expected_sort);
                            flat_arg_terms.push(coerced.clone());
                            callee_env.push(coerced);
                        }
                    }
                    let mut args_valid = SymFormula::True;
                    for (arg_idx, arg_t) in flat_arg_terms.iter().enumerate() {
                        if infer_term_sort(arg_t).is_some_and(|s| s.is_float()) {
                            let fin = fp_is_finite_formula(arg_t.clone());
                            if emit_req_vcs {
                                aux_vcs.push((
                                    format!(
                                        "{}: argument #{arg_idx} passed to '{callee}' inside loop must be finite",
                                        crate::error::ERR_FLOAT_NAN_OR_INF
                                    ),
                                    path_cond.clone().implies(fin.clone()),
                                ));
                            }
                            args_valid = args_valid.and(fin);
                        }
                    }
                    let base_ret = strip_axiom_type_suffix(&sig_fn.ret_type);
                    let (callee_ret_sort, _) =
                        parse_axiom_type_sort(base_ret, self.prefer_bitvectors);
                    let mut callee_post_env = callee_env.clone();
                    let callee_is_pure = is_pure_wire_func(sig_fn);
                    for (j, p_ty) in sig_fn.params.iter().enumerate() {
                        let base_pty = strip_axiom_type_suffix(p_ty);
                        if !callee_is_pure {
                            if let Some((true, _elem_ty, arr_sort)) = parse_slice_param_type(base_pty)
                            {
                                callee_post_env[j] = Self::havoc_slice_term_for_call(
                                    callee,
                                    &callee_env[j],
                                    arr_sort,
                                    &flat_arg_terms,
                                )?;
                            }
                        }
                        if let Some((true, _elem_ty, arr_sort)) = parse_vec_param_type(p_ty) {
                            let may_resize = self.callee_may_resize_vec(sig_fn);
                            callee_post_env[j] = Self::havoc_vec_term_for_call(
                                callee,
                                &callee_env[j],
                                arr_sort,
                                may_resize,
                                &flat_arg_terms,
                            )?;
                        }
                    }
                    let is_composite_ret = self.type_defs.contains_key(base_ret)
                        || parse_vec_param_type(&sig_fn.ret_type).is_some()
                        || is_str_param_type(&sig_fn.ret_type);
                    let call_term = if is_composite_ret {
                        self.build_call_struct_return_term(
                            callee,
                            &sig_fn.ret_type,
                            &flat_arg_terms,
                        )
                    } else {
                        SymTerm::FuncApp(callee.clone(), flat_arg_terms, callee_ret_sort)
                    };
                    let mut callee_engine = Self::new(self.prefer_bitvectors);
                    callee_engine.callee_sigs = self.callee_sigs.clone();
                    callee_engine.type_defs = self.type_defs.clone();
                    if is_composite_ret {
                        let mut dummy = Vec::new();
                        callee_engine.ret_struct_term = Some(
                            callee_engine.build_var_term_for_type(
                                "ret",
                                &sig_fn.ret_type,
                                self.prefer_bitvectors,
                                &mut dummy,
                                false,
                            ),
                        );
                        callee_engine.ret_struct_type = Some(sig_fn.ret_type.clone());
                    }
                    for (req_idx, req_expr) in sig_fn.requires.iter().enumerate() {
                        let inst_req =
                            callee_engine.sym_expr_to_formula(req_expr, &callee_env, None)?;
                        if emit_req_vcs {
                            aux_vcs.push((
                                format!("imported precondition #{req_idx} of '{callee}' inside loop"),
                                path_cond.clone().implies(inst_req.clone()),
                            ));
                        }
                        args_valid = args_valid.and(inst_req);
                    }
                    if let Some(fin_post) =
                        callee_engine.build_ret_finite_postcondition(callee_ret_sort)
                    {
                        let inst_fin = callee_engine.substitute_ret_in_post(
                            &fin_post,
                            &call_term,
                            callee_ret_sort,
                        )?;
                        let prev = std::mem::replace(ens_out, SymFormula::True);
                        *ens_out = prev.and(args_valid.clone().implies(inst_fin));
                    }
                    for ens_expr in &sig_fn.ensures {
                        if !callee_is_pure && self.expr_uses_linear_mem_in_ctx(ens_expr) {
                            continue;
                        }
                        let inst_ens_raw = callee_engine.sym_expr_to_formula(
                            ens_expr,
                            &callee_post_env,
                            Some(callee_ret_sort),
                        )?;
                        let inst_ens = callee_engine.substitute_ret_in_post(
                            &inst_ens_raw,
                            &call_term,
                            callee_ret_sort,
                        )?;
                        let prev = std::mem::replace(ens_out, SymFormula::True);
                        *ens_out = prev.and(args_valid.clone().implies(inst_ens));
                    }
                }
                Ok(())
            }
            WireExpr::Gamma(cond, then_b, else_b) => {
                self.collect_theta_callee_obligations_and_ens(
                    cond,
                    sym_env,
                    path_cond,
                    emit_req_vcs,
                    aux_vcs,
                    ens_out,
                    depth + 1,
                )?;
                let cond_f = self.sym_expr_to_formula_depth(cond, sym_env, None, depth + 1)?;
                let then_path = path_cond.clone().and(cond_f.clone());
                let else_path = path_cond.clone().and(SymFormula::Not(Box::new(cond_f)));
                self.collect_theta_callee_obligations_and_ens(
                    then_b,
                    sym_env,
                    &then_path,
                    emit_req_vcs,
                    aux_vcs,
                    ens_out,
                    depth + 1,
                )?;
                self.collect_theta_callee_obligations_and_ens(
                    else_b,
                    sym_env,
                    &else_path,
                    emit_req_vcs,
                    aux_vcs,
                    ens_out,
                    depth + 1,
                )
            }
            WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
                self.collect_theta_callee_obligations_and_ens(
                    val,
                    sym_env,
                    path_cond,
                    emit_req_vcs,
                    aux_vcs,
                    ens_out,
                    depth + 1,
                )?;
                let vt = self
                    .sym_expr_to_term_depth(val, sym_env, None, depth + 1)
                    .unwrap_or_else(|_| {
                        SymTerm::Var(format!("__opaque_tlet_{depth}"), self.default_scalar_sort())
                    });
                let mut next_env = sym_env.to_vec();
                next_env.push(vt);
                self.collect_theta_callee_obligations_and_ens(
                    body,
                    &next_env,
                    path_cond,
                    emit_req_vcs,
                    aux_vcs,
                    ens_out,
                    depth + 1,
                )
            }
            WireExpr::AssignMut(target, val, body) => {
                self.collect_theta_callee_obligations_and_ens(
                    val,
                    sym_env,
                    path_cond,
                    emit_req_vcs,
                    aux_vcs,
                    ens_out,
                    depth + 1,
                )?;
                let t_idx = *target as usize;
                if t_idx < sym_env.len() {
                    let vt = self
                        .sym_expr_to_term_depth(val, sym_env, None, depth + 1)
                        .unwrap_or_else(|_| {
                            SymTerm::Var(
                                format!("__opaque_tmut_{depth}"),
                                self.default_scalar_sort(),
                            )
                        });
                    let mut next_env = sym_env.to_vec();
                    let pos = next_env.len() - 1 - t_idx;
                    next_env[pos] = vt;
                    self.collect_theta_callee_obligations_and_ens(
                        body,
                        &next_env,
                        path_cond,
                        emit_req_vcs,
                        aux_vcs,
                        ens_out,
                        depth + 1,
                    )?;
                }
                Ok(())
            }
            WireExpr::Block(stmts) => {
                for s in stmts {
                    self.collect_theta_callee_obligations_and_ens(
                        s,
                        sym_env,
                        path_cond,
                        emit_req_vcs,
                        aux_vcs,
                        ens_out,
                        depth + 1,
                    )?;
                }
                Ok(())
            }
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                self.collect_theta_callee_obligations_and_ens(
                    l,
                    sym_env,
                    path_cond,
                    emit_req_vcs,
                    aux_vcs,
                    ens_out,
                    depth + 1,
                )?;
                self.collect_theta_callee_obligations_and_ens(
                    r,
                    sym_env,
                    path_cond,
                    emit_req_vcs,
                    aux_vcs,
                    ens_out,
                    depth + 1,
                )
            }
            WireExpr::Unary(_, inner)
            | WireExpr::Ret(inner)
            | WireExpr::RegionScope(_, inner)
            | WireExpr::FieldAccess(inner, _) => self.collect_theta_callee_obligations_and_ens(
                inner,
                sym_env,
                path_cond,
                emit_req_vcs,
                aux_vcs,
                ens_out,
                depth + 1,
            ),
            WireExpr::RegionAlloc(_, _, args)
            | WireExpr::Reuse(_, _, args)
            | WireExpr::DialectOp { args, .. } => {
                for a in args {
                    self.collect_theta_callee_obligations_and_ens(
                        a,
                        sym_env,
                        path_cond,
                        emit_req_vcs,
                        aux_vcs,
                        ens_out,
                        depth + 1,
                    )?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn refine_theta_state_sorts(
        &self,
        init_carriers: &mut [SymTerm],
        cur_init_env: &mut [SymTerm],
        mut_positions: &[usize],
        cond_expr: &WireExpr,
        step_expr: &WireExpr,
        cur_mem: &SymTerm,
        depth: usize,
    ) {
        let k = init_carriers.len();
        let mut probe_cnt = 0usize;
        let mut probe_decls = Vec::new();
        let mut p_carriers: Vec<SymTerm> = init_carriers
            .iter()
            .enumerate()
            .map(|(ci, c)| {
                self.alloc_ssa_for_state_term(
                    c,
                    &format!("__probe_c_{ci}"),
                    &mut probe_cnt,
                    &mut probe_decls,
                )
            })
            .collect();
        let mut p_outer = cur_init_env.to_vec();
        for &pos in mut_positions {
            p_outer[pos] = self.alloc_ssa_for_state_term(
                &cur_init_env[pos],
                &format!("__probe_m_{pos}"),
                &mut probe_cnt,
                &mut probe_decls,
            );
        }
        let mut p_inner = p_outer.clone();
        p_inner.extend(p_carriers.clone());
        let mut dummy_vcs = Vec::new();
        let Ok((p_cond, p_cond_env, _)) = self.eval_sym_formula_stateful(
            cond_expr,
            &p_inner,
            cur_mem,
            &SymFormula::True,
            None,
            false,
            &mut dummy_vcs,
            depth + 1,
        ) else {
            return;
        };
        let Ok((p_step_res, p_stepped, _)) = self.eval_sym_expr_stateful(
            step_expr,
            &p_cond_env,
            cur_mem,
            &SymFormula::True,
            None,
            false,
            &mut dummy_vcs,
            depth + 1,
        ) else {
            return;
        };
        let p_next_carriers: Vec<SymTerm> = if k == 0 {
            Vec::new()
        } else if k == 1 {
            vec![p_step_res]
        } else if let SymTerm::FuncApp(tag, items, _) = &p_step_res {
            if tag == "__axiom_tuple__" && items.len() == k {
                items.clone()
            } else {
                let mut nc = p_carriers.clone();
                nc[k - 1] = p_step_res;
                nc
            }
        } else {
            let mut nc = p_carriers.clone();
            nc[k - 1] = p_step_res;
            nc
        };

        fn find_cmp_partner_sort(f: &SymFormula, target: &SymTerm) -> Option<SmtSort> {
            match f {
                SymFormula::Lt(l, r)
                | SymFormula::Le(l, r)
                | SymFormula::Gt(l, r)
                | SymFormula::Ge(l, r)
                | SymFormula::Eq(l, r)
                | SymFormula::Neq(l, r) => {
                    if l == target {
                        infer_var_sort(r).or_else(|| infer_term_sort(r))
                    } else if r == target {
                        infer_var_sort(l).or_else(|| infer_term_sort(l))
                    } else {
                        None
                    }
                }
                SymFormula::And(cs) | SymFormula::Or(cs) => cs
                    .iter()
                    .find_map(|sub| find_cmp_partner_sort(sub, target)),
                SymFormula::Not(inner) => find_cmp_partner_sort(inner, target),
                SymFormula::Implies(p, q) => {
                    find_cmp_partner_sort(p, target).or_else(|| find_cmp_partner_sort(q, target))
                }
                _ => None,
            }
        }

        // Refine carrier sorts when init was a bare literal (`ConstF64` used as f32, or `ConstInt(0)` compared to u64)
        for ci in 0..k {
            if !Self::is_composite_term(&init_carriers[ci]) {
                let init_s = infer_term_sort(&init_carriers[ci]);
                let next_s = infer_var_sort(&p_next_carriers[ci])
                    .or_else(|| infer_term_sort(&p_next_carriers[ci]));
                let cmp_s = find_cmp_partner_sort(&p_cond, &p_carriers[ci]);
                if init_s == Some(SmtSort::Float64)
                    && infer_var_sort(&init_carriers[ci]).is_none()
                    && (next_s == Some(SmtSort::Float32) || cmp_s == Some(SmtSort::Float32))
                {
                    init_carriers[ci] = coerce_term_to_sort(&init_carriers[ci], SmtSort::Float32);
                    p_carriers[ci] = SymTerm::Var(format!("__probe_c_{ci}_f32"), SmtSort::Float32);
                } else if infer_var_sort(&init_carriers[ci]).is_none() {
                    if let Some(SmtSort::BitVec(w)) = cmp_s.or(next_s) {
                        init_carriers[ci] =
                            coerce_term_to_sort(&init_carriers[ci], SmtSort::BitVec(w));
                    }
                }
            }
        }
        for &pos in mut_positions {
            if !Self::is_composite_term(&cur_init_env[pos]) {
                let init_s = infer_term_sort(&cur_init_env[pos]);
                let next_s =
                    infer_var_sort(&p_stepped[pos]).or_else(|| infer_term_sort(&p_stepped[pos]));
                let cmp_s = find_cmp_partner_sort(&p_cond, &p_outer[pos]);
                if init_s == Some(SmtSort::Float64)
                    && infer_var_sort(&cur_init_env[pos]).is_none()
                    && (next_s == Some(SmtSort::Float32) || cmp_s == Some(SmtSort::Float32))
                {
                    cur_init_env[pos] = coerce_term_to_sort(&cur_init_env[pos], SmtSort::Float32);
                } else if infer_var_sort(&cur_init_env[pos]).is_none() {
                    if let Some(SmtSort::BitVec(w)) = cmp_s.or(next_s) {
                        cur_init_env[pos] =
                            coerce_term_to_sort(&cur_init_env[pos], SmtSort::BitVec(w));
                    }
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn compute_theta_wp<F>(
        &self,
        args: &[WireExpr],
        sym_env: &[SymTerm],
        mem_curr: &SymTerm,
        outer_path_cond: &SymFormula,
        collect_bounds: bool,
        ssa_counter: &mut usize,
        extra_decls: &mut Vec<(String, SmtSort)>,
        aux_vcs: &mut Vec<(String, SymFormula)>,
        depth: usize,
        mut cont_fn: F,
    ) -> Result<SymFormula, VcError>
    where
        F: FnMut(
            SymTerm,
            Vec<SymTerm>,
            SymTerm,
            SymFormula,
            &mut usize,
            &mut Vec<(String, SmtSort)>,
            &mut Vec<(String, SymFormula)>,
        ) -> Result<SymFormula, VcError>,
    {
        if args.len() < 2 {
            return Err(VcError::UnsupportedExpr {
                expr_kind: "core.theta".into(),
                reason: "core.theta requires at least condition and step arguments".into(),
            });
        }
        let n = args.len();
        let k = n - 2;
        let init_exprs = &args[..k];
        let cond_expr = &args[k];
        let step_expr = &args[k + 1];

        let mut init_carriers = Vec::with_capacity(k);
        let mut cur_init_env = sym_env.to_vec();
        let mut cur_mem = mem_curr.clone();
        for ie in init_exprs {
            let (ic, next_e, next_m) = self.eval_sym_expr_stateful(
                ie,
                &cur_init_env,
                &cur_mem,
                outer_path_cond,
                None,
                collect_bounds,
                aux_vcs,
                depth + 1,
            )?;
            init_carriers.push(ic);
            cur_init_env = next_e;
            cur_mem = next_m;
        }

        let outer_len = cur_init_env.len();
        let mut mut_set = BTreeSet::new();
        self.collect_theta_mutated_outer_positions_with_inits(
            init_exprs,
            step_expr,
            outer_len,
            &mut mut_set,
        );
        let mut_positions: Vec<usize> = mut_set.into_iter().collect();

        self.refine_theta_state_sorts(
            &mut init_carriers,
            &mut cur_init_env,
            &mut_positions,
            cond_expr,
            step_expr,
            &cur_mem,
            depth,
        );

        let body_uses_mem = self.expr_uses_linear_mem_in_ctx(cond_expr)
            || self.expr_uses_linear_mem_in_ctx(step_expr);
        let body_uses_float_or_v40 = expr_uses_float_ops(cond_expr)
            || expr_uses_float_ops(step_expr)
            || init_carriers
                .iter()
                .any(|c| infer_term_sort(c).is_some_and(|s| s.is_float()))
            || mut_positions
                .iter()
                .any(|&p| infer_term_sort(&cur_init_env[p]).is_some_and(|s| s.is_float()));

        // Probe whether loop is a small constant-bounded pure integer loop (<= THETA_UNROLL_BOUND)
        let is_small_const_int_loop = !body_uses_float_or_v40 && {
            let mut tmp_cnt = 0usize;
            let mut tmp_decls = Vec::new();
            let mut tc = Vec::with_capacity(k);
            for (ci, c) in init_carriers.iter().enumerate() {
                tc.push(self.alloc_ssa_for_state_term(
                    c,
                    &format!("__chk_c_{ci}"),
                    &mut tmp_cnt,
                    &mut tmp_decls,
                ));
            }
            let mut to = cur_init_env.clone();
            for &pos in &mut_positions {
                to[pos] = self.alloc_ssa_for_state_term(
                    &cur_init_env[pos],
                    &format!("__chk_m_{pos}"),
                    &mut tmp_cnt,
                    &mut tmp_decls,
                );
            }
            let chk_vars: BTreeSet<String> = tmp_decls.iter().map(|(n, _)| n.clone()).collect();
            let mut ti = to.clone();
            ti.extend(tc.clone());
            let mut dv = Vec::new();
            if let Ok((cf, _, _)) = self.eval_sym_formula_stateful(
                cond_expr,
                &ti,
                &cur_mem,
                &SymFormula::True,
                None,
                false,
                &mut dv,
                depth + 1,
            ) {
                let mut check_leaves = Vec::new();
                for c in &tc {
                    Self::flatten_state_leaves(c, &mut check_leaves);
                }
                for &pos in &mut_positions {
                    Self::flatten_state_leaves(&to[pos], &mut check_leaves);
                }
                check_leaves.iter().any(|lf| {
                    Self::extract_count_up_bound(&cf, lf, &chk_vars)
                        .and_then(|(b, incl)| {
                            let u = Self::extract_const_u64_bound(&b)?;
                            let eff = if incl { u.saturating_add(1) } else { u };
                            Some(eff <= (THETA_UNROLL_BOUND as u64))
                        })
                        .unwrap_or(false)
                })
            } else {
                false
            }
        };

        // O(1) direct inductive fast-path (0 unroll steps) for symbolic N, bounds > 32, or float/slice loops
        if !body_uses_mem && !is_small_const_int_loop {
            let mut init_leaves = Vec::new();
            for c in &init_carriers {
                Self::flatten_state_leaves(c, &mut init_leaves);
            }
            for &pos in &mut_positions {
                Self::flatten_state_leaves(&cur_init_env[pos], &mut init_leaves);
            }
            let decls_before_o1 = extra_decls.len();
            let ssa_before_o1 = *ssa_counter;
            let mut arb_carriers = Vec::with_capacity(k);
            for (ci, c) in init_carriers.iter().enumerate() {
                arb_carriers.push(self.alloc_ssa_for_state_term(
                    c,
                    &format!("__theta_arb_c_{ci}"),
                    ssa_counter,
                    extra_decls,
                ));
            }
            let mut arb_outer = cur_init_env.clone();
            for &pos in &mut_positions {
                arb_outer[pos] = self.alloc_ssa_for_state_term(
                    &cur_init_env[pos],
                    &format!("__theta_arb_m_{pos}"),
                    ssa_counter,
                    extra_decls,
                );
            }
            let arb_var_names: BTreeSet<String> = extra_decls[decls_before_o1..]
                .iter()
                .map(|(n, _)| n.clone())
                .collect();
            let mut arb_inner = arb_outer.clone();
            arb_inner.extend(arb_carriers.clone());
            let mut dummy_arb_vcs = Vec::new();
            let (cond_arb, arb_cond_env, _) = self.eval_sym_formula_stateful(
                cond_expr,
                &arb_inner,
                &cur_mem,
                &SymFormula::True,
                None,
                false,
                &mut dummy_arb_vcs,
                depth + 1,
            )?;
            let (arb_step_res, arb_stepped_inner, _) = self.eval_sym_expr_stateful(
                step_expr,
                &arb_cond_env,
                &cur_mem,
                &SymFormula::True,
                None,
                false,
                &mut dummy_arb_vcs,
                depth + 1,
            )?;
            let arb_next_carriers: Vec<SymTerm> = if k == 0 {
                Vec::new()
            } else if k == 1 {
                vec![arb_step_res]
            } else if let SymTerm::FuncApp(tag, items, _) = &arb_step_res {
                if tag == "__axiom_tuple__" && items.len() == k {
                    items.clone()
                } else {
                    let mut nc = arb_carriers.clone();
                    nc[k - 1] = arb_step_res;
                    nc
                }
            } else {
                let mut nc = arb_carriers.clone();
                nc[k - 1] = arb_step_res;
                nc
            };
            let mut arb_leaves = Vec::new();
            let mut next_leaves = Vec::new();
            for c in &arb_carriers {
                Self::flatten_state_leaves(c, &mut arb_leaves);
            }
            for &pos in &mut_positions {
                Self::flatten_state_leaves(&arb_outer[pos], &mut arb_leaves);
            }
            for c in &arb_next_carriers {
                Self::flatten_state_leaves(c, &mut next_leaves);
            }
            for &pos in &mut_positions {
                Self::flatten_state_leaves(&arb_stepped_inner[pos], &mut next_leaves);
            }

            if let (Some(inv_init), Some(inv_arb), Some(inv_next)) = (
                self.build_state_invariant_formula(
                    &init_leaves,
                    &arb_leaves,
                    &next_leaves,
                    &cond_arb,
                    &arb_var_names,
                    &init_leaves,
                ),
                self.build_state_invariant_formula(
                    &init_leaves,
                    &arb_leaves,
                    &next_leaves,
                    &cond_arb,
                    &arb_var_names,
                    &arb_leaves,
                ),
                self.build_state_invariant_formula(
                    &init_leaves,
                    &arb_leaves,
                    &next_leaves,
                    &cond_arb,
                    &arb_var_names,
                    &next_leaves,
                ),
            ) {
                let mut arb_callee_ens = SymFormula::True;
                let arb_cond_guard = outer_path_cond.clone().and(inv_arb.clone());
                self.collect_theta_callee_obligations_and_ens(
                    cond_expr,
                    &arb_inner,
                    &arb_cond_guard,
                    collect_bounds,
                    aux_vcs,
                    &mut arb_callee_ens,
                    depth + 1,
                )?;
                let arb_step_guard = arb_cond_guard
                    .clone()
                    .and(arb_callee_ens.clone())
                    .and(cond_arb.clone());
                self.collect_theta_callee_obligations_and_ens(
                    step_expr,
                    &arb_cond_env,
                    &arb_step_guard,
                    collect_bounds,
                    aux_vcs,
                    &mut arb_callee_ens,
                    depth + 1,
                )?;

                if collect_bounds {
                    let cond_bguard = arb_cond_guard.clone().and(arb_callee_ens.clone());
                    let _ = self.eval_sym_formula_stateful(
                        cond_expr,
                        &arb_inner,
                        &cur_mem,
                        &cond_bguard,
                        None,
                        true,
                        aux_vcs,
                        depth + 1,
                    )?;
                    let step_bguard = cond_bguard.and(cond_arb.clone());
                    let _ = self.eval_sym_expr_stateful(
                        step_expr,
                        &arb_cond_env,
                        &cur_mem,
                        &step_bguard,
                        None,
                        true,
                        aux_vcs,
                        depth + 1,
                    )?;
                }

                let consecution = outer_path_cond
                    .clone()
                    .and(inv_arb)
                    .and(arb_callee_ens)
                    .and(cond_arb.clone())
                    .implies(inv_next);
                aux_vcs.push(("theta_inductive_consecution".into(), consecution));

                let mut exit_carriers = Vec::with_capacity(k);
                for (ci, c) in init_carriers.iter().enumerate() {
                    exit_carriers.push(self.alloc_ssa_for_state_term(
                        c,
                        &format!("__theta_exit_c_{ci}"),
                        ssa_counter,
                        extra_decls,
                    ));
                }
                let mut exit_outer = cur_init_env.clone();
                for &pos in &mut_positions {
                    exit_outer[pos] = self.alloc_ssa_for_state_term(
                        &cur_init_env[pos],
                        &format!("__theta_exit_m_{pos}"),
                        ssa_counter,
                        extra_decls,
                    );
                }
                let mut exit_leaves = Vec::new();
                for c in &exit_carriers {
                    Self::flatten_state_leaves(c, &mut exit_leaves);
                }
                for &pos in &mut_positions {
                    Self::flatten_state_leaves(&exit_outer[pos], &mut exit_leaves);
                }
                let inv_exit = self
                    .build_state_invariant_formula(
                        &init_leaves,
                        &arb_leaves,
                        &next_leaves,
                        &cond_arb,
                        &arb_var_names,
                        &exit_leaves,
                    )
                    .unwrap_or(SymFormula::True);
                let mut exit_inner = exit_outer.clone();
                exit_inner.extend(exit_carriers.clone());
                let mut dummy_exit_vcs = Vec::new();
                let mut exit_callee_ens = SymFormula::True;
                self.collect_theta_callee_obligations_and_ens(
                    cond_expr,
                    &exit_inner,
                    &SymFormula::True,
                    false,
                    &mut dummy_exit_vcs,
                    &mut exit_callee_ens,
                    depth + 1,
                )?;
                let (cond_exit, _, _) = self.eval_sym_formula_stateful(
                    cond_expr,
                    &exit_inner,
                    &cur_mem,
                    &SymFormula::True,
                    None,
                    false,
                    &mut dummy_exit_vcs,
                    depth + 1,
                )?;
                let exit_res = if k == 0 {
                    self.unit_term()
                } else {
                    exit_carriers[k - 1].clone()
                };
                let exit_path = outer_path_cond
                    .clone()
                    .and(inv_exit.clone())
                    .and(exit_callee_ens.clone())
                    .and(SymFormula::Not(Box::new(cond_exit.clone())));
                let q_exit = cont_fn(
                    exit_res,
                    exit_outer,
                    cur_mem,
                    exit_path,
                    ssa_counter,
                    extra_decls,
                    aux_vcs,
                )?;
                return Ok(inv_init.and(
                    inv_exit
                        .and(exit_callee_ens)
                        .and(SymFormula::Not(Box::new(cond_exit)))
                        .implies(q_exit),
                ));
            }

            extra_decls.truncate(decls_before_o1);
            *ssa_counter = ssa_before_o1;
        }

        let mut curr_carriers = init_carriers.clone();
        let mut curr_outer = cur_init_env.clone();
        let mut active = SymFormula::True;
        let mut defs = SymFormula::True;
        let mut theta_mutates_mem = false;

        for step_idx in 0..THETA_UNROLL_BOUND {
            let mut inner_env = curr_outer.clone();
            inner_env.extend(curr_carriers.clone());

            let cond_path = outer_path_cond
                .clone()
                .and(defs.clone())
                .and(active.clone());
            let (cond_t, cond_env, cond_mem) = self.eval_sym_formula_stateful(
                cond_expr,
                &inner_env,
                &cur_mem,
                &cond_path,
                None,
                collect_bounds,
                aux_vcs,
                depth + 1,
            )?;
            if cond_mem != cur_mem {
                theta_mutates_mem = true;
            }
            if cond_t == SymFormula::False {
                active = SymFormula::False;
                break;
            }
            let step_active = active.clone().and(cond_t);
            if step_active == SymFormula::False {
                active = SymFormula::False;
                break;
            }

            let step_path = outer_path_cond
                .clone()
                .and(defs.clone())
                .and(step_active.clone());
            let (step_res, stepped_inner, stepped_mem) = self.eval_sym_expr_stateful(
                step_expr,
                &cond_env,
                &cond_mem,
                &step_path,
                None,
                collect_bounds,
                aux_vcs,
                depth + 1,
            )?;

            let next_carriers: Vec<SymTerm> = if k == 0 {
                Vec::new()
            } else if k == 1 {
                vec![step_res]
            } else if let SymTerm::FuncApp(tag, items, _) = &step_res {
                if tag == "__axiom_tuple__" && items.len() == k {
                    items.clone()
                } else {
                    let mut nc = curr_carriers.clone();
                    nc[k - 1] = step_res;
                    nc
                }
            } else {
                let mut nc = curr_carriers.clone();
                nc[k - 1] = step_res;
                nc
            };

            let mut ssa_carriers = Vec::with_capacity(k);
            for (ci, (curr_c, next_c)) in curr_carriers.iter().zip(next_carriers.iter()).enumerate()
            {
                let ssa_c = self.alloc_ssa_for_state_term(
                    curr_c,
                    &format!("__theta_c_{step_idx}_{ci}"),
                    ssa_counter,
                    extra_decls,
                );
                let mut l_ssa = Vec::new();
                let mut l_curr = Vec::new();
                let mut l_next = Vec::new();
                Self::flatten_state_leaves(&ssa_c, &mut l_ssa);
                Self::flatten_state_leaves(curr_c, &mut l_curr);
                Self::flatten_state_leaves(next_c, &mut l_next);
                for ((vs, vc), vn) in l_ssa.into_iter().zip(l_curr).zip(l_next) {
                    let sort = infer_term_sort(&vs).unwrap_or_else(|| self.default_scalar_sort());
                    let rhs = SymTerm::Ite(
                        Box::new(step_active.clone()),
                        Box::new(coerce_term_to_sort(&vn, sort)),
                        Box::new(coerce_term_to_sort(&vc, sort)),
                    );
                    if sort.is_float() {
                        defs = defs.and(smt_ssa_eq_formula(vs, rhs));
                    } else {
                        defs = defs.and(SymFormula::Eq(vs, rhs));
                    }
                }
                ssa_carriers.push(ssa_c);
            }

            for &pos in &mut_positions {
                let curr_m = &curr_outer[pos];
                let next_m = &stepped_inner[pos];
                let ssa_m = self.alloc_ssa_for_state_term(
                    curr_m,
                    &format!("__theta_m_{step_idx}_{pos}"),
                    ssa_counter,
                    extra_decls,
                );
                let mut l_ssa = Vec::new();
                let mut l_curr = Vec::new();
                let mut l_next = Vec::new();
                Self::flatten_state_leaves(&ssa_m, &mut l_ssa);
                Self::flatten_state_leaves(curr_m, &mut l_curr);
                Self::flatten_state_leaves(next_m, &mut l_next);
                for ((vs, vc), vn) in l_ssa.into_iter().zip(l_curr).zip(l_next) {
                    let sort = infer_term_sort(&vs).unwrap_or_else(|| self.default_scalar_sort());
                    let rhs = SymTerm::Ite(
                        Box::new(step_active.clone()),
                        Box::new(coerce_term_to_sort(&vn, sort)),
                        Box::new(coerce_term_to_sort(&vc, sort)),
                    );
                    if sort.is_float() {
                        defs = defs.and(smt_ssa_eq_formula(vs, rhs));
                    } else {
                        defs = defs.and(SymFormula::Eq(vs, rhs));
                    }
                }
                curr_outer[pos] = ssa_m;
            }

            if stepped_mem != cur_mem {
                theta_mutates_mem = true;
                let mem_ssa_name = format!("__theta_mem_{step_idx}_{}", *ssa_counter);
                *ssa_counter += 1;
                extra_decls.push((mem_ssa_name.clone(), SmtSort::ArrayBv64));
                let ssa_mem = SymTerm::Var(mem_ssa_name, SmtSort::ArrayBv64);
                let mem_rhs = Self::merge_ite_term(&step_active, &stepped_mem, &cur_mem);
                defs = defs.and(SymFormula::Eq(ssa_mem.clone(), mem_rhs));
                cur_mem = ssa_mem;
            }

            curr_carriers = ssa_carriers;
            active = step_active;
        }

        let res_k = if k == 0 {
            self.unit_term()
        } else {
            curr_carriers[k - 1].clone()
        };
        let bounded_path = outer_path_cond
            .clone()
            .and(defs.clone())
            .and(SymFormula::Not(Box::new(active.clone())));
        let q_bounded = cont_fn(
            res_k,
            curr_outer.clone(),
            cur_mem.clone(),
            bounded_path,
            ssa_counter,
            extra_decls,
            aux_vcs,
        )?;
        if active == SymFormula::False {
            return Ok(defs.implies(q_bounded));
        }

        let bounded_implication = SymFormula::Not(Box::new(active.clone())).implies(q_bounded);

        if theta_mutates_mem {
            // Loops that mutate linear memory require termination within THETA_UNROLL_BOUND (K = 32)
            return Ok(defs.implies(SymFormula::Not(Box::new(active)).and(bounded_implication)));
        }

        // Build symbolic arbitrary state `S_arb` & exit state `S_exit` for read-only loops exceeding THETA_UNROLL_BOUND
        let mut init_leaves = Vec::new();
        let mut k_leaves = Vec::new();
        for c in &init_carriers {
            Self::flatten_state_leaves(c, &mut init_leaves);
        }
        for &pos in &mut_positions {
            Self::flatten_state_leaves(&cur_init_env[pos], &mut init_leaves);
        }
        for c in &curr_carriers {
            Self::flatten_state_leaves(c, &mut k_leaves);
        }
        for &pos in &mut_positions {
            Self::flatten_state_leaves(&curr_outer[pos], &mut k_leaves);
        }

        let decls_before_arb = extra_decls.len();
        let mut arb_carriers = Vec::with_capacity(k);
        for (ci, c) in init_carriers.iter().enumerate() {
            arb_carriers.push(self.alloc_ssa_for_state_term(
                c,
                &format!("__theta_arb_c_{ci}"),
                ssa_counter,
                extra_decls,
            ));
        }
        let mut arb_outer = cur_init_env.clone();
        for &pos in &mut_positions {
            arb_outer[pos] = self.alloc_ssa_for_state_term(
                &cur_init_env[pos],
                &format!("__theta_arb_m_{pos}"),
                ssa_counter,
                extra_decls,
            );
        }
        let arb_var_names: BTreeSet<String> = extra_decls[decls_before_arb..]
            .iter()
            .map(|(n, _)| n.clone())
            .collect();

        let mut arb_inner = arb_outer.clone();
        arb_inner.extend(arb_carriers.clone());
        let mut dummy_arb_vcs = Vec::new();
        let (cond_arb, arb_cond_env, _) = self.eval_sym_formula_stateful(
            cond_expr,
            &arb_inner,
            &cur_mem,
            &SymFormula::True,
            None,
            false,
            &mut dummy_arb_vcs,
            depth + 1,
        )?;
        let (arb_step_res, arb_stepped_inner, _) = self.eval_sym_expr_stateful(
            step_expr,
            &arb_cond_env,
            &cur_mem,
            &SymFormula::True,
            None,
            false,
            &mut dummy_arb_vcs,
            depth + 1,
        )?;
        let arb_next_carriers: Vec<SymTerm> = if k == 0 {
            Vec::new()
        } else if k == 1 {
            vec![arb_step_res]
        } else if let SymTerm::FuncApp(tag, items, _) = &arb_step_res {
            if tag == "__axiom_tuple__" && items.len() == k {
                items.clone()
            } else {
                let mut nc = arb_carriers.clone();
                nc[k - 1] = arb_step_res;
                nc
            }
        } else {
            let mut nc = arb_carriers.clone();
            nc[k - 1] = arb_step_res;
            nc
        };

        let mut arb_leaves = Vec::new();
        let mut next_leaves = Vec::new();
        for c in &arb_carriers {
            Self::flatten_state_leaves(c, &mut arb_leaves);
        }
        for &pos in &mut_positions {
            Self::flatten_state_leaves(&arb_outer[pos], &mut arb_leaves);
        }
        for c in &arb_next_carriers {
            Self::flatten_state_leaves(c, &mut next_leaves);
        }
        for &pos in &mut_positions {
            Self::flatten_state_leaves(&arb_stepped_inner[pos], &mut next_leaves);
        }

        if let (Some(inv_k), Some(inv_arb), Some(inv_next)) = (
            self.build_state_invariant_formula(
                &init_leaves,
                &arb_leaves,
                &next_leaves,
                &cond_arb,
                &arb_var_names,
                &k_leaves,
            ),
            self.build_state_invariant_formula(
                &init_leaves,
                &arb_leaves,
                &next_leaves,
                &cond_arb,
                &arb_var_names,
                &arb_leaves,
            ),
            self.build_state_invariant_formula(
                &init_leaves,
                &arb_leaves,
                &next_leaves,
                &cond_arb,
                &arb_var_names,
                &next_leaves,
            ),
        ) {
            if collect_bounds {
                // Enforce E0209 bounds obligations on arbitrary iterations > K=32 under `active /\ inv_arb`
                let arb_cond_guard = outer_path_cond
                    .clone()
                    .and(defs.clone())
                    .and(active.clone())
                    .and(inv_arb.clone());
                let _ = self.eval_sym_formula_stateful(
                    cond_expr,
                    &arb_inner,
                    &cur_mem,
                    &arb_cond_guard,
                    None,
                    true,
                    aux_vcs,
                    depth + 1,
                )?;
                let arb_step_guard = arb_cond_guard.and(cond_arb.clone());
                let _ = self.eval_sym_expr_stateful(
                    step_expr,
                    &arb_cond_env,
                    &cur_mem,
                    &arb_step_guard,
                    None,
                    true,
                    aux_vcs,
                    depth + 1,
                )?;
            }

            let consecution = inv_arb.clone().and(cond_arb.clone()).implies(inv_next);
            aux_vcs.push(("theta_inductive_consecution".into(), consecution));

            let mut exit_carriers = Vec::with_capacity(k);
            for (ci, c) in init_carriers.iter().enumerate() {
                exit_carriers.push(self.alloc_ssa_for_state_term(
                    c,
                    &format!("__theta_exit_c_{ci}"),
                    ssa_counter,
                    extra_decls,
                ));
            }
            let mut exit_outer = cur_init_env.clone();
            for &pos in &mut_positions {
                exit_outer[pos] = self.alloc_ssa_for_state_term(
                    &cur_init_env[pos],
                    &format!("__theta_exit_m_{pos}"),
                    ssa_counter,
                    extra_decls,
                );
            }
            let mut exit_leaves = Vec::new();
            for c in &exit_carriers {
                Self::flatten_state_leaves(c, &mut exit_leaves);
            }
            for &pos in &mut_positions {
                Self::flatten_state_leaves(&exit_outer[pos], &mut exit_leaves);
            }
            let inv_exit = self
                .build_state_invariant_formula(
                    &init_leaves,
                    &arb_leaves,
                    &next_leaves,
                    &cond_arb,
                    &arb_var_names,
                    &exit_leaves,
                )
                .unwrap_or(SymFormula::True);
            let mut exit_inner = exit_outer.clone();
            exit_inner.extend(exit_carriers.clone());
            let mut dummy_exit_vcs = Vec::new();
            let (cond_exit, _, _) = self.eval_sym_formula_stateful(
                cond_expr,
                &exit_inner,
                &cur_mem,
                &SymFormula::True,
                None,
                false,
                &mut dummy_exit_vcs,
                depth + 1,
            )?;
            let exit_res = if k == 0 {
                self.unit_term()
            } else {
                exit_carriers[k - 1].clone()
            };
            let exit_path = outer_path_cond
                .clone()
                .and(defs.clone())
                .and(active.clone())
                .and(inv_exit.clone())
                .and(SymFormula::Not(Box::new(cond_exit.clone())));
            let q_exit = cont_fn(
                exit_res,
                exit_outer,
                cur_mem,
                exit_path,
                ssa_counter,
                extra_decls,
                aux_vcs,
            )?;
            let tail_implication = active
                .clone()
                .implies(inv_k)
                .and(active.implies(
                    inv_exit
                        .and(SymFormula::Not(Box::new(cond_exit)))
                        .implies(q_exit),
                ));
            Ok(defs.implies(bounded_implication.and(tail_implication)))
        } else {
            // No inductive template matched: require loop to terminate within THETA_UNROLL_BOUND steps
            extra_decls.truncate(decls_before_arb);
            Ok(defs.implies(SymFormula::Not(Box::new(active)).and(bounded_implication)))
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn compute_seq_wp_typed(
        &self,
        stmts: &[WireExpr],
        current_q: &SymFormula,
        post_ret: &SymFormula,
        is_tail: bool,
        sym_env: &[SymTerm],
        mem_curr: &SymTerm,
        path_cond: &SymFormula,
        ret_sort: SmtSort,
        collect_bounds: bool,
        ssa_counter: &mut usize,
        extra_decls: &mut Vec<(String, SmtSort)>,
        aux_vcs: &mut Vec<(String, SymFormula)>,
        depth: usize,
    ) -> Result<SymFormula, VcError> {
        if depth > MAX_VC_DEPTH {
            return Err(VcError::RecursionDepthExceeded {
                max_depth: MAX_VC_DEPTH,
            });
        }
        if stmts.is_empty() {
            if is_tail {
                let unit_val = self.unit_term();
                return self.substitute_exit_in_post(
                    post_ret, &unit_val, sym_env, mem_curr, ret_sort,
                );
            }
            return Ok(current_q.clone());
        }
        if stmts.len() == 1 {
            return self.compute_wp_typed(
                &stmts[0],
                current_q,
                post_ret,
                is_tail,
                sym_env,
                mem_curr,
                path_cond,
                ret_sort,
                collect_bounds,
                ssa_counter,
                extra_decls,
                aux_vcs,
                depth + 1,
            );
        }

        let first = &stmts[0];
        let rest = &stmts[1..];

        if matches!(first, WireExpr::Ret(_)) {
            return self.compute_wp_typed(
                first,
                current_q,
                post_ret,
                true,
                sym_env,
                mem_curr,
                path_cond,
                ret_sort,
                collect_bounds,
                ssa_counter,
                extra_decls,
                aux_vcs,
                depth + 1,
            );
        }

        if let WireExpr::DialectOp {
            dialect, op, args, ..
        } = first
        {
            if dialect == "core" && op == "theta" {
                return self.compute_theta_wp(
                    args,
                    sym_env,
                    mem_curr,
                    path_cond,
                    collect_bounds,
                    ssa_counter,
                    extra_decls,
                    aux_vcs,
                    depth + 1,
                    |_loop_val, updated_outer, updated_mem, post_path, sc, ed, av| {
                        self.compute_seq_wp_typed(
                            rest,
                            current_q,
                            post_ret,
                            is_tail,
                            &updated_outer,
                            &updated_mem,
                            &post_path,
                            ret_sort,
                            collect_bounds,
                            sc,
                            ed,
                            av,
                            depth + 1,
                        )
                    },
                );
            }
        }

        if !Self::expr_contains_ret(first) && !Self::expr_contains_theta(first) {
            let (_val, raw_next_env, next_mem) = self.eval_sym_expr_stateful(
                first,
                sym_env,
                mem_curr,
                path_cond,
                None,
                collect_bounds,
                aux_vcs,
                depth + 1,
            )?;
            let mut next_env = sym_env.to_vec();
            let mut subst_pairs = Vec::new();
            for (i, (orig, updated)) in sym_env.iter().zip(raw_next_env.iter()).enumerate() {
                if orig != updated {
                    let (fresh_t, sub) =
                        self.instantiate_fresh_for_term(updated, "__mut", ssa_counter);
                    next_env[i] = fresh_t;
                    subst_pairs.extend(sub);
                }
            }
            let aux_start = aux_vcs.len();
            let mut wp_rest = self.compute_seq_wp_typed(
                rest,
                current_q,
                post_ret,
                is_tail,
                &next_env,
                &next_mem,
                path_cond,
                ret_sort,
                collect_bounds,
                ssa_counter,
                extra_decls,
                aux_vcs,
                depth + 1,
            )?;
            for (fname, fval) in subst_pairs {
                wp_rest = wp_rest.substitute(&fname, &fval);
                for (_, avc) in &mut aux_vcs[aux_start..] {
                    *avc = avc.substitute(&fname, &fval);
                }
            }
            return Ok(wp_rest);
        }

        if let WireExpr::Gamma(cond, then_b, else_b) = first {
            let (cond_f, env_c, mem_c) = self.eval_sym_formula_stateful(
                cond,
                sym_env,
                mem_curr,
                path_cond,
                None,
                collect_bounds,
                aux_vcs,
                depth + 1,
            )?;
            let mut then_seq = Vec::with_capacity(1 + rest.len());
            then_seq.push(then_b.as_ref().clone());
            then_seq.extend_from_slice(rest);
            let mut else_seq = Vec::with_capacity(1 + rest.len());
            else_seq.push(else_b.as_ref().clone());
            else_seq.extend_from_slice(rest);

            let then_path = path_cond.clone().and(cond_f.clone());
            let else_path = path_cond.clone().and(SymFormula::Not(Box::new(cond_f.clone())));
            let wp_then = self.compute_seq_wp_typed(
                &then_seq,
                current_q,
                post_ret,
                is_tail,
                &env_c,
                &mem_c,
                &then_path,
                ret_sort,
                collect_bounds,
                ssa_counter,
                extra_decls,
                aux_vcs,
                depth + 1,
            )?;
            let wp_else = self.compute_seq_wp_typed(
                &else_seq,
                current_q,
                post_ret,
                is_tail,
                &env_c,
                &mem_c,
                &else_path,
                ret_sort,
                collect_bounds,
                ssa_counter,
                extra_decls,
                aux_vcs,
                depth + 1,
            )?;
            return Ok(cond_f
                .clone()
                .implies(wp_then)
                .and(SymFormula::Not(Box::new(cond_f)).implies(wp_else)));
        }

        let q_rest = self.compute_seq_wp_typed(
            rest,
            current_q,
            post_ret,
            is_tail,
            sym_env,
            mem_curr,
            path_cond,
            ret_sort,
            collect_bounds,
            ssa_counter,
            extra_decls,
            aux_vcs,
            depth + 1,
        )?;
        self.compute_wp_typed(
            first,
            &q_rest,
            post_ret,
            false,
            sym_env,
            mem_curr,
            path_cond,
            ret_sort,
            collect_bounds,
            ssa_counter,
            extra_decls,
            aux_vcs,
            depth + 1,
        )
    }

    #[allow(clippy::too_many_arguments, clippy::type_complexity)]
    fn compute_val_wp_with_cont(
        &self,
        expr: &WireExpr,
        sym_env: &[SymTerm],
        mem_curr: &SymTerm,
        path_cond: &SymFormula,
        collect_bounds: bool,
        ssa_counter: &mut usize,
        extra_decls: &mut Vec<(String, SmtSort)>,
        aux_vcs: &mut Vec<(String, SymFormula)>,
        depth: usize,
        cont_fn: &mut dyn FnMut(
            SymTerm,
            Vec<SymTerm>,
            SymTerm,
            SymFormula,
            &mut usize,
            &mut Vec<(String, SmtSort)>,
            &mut Vec<(String, SymFormula)>,
        ) -> Result<SymFormula, VcError>,
    ) -> Result<SymFormula, VcError> {
        if depth > MAX_VC_DEPTH {
            return Err(VcError::RecursionDepthExceeded {
                max_depth: MAX_VC_DEPTH,
            });
        }
        if !Self::expr_contains_theta(expr) {
            let (val_term, next_env, next_mem) = self.eval_sym_expr_stateful(
                expr,
                sym_env,
                mem_curr,
                path_cond,
                None,
                collect_bounds,
                aux_vcs,
                depth + 1,
            )?;
            return cont_fn(
                val_term,
                next_env,
                next_mem,
                path_cond.clone(),
                ssa_counter,
                extra_decls,
                aux_vcs,
            );
        }
        match expr {
            WireExpr::DialectOp {
                dialect, op, args, ..
            } if dialect == "core" && op == "theta" => self.compute_theta_wp(
                args,
                sym_env,
                mem_curr,
                path_cond,
                collect_bounds,
                ssa_counter,
                extra_decls,
                aux_vcs,
                depth + 1,
                |lv, env_o, mem_o, pp, sc, ed, av| cont_fn(lv, env_o, mem_o, pp, sc, ed, av),
            ),
            WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
                let base_len = sym_env.len();
                self.compute_val_wp_with_cont(
                    val,
                    sym_env,
                    mem_curr,
                    path_cond,
                    collect_bounds,
                    ssa_counter,
                    extra_decls,
                    aux_vcs,
                    depth + 1,
                    &mut |v_term, raw_env_after_val, mem1, pp1, sc1, ed1, av1| {
                        let mut subst_pairs = Vec::new();
                        let mut next_env = sym_env[..base_len].to_vec();
                        for (i, (orig, updated)) in sym_env[..base_len]
                            .iter()
                            .zip(raw_env_after_val.iter())
                            .enumerate()
                        {
                            if orig != updated {
                                let (ft, sub) =
                                    self.instantiate_fresh_for_term(updated, "__mut", sc1);
                                next_env[i] = ft;
                                subst_pairs.extend(sub);
                            }
                        }
                        let is_atomic_val = matches!(
                            v_term,
                            SymTerm::Var(_, _)
                                | SymTerm::ConstInt(_)
                                | SymTerm::ConstBv(_, _)
                                | SymTerm::SignedConstBv(_, _)
                                | SymTerm::ConstBool(_)
                        ) || matches!(&v_term, SymTerm::FuncApp(n, a, _) if a.is_empty() && is_fp_const_func_name(n));
                        if is_atomic_val {
                            next_env.push(v_term);
                        } else {
                            let (fresh_term, let_subst) =
                                self.instantiate_fresh_for_term(&v_term, "__let", sc1);
                            subst_pairs.extend(let_subst);
                            next_env.push(fresh_term);
                        }
                        let aux_start = av1.len();
                        let mut wp_b = self.compute_val_wp_with_cont(
                            body,
                            &next_env,
                            &mem1,
                            &pp1,
                            collect_bounds,
                            sc1,
                            ed1,
                            av1,
                            depth + 1,
                            &mut |b_term, mut env2, mem2, pp2, sc2, ed2, av2| {
                                env2.truncate(base_len);
                                cont_fn(b_term, env2, mem2, pp2, sc2, ed2, av2)
                            },
                        )?;
                        for (fname, fval) in subst_pairs {
                            wp_b = wp_b.substitute(&fname, &fval);
                            for (_, avc) in &mut av1[aux_start..] {
                                *avc = avc.substitute(&fname, &fval);
                            }
                        }
                        Ok(wp_b)
                    },
                )
            }
            WireExpr::AssignMut(target, val, body) => {
                let t_idx = *target as usize;
                if t_idx >= sym_env.len() {
                    return Err(VcError::UnboundVariable {
                        name: format!("AssignMut({target})"),
                    });
                }
                let slot_pos = sym_env.len() - 1 - t_idx;
                let base_len = sym_env.len();
                self.compute_val_wp_with_cont(
                    val,
                    sym_env,
                    mem_curr,
                    path_cond,
                    collect_bounds,
                    ssa_counter,
                    extra_decls,
                    aux_vcs,
                    depth + 1,
                    &mut |v_term, raw_env_after_val, mem1, pp1, sc1, ed1, av1| {
                        let coerced_val = if Self::is_composite_term(&v_term) {
                            v_term
                        } else {
                            let slot_sort = infer_term_sort(&sym_env[slot_pos])
                                .or_else(|| infer_term_sort(&v_term))
                                .unwrap_or_else(|| self.default_scalar_sort());
                            coerce_term_to_sort(&v_term, slot_sort)
                        };
                        let mut subst_pairs = Vec::new();
                        let mut next_env = sym_env[..base_len].to_vec();
                        for (i, (orig, updated)) in sym_env[..base_len]
                            .iter()
                            .zip(raw_env_after_val.iter())
                            .enumerate()
                        {
                            if i != slot_pos && orig != updated {
                                let (ft, sub) =
                                    self.instantiate_fresh_for_term(updated, "__mut", sc1);
                                next_env[i] = ft;
                                subst_pairs.extend(sub);
                            }
                        }
                        let (fresh_term, slot_subst) =
                            self.instantiate_fresh_for_term(&coerced_val, "__mut", sc1);
                        subst_pairs.extend(slot_subst);
                        next_env[slot_pos] = fresh_term;
                        let aux_start = av1.len();
                        let mut wp_b = self.compute_val_wp_with_cont(
                            body,
                            &next_env,
                            &mem1,
                            &pp1,
                            collect_bounds,
                            sc1,
                            ed1,
                            av1,
                            depth + 1,
                            cont_fn,
                        )?;
                        for (fname, fval) in subst_pairs {
                            wp_b = wp_b.substitute(&fname, &fval);
                            for (_, avc) in &mut av1[aux_start..] {
                                *avc = avc.substitute(&fname, &fval);
                            }
                        }
                        Ok(wp_b)
                    },
                )
            }
            WireExpr::Gamma(cond, then_b, else_b) => {
                let (cond_f, env_c, mem_c) = self.eval_sym_formula_stateful(
                    cond,
                    sym_env,
                    mem_curr,
                    path_cond,
                    None,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let then_path = path_cond.clone().and(cond_f.clone());
                let else_path = path_cond.clone().and(SymFormula::Not(Box::new(cond_f.clone())));
                let wp_then = self.compute_val_wp_with_cont(
                    then_b,
                    &env_c,
                    &mem_c,
                    &then_path,
                    collect_bounds,
                    ssa_counter,
                    extra_decls,
                    aux_vcs,
                    depth + 1,
                    cont_fn,
                )?;
                let wp_else = self.compute_val_wp_with_cont(
                    else_b,
                    &env_c,
                    &mem_c,
                    &else_path,
                    collect_bounds,
                    ssa_counter,
                    extra_decls,
                    aux_vcs,
                    depth + 1,
                    cont_fn,
                )?;
                Ok(cond_f
                    .clone()
                    .implies(wp_then)
                    .and(SymFormula::Not(Box::new(cond_f)).implies(wp_else)))
            }
            WireExpr::RegionScope(_, inner) => self.compute_val_wp_with_cont(
                inner,
                sym_env,
                mem_curr,
                path_cond,
                collect_bounds,
                ssa_counter,
                extra_decls,
                aux_vcs,
                depth + 1,
                cont_fn,
            ),
            WireExpr::Block(stmts) => {
                if stmts.is_empty() {
                    return cont_fn(
                        self.unit_term(),
                        sym_env.to_vec(),
                        mem_curr.clone(),
                        path_cond.clone(),
                        ssa_counter,
                        extra_decls,
                        aux_vcs,
                    );
                }
                if stmts.len() == 1 {
                    return self.compute_val_wp_with_cont(
                        &stmts[0],
                        sym_env,
                        mem_curr,
                        path_cond,
                        collect_bounds,
                        ssa_counter,
                        extra_decls,
                        aux_vcs,
                        depth + 1,
                        cont_fn,
                    );
                }
                let rest_block = WireExpr::Block(stmts[1..].to_vec());
                self.compute_val_wp_with_cont(
                    &stmts[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    collect_bounds,
                    ssa_counter,
                    extra_decls,
                    aux_vcs,
                    depth + 1,
                    &mut |_v0, env1, mem1, pp1, sc1, ed1, av1| {
                        self.compute_val_wp_with_cont(
                            &rest_block,
                            &env1,
                            &mem1,
                            &pp1,
                            collect_bounds,
                            sc1,
                            ed1,
                            av1,
                            depth + 1,
                            cont_fn,
                        )
                    },
                )
            }
            other => Err(VcError::UnsupportedExpr {
                expr_kind: format!("{other:?}"),
                reason: "compound expression containing core.theta cannot be lowered directly"
                    .into(),
            }),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn compute_wp_typed(
        &self,
        expr: &WireExpr,
        current_q: &SymFormula,
        post_ret: &SymFormula,
        is_tail: bool,
        sym_env: &[SymTerm],
        mem_curr: &SymTerm,
        path_cond: &SymFormula,
        ret_sort: SmtSort,
        collect_bounds: bool,
        ssa_counter: &mut usize,
        extra_decls: &mut Vec<(String, SmtSort)>,
        aux_vcs: &mut Vec<(String, SymFormula)>,
        depth: usize,
    ) -> Result<SymFormula, VcError> {
        if depth > MAX_VC_DEPTH {
            return Err(VcError::RecursionDepthExceeded {
                max_depth: MAX_VC_DEPTH,
            });
        }

        match expr {
            WireExpr::Gamma(cond, then_b, else_b) => {
                let (cond_f, env_c, mem_c) = self.eval_sym_formula_stateful(
                    cond,
                    sym_env,
                    mem_curr,
                    path_cond,
                    None,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let then_path = path_cond.clone().and(cond_f.clone());
                let else_path = path_cond.clone().and(SymFormula::Not(Box::new(cond_f.clone())));
                let wp_then = self.compute_wp_typed(
                    then_b,
                    current_q,
                    post_ret,
                    is_tail,
                    &env_c,
                    &mem_c,
                    &then_path,
                    ret_sort,
                    collect_bounds,
                    ssa_counter,
                    extra_decls,
                    aux_vcs,
                    depth + 1,
                )?;
                let wp_else = self.compute_wp_typed(
                    else_b,
                    current_q,
                    post_ret,
                    is_tail,
                    &env_c,
                    &mem_c,
                    &else_path,
                    ret_sort,
                    collect_bounds,
                    ssa_counter,
                    extra_decls,
                    aux_vcs,
                    depth + 1,
                )?;
                Ok(cond_f
                    .clone()
                    .implies(wp_then)
                    .and(SymFormula::Not(Box::new(cond_f)).implies(wp_else)))
            }

            WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
                if let WireExpr::DialectOp {
                    dialect, op, args, ..
                } = val.as_ref()
                {
                    if dialect == "core" && op == "theta" {
                        return self.compute_theta_wp(
                            args,
                            sym_env,
                            mem_curr,
                            path_cond,
                            collect_bounds,
                            ssa_counter,
                            extra_decls,
                            aux_vcs,
                            depth + 1,
                            |loop_val,
                             mut updated_outer,
                             updated_mem,
                             post_path,
                             ssa_c,
                             e_decls,
                             a_vcs| {
                                let (fresh_term, subst_pairs) =
                                    self.instantiate_fresh_for_term(&loop_val, "__let", ssa_c);
                                updated_outer.push(fresh_term);
                                let aux_start = a_vcs.len();
                                let mut wp_b = self.compute_wp_typed(
                                    body,
                                    current_q,
                                    post_ret,
                                    is_tail,
                                    &updated_outer,
                                    &updated_mem,
                                    &post_path,
                                    ret_sort,
                                    collect_bounds,
                                    ssa_c,
                                    e_decls,
                                    a_vcs,
                                    depth + 1,
                                )?;
                                for (fname, fval) in subst_pairs {
                                    wp_b = wp_b.substitute(&fname, &fval);
                                    for (_, avc) in &mut a_vcs[aux_start..] {
                                        *avc = avc.substitute(&fname, &fval);
                                    }
                                }
                                Ok(wp_b)
                            },
                        );
                    }
                }

                if Self::expr_contains_theta(val) {
                    let base_len = sym_env.len();
                    return self.compute_val_wp_with_cont(
                        val,
                        sym_env,
                        mem_curr,
                        path_cond,
                        collect_bounds,
                        ssa_counter,
                        extra_decls,
                        aux_vcs,
                        depth + 1,
                        &mut |v_term, raw_env_after_val, mem1, post_path, ssa_c, e_decls, a_vcs| {
                            let mut subst_pairs = Vec::new();
                            let mut next_env = sym_env[..base_len].to_vec();
                            for (i, (orig, updated)) in sym_env[..base_len]
                                .iter()
                                .zip(raw_env_after_val.iter())
                                .enumerate()
                            {
                                if orig != updated {
                                    let (ft, sub) =
                                        self.instantiate_fresh_for_term(updated, "__mut", ssa_c);
                                    next_env[i] = ft;
                                    subst_pairs.extend(sub);
                                }
                            }
                            let is_atomic_val = matches!(
                                v_term,
                                SymTerm::Var(_, _)
                                    | SymTerm::ConstInt(_)
                                    | SymTerm::ConstBv(_, _)
                                    | SymTerm::SignedConstBv(_, _)
                                    | SymTerm::ConstBool(_)
                            ) || matches!(&v_term, SymTerm::FuncApp(n, a, _) if a.is_empty() && is_fp_const_func_name(n));
                            if is_atomic_val {
                                next_env.push(v_term);
                            } else {
                                let (fresh_term, let_subst) =
                                    self.instantiate_fresh_for_term(&v_term, "__let", ssa_c);
                                subst_pairs.extend(let_subst);
                                next_env.push(fresh_term);
                            }
                            let aux_start = a_vcs.len();
                            let mut wp_b = self.compute_wp_typed(
                                body,
                                current_q,
                                post_ret,
                                is_tail,
                                &next_env,
                                &mem1,
                                &post_path,
                                ret_sort,
                                collect_bounds,
                                ssa_c,
                                e_decls,
                                a_vcs,
                                depth + 1,
                            )?;
                            for (fname, fval) in subst_pairs {
                                wp_b = wp_b.substitute(&fname, &fval);
                                for (_, avc) in &mut a_vcs[aux_start..] {
                                    *avc = avc.substitute(&fname, &fval);
                                }
                            }
                            Ok(wp_b)
                        },
                    );
                }

                let (val_term, raw_env_after_val, mem_after_val) = self.eval_sym_expr_stateful(
                    val,
                    sym_env,
                    mem_curr,
                    path_cond,
                    None,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let mut subst_pairs = Vec::new();
                let mut next_env = sym_env.to_vec();
                for (i, (orig, updated)) in sym_env.iter().zip(raw_env_after_val.iter()).enumerate()
                {
                    if orig != updated {
                        let (ft, sub) =
                            self.instantiate_fresh_for_term(updated, "__mut", ssa_counter);
                        next_env[i] = ft;
                        subst_pairs.extend(sub);
                    }
                }
                let is_atomic_val = matches!(
                    val_term,
                    SymTerm::Var(_, _)
                        | SymTerm::ConstInt(_)
                        | SymTerm::ConstBv(_, _)
                        | SymTerm::SignedConstBv(_, _)
                        | SymTerm::ConstBool(_)
                ) || matches!(&val_term, SymTerm::FuncApp(n, a, _) if a.is_empty() && is_fp_const_func_name(n));
                if is_atomic_val {
                    next_env.push(val_term);
                } else {
                    let (fresh_term, let_subst) =
                        self.instantiate_fresh_for_term(&val_term, "__let", ssa_counter);
                    subst_pairs.extend(let_subst);
                    next_env.push(fresh_term);
                }

                let aux_start = aux_vcs.len();
                let mut wp_body = self.compute_wp_typed(
                    body,
                    current_q,
                    post_ret,
                    is_tail,
                    &next_env,
                    &mem_after_val,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    ssa_counter,
                    extra_decls,
                    aux_vcs,
                    depth + 1,
                )?;
                for (fname, fval) in subst_pairs {
                    wp_body = wp_body.substitute(&fname, &fval);
                    for (_, avc) in &mut aux_vcs[aux_start..] {
                        *avc = avc.substitute(&fname, &fval);
                    }
                }
                Ok(wp_body)
            }

            WireExpr::AssignMut(target, val, body) => {
                let t_idx = *target as usize;
                if t_idx >= sym_env.len() {
                    return Err(VcError::UnboundVariable {
                        name: format!("AssignMut({target})"),
                    });
                }
                if Self::expr_contains_theta(val) {
                    let slot_pos = sym_env.len() - 1 - t_idx;
                    let base_len = sym_env.len();
                    return self.compute_val_wp_with_cont(
                        val,
                        sym_env,
                        mem_curr,
                        path_cond,
                        collect_bounds,
                        ssa_counter,
                        extra_decls,
                        aux_vcs,
                        depth + 1,
                        &mut |v_term, raw_env_after_val, mem1, post_path, ssa_c, e_decls, a_vcs| {
                            let coerced_val = if Self::is_composite_term(&v_term) {
                                v_term
                            } else {
                                let slot_sort = infer_term_sort(&sym_env[slot_pos])
                                    .or_else(|| infer_term_sort(&v_term))
                                    .unwrap_or_else(|| self.default_scalar_sort());
                                coerce_term_to_sort(&v_term, slot_sort)
                            };
                            let mut subst_pairs = Vec::new();
                            let mut next_env = sym_env[..base_len].to_vec();
                            for (i, (orig, updated)) in sym_env[..base_len]
                                .iter()
                                .zip(raw_env_after_val.iter())
                                .enumerate()
                            {
                                if i != slot_pos && orig != updated {
                                    let (ft, sub) =
                                        self.instantiate_fresh_for_term(updated, "__mut", ssa_c);
                                    next_env[i] = ft;
                                    subst_pairs.extend(sub);
                                }
                            }
                            let (fresh_term, slot_subst) =
                                self.instantiate_fresh_for_term(&coerced_val, "__mut", ssa_c);
                            subst_pairs.extend(slot_subst);
                            next_env[slot_pos] = fresh_term;
                            let aux_start = a_vcs.len();
                            let mut wp_b = self.compute_wp_typed(
                                body,
                                current_q,
                                post_ret,
                                is_tail,
                                &next_env,
                                &mem1,
                                &post_path,
                                ret_sort,
                                collect_bounds,
                                ssa_c,
                                e_decls,
                                a_vcs,
                                depth + 1,
                            )?;
                            for (fname, fval) in subst_pairs {
                                wp_b = wp_b.substitute(&fname, &fval);
                                for (_, avc) in &mut a_vcs[aux_start..] {
                                    *avc = avc.substitute(&fname, &fval);
                                }
                            }
                            Ok(wp_b)
                        },
                    );
                }

                let (val_term, raw_env_after_val, mem_after_val) = self.eval_sym_expr_stateful(
                    val,
                    sym_env,
                    mem_curr,
                    path_cond,
                    None,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let slot_pos = sym_env.len() - 1 - t_idx;
                let coerced_val = if Self::is_composite_term(&val_term) {
                    val_term
                } else {
                    let slot_sort = infer_term_sort(&sym_env[slot_pos])
                        .or_else(|| infer_term_sort(&val_term))
                        .unwrap_or_else(|| self.default_scalar_sort());
                    coerce_term_to_sort(&val_term, slot_sort)
                };

                let mut subst_pairs = Vec::new();
                let mut next_env = sym_env.to_vec();
                for (i, (orig, updated)) in sym_env.iter().zip(raw_env_after_val.iter()).enumerate()
                {
                    if i != slot_pos && orig != updated {
                        let (ft, sub) =
                            self.instantiate_fresh_for_term(updated, "__mut", ssa_counter);
                        next_env[i] = ft;
                        subst_pairs.extend(sub);
                    }
                }
                let (fresh_term, slot_subst) =
                    self.instantiate_fresh_for_term(&coerced_val, "__mut", ssa_counter);
                subst_pairs.extend(slot_subst);
                next_env[slot_pos] = fresh_term;

                let aux_start = aux_vcs.len();
                let mut wp_body = self.compute_wp_typed(
                    body,
                    current_q,
                    post_ret,
                    is_tail,
                    &next_env,
                    &mem_after_val,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    ssa_counter,
                    extra_decls,
                    aux_vcs,
                    depth + 1,
                )?;
                for (fname, fval) in subst_pairs {
                    wp_body = wp_body.substitute(&fname, &fval);
                    for (_, avc) in &mut aux_vcs[aux_start..] {
                        *avc = avc.substitute(&fname, &fval);
                    }
                }
                Ok(wp_body)
            }

            WireExpr::Block(stmts) => self.compute_seq_wp_typed(
                stmts,
                current_q,
                post_ret,
                is_tail,
                sym_env,
                mem_curr,
                path_cond,
                ret_sort,
                collect_bounds,
                ssa_counter,
                extra_decls,
                aux_vcs,
                depth + 1,
            ),

            WireExpr::RegionScope(_, body) => self.compute_wp_typed(
                body,
                current_q,
                post_ret,
                is_tail,
                sym_env,
                mem_curr,
                path_cond,
                ret_sort,
                collect_bounds,
                ssa_counter,
                extra_decls,
                aux_vcs,
                depth + 1,
            ),

            WireExpr::Dup(idx) | WireExpr::Drop(idx) | WireExpr::DropReuse(idx) => {
                if (*idx as usize) >= sym_env.len() {
                    return Err(VcError::UnboundVariable {
                        name: format!("Var({idx})"),
                    });
                }
                if is_tail {
                    self.substitute_exit_in_post(
                        post_ret,
                        &self.unit_term(),
                        sym_env,
                        mem_curr,
                        ret_sort,
                    )
                } else {
                    Ok(current_q.clone())
                }
            }

            // Early or tail `Ret(e)` ALWAYS binds function-exit `post_ret` and discards trailing dead statements!
            WireExpr::Ret(inner) => {
                if Self::expr_contains_theta(inner) {
                    return self.compute_val_wp_with_cont(
                        inner,
                        sym_env,
                        mem_curr,
                        path_cond,
                        collect_bounds,
                        ssa_counter,
                        extra_decls,
                        aux_vcs,
                        depth + 1,
                        &mut |loop_val, updated_outer, updated_mem, _pp, _sc, _ed, _av| {
                            self.substitute_exit_in_post(
                                post_ret,
                                &loop_val,
                                &updated_outer,
                                &updated_mem,
                                ret_sort,
                            )
                        },
                    );
                }
                let (raw_term, next_env, next_mem) = self.eval_sym_expr_stateful(
                    inner,
                    sym_env,
                    mem_curr,
                    path_cond,
                    None,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                self.substitute_exit_in_post(post_ret, &raw_term, &next_env, &next_mem, ret_sort)
            }

            WireExpr::DialectOp {
                dialect, op, args, ..
            } if dialect == "core" && op == "theta" => self.compute_theta_wp(
                args,
                sym_env,
                mem_curr,
                path_cond,
                collect_bounds,
                ssa_counter,
                extra_decls,
                aux_vcs,
                depth + 1,
                |loop_val, updated_outer, updated_mem, _pp, _sc, _ed, _av| {
                    if is_tail {
                        self.substitute_exit_in_post(
                            post_ret,
                            &loop_val,
                            &updated_outer,
                            &updated_mem,
                            ret_sort,
                        )
                    } else {
                        Ok(current_q.clone())
                    }
                },
            ),

            WireExpr::ConstUnit if !is_tail => Ok(current_q.clone()),

            other => {
                let (raw_term, next_env, next_mem) = self.eval_sym_expr_stateful(
                    other,
                    sym_env,
                    mem_curr,
                    path_cond,
                    None,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                if is_tail {
                    self.substitute_exit_in_post(
                        post_ret, &raw_term, &next_env, &next_mem, ret_sort,
                    )
                } else {
                    Ok(current_q.clone())
                }
            }
        }
    }

    fn unit_term(&self) -> SymTerm {
        if self.prefer_bitvectors {
            SymTerm::ConstBv(0, 1)
        } else {
            SymTerm::ConstInt(0)
        }
    }

    pub fn expr_to_formula(&self, expr: &WireExpr, env: &[String]) -> Result<SymFormula, VcError> {
        let sym_env = self.untyped_env_to_sym(env);
        let ret_sort = self.default_scalar_sort();
        self.sym_expr_to_formula_depth(expr, &sym_env, Some(ret_sort), 0)
    }

    pub fn expr_to_term(&self, expr: &WireExpr, env: &[String]) -> Result<SymTerm, VcError> {
        let sym_env = self.untyped_env_to_sym(env);
        let ret_sort = self.default_scalar_sort();
        self.sym_expr_to_term_depth(expr, &sym_env, Some(ret_sort), 0)
    }

    /// Lowers `expr` to a `SymFormula` directly over a symbolic environment `sym_env`.
    pub fn sym_expr_to_formula(
        &self,
        expr: &WireExpr,
        sym_env: &[SymTerm],
        ret_sort: Option<SmtSort>,
    ) -> Result<SymFormula, VcError> {
        self.sym_expr_to_formula_depth(expr, sym_env, ret_sort, 0)
    }

    /// Lowers `expr` to a `SymTerm` directly over a symbolic environment `sym_env`.
    pub fn sym_expr_to_term(
        &self,
        expr: &WireExpr,
        sym_env: &[SymTerm],
        ret_sort: Option<SmtSort>,
    ) -> Result<SymTerm, VcError> {
        self.sym_expr_to_term_depth(expr, sym_env, ret_sort, 0)
    }

    pub(crate) fn collect_term_aux_obligations(
        &self,
        expr: &WireExpr,
        sym_env: &[SymTerm],
        ret_sort: Option<SmtSort>,
        aux_vcs: &mut Vec<(String, SymFormula)>,
    ) -> Result<(), VcError> {
        let mem_init = SymTerm::Var("__mem_0".into(), SmtSort::ArrayBv64);
        let _ = self.eval_sym_expr_stateful(
            expr,
            sym_env,
            &mem_init,
            &SymFormula::True,
            ret_sort,
            true,
            aux_vcs,
            0,
        )?;
        Ok(())
    }

    pub(crate) fn collect_formula_aux_obligations(
        &self,
        expr: &WireExpr,
        sym_env: &[SymTerm],
        aux_vcs: &mut Vec<(String, SymFormula)>,
    ) -> Result<(), VcError> {
        let mem_init = SymTerm::Var("__mem_0".into(), SmtSort::ArrayBv64);
        let _ = self.eval_sym_formula_stateful(
            expr,
            sym_env,
            &mem_init,
            &SymFormula::True,
            None,
            true,
            aux_vcs,
            0,
        )?;
        Ok(())
    }

    fn sym_expr_to_formula_depth(
        &self,
        expr: &WireExpr,
        sym_env: &[SymTerm],
        ret_sort: Option<SmtSort>,
        depth: usize,
    ) -> Result<SymFormula, VcError> {
        let mem_init = SymTerm::Var(
            if ret_sort.is_some() {
                "__mem_post"
            } else {
                "__mem_0"
            }
            .into(),
            SmtSort::ArrayBv64,
        );
        let mut dummy_vcs = Vec::new();
        let (f, _, _) = self.eval_sym_formula_stateful(
            expr,
            sym_env,
            &mem_init,
            &SymFormula::True,
            ret_sort,
            false,
            &mut dummy_vcs,
            depth,
        )?;
        Ok(f)
    }

    fn sym_expr_to_term_depth(
        &self,
        expr: &WireExpr,
        sym_env: &[SymTerm],
        ret_sort: Option<SmtSort>,
        depth: usize,
    ) -> Result<SymTerm, VcError> {
        let mem_init = SymTerm::Var(
            if ret_sort.is_some() {
                "__mem_post"
            } else {
                "__mem_0"
            }
            .into(),
            SmtSort::ArrayBv64,
        );
        let mut dummy_vcs = Vec::new();
        let (t, _, _) = self.eval_sym_expr_stateful(
            expr,
            sym_env,
            &mem_init,
            &SymFormula::True,
            ret_sort,
            false,
            &mut dummy_vcs,
            depth,
        )?;
        Ok(t)
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn eval_sym_formula_stateful(
        &self,
        expr: &WireExpr,
        sym_env: &[SymTerm],
        mem_curr: &SymTerm,
        path_cond: &SymFormula,
        ret_sort: Option<SmtSort>,
        collect_bounds: bool,
        aux_vcs: &mut Vec<(String, SymFormula)>,
        depth: usize,
    ) -> Result<(SymFormula, Vec<SymTerm>, SymTerm), VcError> {
        if depth > MAX_VC_DEPTH {
            return Err(VcError::RecursionDepthExceeded {
                max_depth: MAX_VC_DEPTH,
            });
        }
        match expr {
            WireExpr::ConstBool(b) => Ok((
                if *b {
                    SymFormula::True
                } else {
                    SymFormula::False
                },
                sym_env.to_vec(),
                mem_curr.clone(),
            )),
            WireExpr::Le(l, r) => {
                let (tl, env1, mem1) = self.eval_sym_expr_stateful(
                    l,
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (tr, env2, mem2) = self.eval_sym_expr_stateful(
                    r,
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (al, ar) = align_rel_pair(tl, tr);
                Ok((SymFormula::Le(al, ar), env2, mem2))
            }
            WireExpr::Eq(l, r) => {
                let (tl, env1, mem1) = self.eval_sym_expr_stateful(
                    l,
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (tr, env2, mem2) = self.eval_sym_expr_stateful(
                    r,
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                Ok((Self::build_eq_or_neq_formula(tl, tr, false), env2, mem2))
            }
            WireExpr::Binary(op, l, r) => match op.as_str() {
                "<" | "<=" | ">" | ">=" | "==" | "!=" => {
                    let (tl, env1, mem1) = self.eval_sym_expr_stateful(
                        l,
                        sym_env,
                        mem_curr,
                        path_cond,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    let (tr, env2, mem2) = self.eval_sym_expr_stateful(
                        r,
                        &env1,
                        &mem1,
                        path_cond,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    let f = match op.as_str() {
                        "<" => {
                            let (al, ar) = align_rel_pair(tl, tr);
                            SymFormula::Lt(al, ar)
                        }
                        "<=" => {
                            let (al, ar) = align_rel_pair(tl, tr);
                            SymFormula::Le(al, ar)
                        }
                        ">" => {
                            let (al, ar) = align_rel_pair(tl, tr);
                            SymFormula::Gt(al, ar)
                        }
                        ">=" => {
                            let (al, ar) = align_rel_pair(tl, tr);
                            SymFormula::Ge(al, ar)
                        }
                        "==" => Self::build_eq_or_neq_formula(tl, tr, false),
                        _ => Self::build_eq_or_neq_formula(tl, tr, true),
                    };
                    Ok((f, env2, mem2))
                }
                "&&" | "and" => {
                    let (fl, env1, mem1) = self.eval_sym_formula_stateful(
                        l,
                        sym_env,
                        mem_curr,
                        path_cond,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    let rhs_path = path_cond.clone().and(fl.clone());
                    let (fr, env2, mem2) = self.eval_sym_formula_stateful(
                        r,
                        &env1,
                        &mem1,
                        &rhs_path,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    let merged_env = env1
                        .iter()
                        .zip(env2.iter())
                        .map(|(e1, e2)| Self::merge_ite_term(&fl, e2, e1))
                        .collect();
                    let merged_mem = Self::merge_ite_term(&fl, &mem2, &mem1);
                    Ok((fl.and(fr), merged_env, merged_mem))
                }
                "||" | "or" => {
                    let (fl, env1, mem1) = self.eval_sym_formula_stateful(
                        l,
                        sym_env,
                        mem_curr,
                        path_cond,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    let rhs_path = path_cond
                        .clone()
                        .and(SymFormula::Not(Box::new(fl.clone())));
                    let (fr, env2, mem2) = self.eval_sym_formula_stateful(
                        r,
                        &env1,
                        &mem1,
                        &rhs_path,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    let merged_env = env1
                        .iter()
                        .zip(env2.iter())
                        .map(|(e1, e2)| Self::merge_ite_term(&fl, e1, e2))
                        .collect();
                    let merged_mem = Self::merge_ite_term(&fl, &mem1, &mem2);
                    Ok((fl.or(fr), merged_env, merged_mem))
                }
                "=>" => {
                    let (fl, env1, mem1) = self.eval_sym_formula_stateful(
                        l,
                        sym_env,
                        mem_curr,
                        path_cond,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    let rhs_path = path_cond.clone().and(fl.clone());
                    let (fr, env2, mem2) = self.eval_sym_formula_stateful(
                        r,
                        &env1,
                        &mem1,
                        &rhs_path,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    let merged_env = env1
                        .iter()
                        .zip(env2.iter())
                        .map(|(e1, e2)| Self::merge_ite_term(&fl, e2, e1))
                        .collect();
                    let merged_mem = Self::merge_ite_term(&fl, &mem2, &mem1);
                    Ok((fl.implies(fr), merged_env, merged_mem))
                }
                other => Err(VcError::UnsupportedExpr {
                    expr_kind: format!("binary '{other}'"),
                    reason: "unknown binary relational operator in formula".into(),
                }),
            },
            WireExpr::Unary(op, inner) if op == "!" || op == "not" => {
                let (f, env1, mem1) = self.eval_sym_formula_stateful(
                    inner,
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                Ok((SymFormula::Not(Box::new(f)), env1, mem1))
            }
            WireExpr::Gamma(cond, then_b, else_b) => {
                let (fc, env_c, mem_c) = self.eval_sym_formula_stateful(
                    cond,
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let then_path = path_cond.clone().and(fc.clone());
                let else_path = path_cond.clone().and(SymFormula::Not(Box::new(fc.clone())));
                let (ft, env_t, mem_t) = self.eval_sym_formula_stateful(
                    then_b,
                    &env_c,
                    &mem_c,
                    &then_path,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (fe, env_e, mem_e) = self.eval_sym_formula_stateful(
                    else_b,
                    &env_c,
                    &mem_c,
                    &else_path,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let merged_env = env_t
                    .iter()
                    .zip(env_e.iter())
                    .map(|(a, b)| Self::merge_ite_term(&fc, a, b))
                    .collect();
                let merged_mem = Self::merge_ite_term(&fc, &mem_t, &mem_e);
                let f = fc
                    .clone()
                    .implies(ft)
                    .and(SymFormula::Not(Box::new(fc)).implies(fe));
                Ok((f, merged_env, merged_mem))
            }
            WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
                let (vt, mut env1, mem1) = self.eval_sym_expr_stateful(
                    val,
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let base_len = env1.len();
                env1.push(vt);
                let (fb, mut env2, mem2) = self.eval_sym_formula_stateful(
                    body,
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                env2.truncate(base_len);
                Ok((fb, env2, mem2))
            }
            WireExpr::AssignMut(target, val, body) => {
                let (vt, mut env1, mem1) = self.eval_sym_expr_stateful(
                    val,
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let t_idx = *target as usize;
                if t_idx >= env1.len() {
                    return Err(VcError::UnboundVariable {
                        name: format!("AssignMut({target})"),
                    });
                }
                let pos = env1.len() - 1 - t_idx;
                env1[pos] = vt;
                self.eval_sym_formula_stateful(
                    body,
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )
            }
            WireExpr::Block(stmts) => {
                if stmts.is_empty() {
                    return Ok((SymFormula::False, sym_env.to_vec(), mem_curr.clone()));
                }
                let mut cur_env = sym_env.to_vec();
                let mut cur_mem = mem_curr.clone();
                for s in &stmts[..stmts.len() - 1] {
                    let (_, next_e, next_m) = self.eval_sym_expr_stateful(
                        s,
                        &cur_env,
                        &cur_mem,
                        path_cond,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    cur_env = next_e;
                    cur_mem = next_m;
                }
                self.eval_sym_formula_stateful(
                    &stmts[stmts.len() - 1],
                    &cur_env,
                    &cur_mem,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )
            }
            WireExpr::FieldAccess(_, _) => {
                let (t, env1, mem1) = self.eval_sym_expr_stateful(
                    expr,
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let f = match infer_term_sort(&t) {
                    Some(SmtSort::Bool) => SymFormula::Eq(t, SymTerm::ConstBool(true)),
                    Some(SmtSort::Float64) => SymFormula::Neq(t, fp64_const_term(0)),
                    Some(SmtSort::Float32) => SymFormula::Neq(t, fp32_const_term(0)),
                    Some(SmtSort::BitVec(w)) | Some(SmtSort::SignedBitVec(w)) => {
                        SymFormula::Neq(t, SymTerm::ConstBv(0, w))
                    }
                    _ => SymFormula::Neq(t, SymTerm::ConstInt(0)),
                };
                Ok((f, env1, mem1))
            }
            WireExpr::Var(idx) => {
                let t = self.resolve_sym_var(*idx, sym_env)?;
                let b_term = match t {
                    SymTerm::Var(name, _) => SymTerm::Var(name, SmtSort::Bool),
                    other => other,
                };
                Ok((
                    SymFormula::Eq(b_term, SymTerm::ConstBool(true)),
                    sym_env.to_vec(),
                    mem_curr.clone(),
                ))
            }
            WireExpr::FreeVar(name) => {
                if name == "ret" {
                    let rs = ret_sort.ok_or_else(|| VcError::InvalidContract {
                        clause: "ret".into(),
                        reason: "'ret' is only permitted inside ensures postconditions".into(),
                    })?;
                    let s = if rs == SmtSort::Bool {
                        SmtSort::Bool
                    } else {
                        rs
                    };
                    Ok((
                        SymFormula::Eq(SymTerm::Var("ret".into(), s), SymTerm::ConstBool(true)),
                        sym_env.to_vec(),
                        mem_curr.clone(),
                    ))
                } else {
                    Err(VcError::UnboundVariable { name: name.clone() })
                }
            }
            WireExpr::Call(_, _) => {
                let (t, env1, mem1) = self.eval_sym_expr_stateful(
                    expr,
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let f = match infer_term_sort(&t) {
                    Some(SmtSort::Bool) => SymFormula::Eq(t, SymTerm::ConstBool(true)),
                    Some(SmtSort::Float64) => SymFormula::Neq(t, fp64_const_term(0)),
                    Some(SmtSort::Float32) => SymFormula::Neq(t, fp32_const_term(0)),
                    Some(SmtSort::BitVec(w)) | Some(SmtSort::SignedBitVec(w)) => {
                        SymFormula::Neq(t, SymTerm::ConstBv(0, w))
                    }
                    _ => SymFormula::Neq(t, SymTerm::ConstInt(0)),
                };
                Ok((f, env1, mem1))
            }
            other => Err(VcError::UnsupportedExpr {
                expr_kind: format!("{other:?}"),
                reason: "cannot interpret expression as boolean formula".into(),
            }),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn eval_sym_expr_stateful(
        &self,
        expr: &WireExpr,
        sym_env: &[SymTerm],
        mem_curr: &SymTerm,
        path_cond: &SymFormula,
        ret_sort: Option<SmtSort>,
        collect_bounds: bool,
        aux_vcs: &mut Vec<(String, SymFormula)>,
        depth: usize,
    ) -> Result<(SymTerm, Vec<SymTerm>, SymTerm), VcError> {
        if depth > MAX_VC_DEPTH {
            return Err(VcError::RecursionDepthExceeded {
                max_depth: MAX_VC_DEPTH,
            });
        }
        match expr {
            WireExpr::ConstUnit | WireExpr::Dup(_) | WireExpr::Drop(_) | WireExpr::DropReuse(_) => {
                Ok((self.unit_term(), sym_env.to_vec(), mem_curr.clone()))
            }
            WireExpr::ConstU64(n) => {
                let t = if self.prefer_bitvectors {
                    SymTerm::ConstBv(*n, 64)
                } else if let Ok(signed) = i64::try_from(*n) {
                    SymTerm::ConstInt(signed)
                } else {
                    return Err(VcError::UnsupportedExpr {
                        expr_kind: format!("ConstU64({n})"),
                        reason: "u64 literal > i64::MAX requires QF_BV bitvector mode".into(),
                    });
                };
                Ok((t, sym_env.to_vec(), mem_curr.clone()))
            }
            WireExpr::ConstI64(n) => {
                Ok((SymTerm::ConstInt(*n), sym_env.to_vec(), mem_curr.clone()))
            }
            WireExpr::ConstF64(bits) => Ok((
                fp64_const_term(*bits),
                sym_env.to_vec(),
                mem_curr.clone(),
            )),
            WireExpr::ConstBool(b) => {
                Ok((SymTerm::ConstBool(*b), sym_env.to_vec(), mem_curr.clone()))
            }
            WireExpr::StringLit(s) => Ok((
                Self::build_string_lit_sym_term(s),
                sym_env.to_vec(),
                mem_curr.clone(),
            )),
            WireExpr::Var(idx) => {
                let t = self.resolve_sym_var(*idx, sym_env)?;
                Ok((t, sym_env.to_vec(), mem_curr.clone()))
            }
            WireExpr::FreeVar(name) => {
                if name == "ret" {
                    let rs = ret_sort.ok_or_else(|| VcError::InvalidContract {
                        clause: "ret".into(),
                        reason: "'ret' is only permitted inside ensures postconditions".into(),
                    })?;
                    if let Some(ref rst) = self.ret_struct_term {
                        return Ok((rst.clone(), sym_env.to_vec(), mem_curr.clone()));
                    }
                    Ok((
                        SymTerm::Var("ret".into(), rs),
                        sym_env.to_vec(),
                        mem_curr.clone(),
                    ))
                } else {
                    Err(VcError::UnboundVariable { name: name.clone() })
                }
            }
            WireExpr::Add(l, r) => {
                let (tl, env1, mem1) = self.eval_sym_expr_stateful(
                    l,
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (tr, env2, mem2) = self.eval_sym_expr_stateful(
                    r,
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                Ok((SymTerm::Add(Box::new(tl), Box::new(tr)), env2, mem2))
            }
            WireExpr::Sub(l, r) => {
                let (tl, env1, mem1) = self.eval_sym_expr_stateful(
                    l,
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (tr, env2, mem2) = self.eval_sym_expr_stateful(
                    r,
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                Ok((SymTerm::Sub(Box::new(tl), Box::new(tr)), env2, mem2))
            }
            WireExpr::Mul(l, r) => {
                let (tl, env1, mem1) = self.eval_sym_expr_stateful(
                    l,
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (tr, env2, mem2) = self.eval_sym_expr_stateful(
                    r,
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                Ok((SymTerm::Mul(Box::new(tl), Box::new(tr)), env2, mem2))
            }
            WireExpr::Le(_, _) | WireExpr::Eq(_, _) => {
                let (f, env1, mem1) = self.eval_sym_formula_stateful(
                    expr,
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                Ok((
                    SymTerm::Ite(
                        Box::new(f),
                        Box::new(SymTerm::ConstBool(true)),
                        Box::new(SymTerm::ConstBool(false)),
                    ),
                    env1,
                    mem1,
                ))
            }
            WireExpr::Binary(op, l, r) => match op.as_str() {
                "+" | "-" | "*" | "/" | "div" | "%" | "mod" | "&" | "|" | "^" | "<<" | ">>" => {
                    let (tl, env1, mem1) = self.eval_sym_expr_stateful(
                        l,
                        sym_env,
                        mem_curr,
                        path_cond,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    let (tr, env2, mem2) = self.eval_sym_expr_stateful(
                        r,
                        &env1,
                        &mem1,
                        path_cond,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    let bl = Box::new(tl);
                    let br = Box::new(tr);
                    let term = match op.as_str() {
                        "+" => SymTerm::Add(bl, br),
                        "-" => SymTerm::Sub(bl, br),
                        "*" => SymTerm::Mul(bl, br),
                        "/" | "div" => SymTerm::Div(bl, br),
                        "%" | "mod" => SymTerm::Mod(bl, br),
                        "&" => SymTerm::BitAnd(bl, br),
                        "|" => SymTerm::BitOr(bl, br),
                        "^" => SymTerm::BitXor(bl, br),
                        "<<" => SymTerm::Shl(bl, br),
                        _ => SymTerm::Shr(bl, br),
                    };
                    Ok((term, env2, mem2))
                }
                "<" | "<=" | ">" | ">=" | "==" | "!=" | "&&" | "||" | "and" | "or" | "=>" => {
                    let (f, env1, mem1) = self.eval_sym_formula_stateful(
                        expr,
                        sym_env,
                        mem_curr,
                        path_cond,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    Ok((
                        SymTerm::Ite(
                            Box::new(f),
                            Box::new(SymTerm::ConstBool(true)),
                            Box::new(SymTerm::ConstBool(false)),
                        ),
                        env1,
                        mem1,
                    ))
                }
                other => Err(VcError::UnsupportedExpr {
                    expr_kind: format!("binary '{other}'"),
                    reason: "unknown arithmetic/bitwise operator".into(),
                }),
            },
            WireExpr::Unary(op, inner) => match op.as_str() {
                "-" => {
                    let (t, env1, mem1) = self.eval_sym_expr_stateful(
                        inner,
                        sym_env,
                        mem_curr,
                        path_cond,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    Ok((SymTerm::Neg(Box::new(t)), env1, mem1))
                }
                "~" => {
                    let (t, env1, mem1) = self.eval_sym_expr_stateful(
                        inner,
                        sym_env,
                        mem_curr,
                        path_cond,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    Ok((SymTerm::BitNot(Box::new(t)), env1, mem1))
                }
                "!" | "not" => {
                    let mut probe_vcs = Vec::new();
                    let (inner_term, _, _) = self.eval_sym_expr_stateful(
                        inner,
                        sym_env,
                        mem_curr,
                        path_cond,
                        ret_sort,
                        false,
                        &mut probe_vcs,
                        depth + 1,
                    )?;
                    let is_bool = matches!(infer_term_sort(&inner_term), Some(SmtSort::Bool))
                        || matches!(inner_term, SymTerm::ConstBool(_) | SymTerm::Ite(_, _, _));
                    if is_bool || op == "not" {
                        let (f, env1, mem1) = self.eval_sym_formula_stateful(
                            inner,
                            sym_env,
                            mem_curr,
                            path_cond,
                            ret_sort,
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        Ok((
                            SymTerm::Ite(
                                Box::new(SymFormula::Not(Box::new(f))),
                                Box::new(SymTerm::ConstBool(true)),
                                Box::new(SymTerm::ConstBool(false)),
                            ),
                            env1,
                            mem1,
                        ))
                    } else {
                        let (t, env1, mem1) = self.eval_sym_expr_stateful(
                            inner,
                            sym_env,
                            mem_curr,
                            path_cond,
                            ret_sort,
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        Ok((SymTerm::BitNot(Box::new(t)), env1, mem1))
                    }
                }
                other => Err(VcError::UnsupportedExpr {
                    expr_kind: format!("unary '{other}'"),
                    reason: "unknown unary operator".into(),
                }),
            },
            WireExpr::Gamma(cond, then_b, else_b) => {
                let (f_cond, env_c, mem_c) = self.eval_sym_formula_stateful(
                    cond,
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let then_path = path_cond.clone().and(f_cond.clone());
                let else_path = path_cond
                    .clone()
                    .and(SymFormula::Not(Box::new(f_cond.clone())));
                let (t_then, env_t, mem_t) = self.eval_sym_expr_stateful(
                    then_b,
                    &env_c,
                    &mem_c,
                    &then_path,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (t_else, env_e, mem_e) = self.eval_sym_expr_stateful(
                    else_b,
                    &env_c,
                    &mem_c,
                    &else_path,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let merged_env = env_t
                    .iter()
                    .zip(env_e.iter())
                    .map(|(a, b)| Self::merge_ite_term(&f_cond, a, b))
                    .collect();
                let merged_mem = Self::merge_ite_term(&f_cond, &mem_t, &mem_e);
                Ok((
                    Self::merge_ite_term(&f_cond, &t_then, &t_else),
                    merged_env,
                    merged_mem,
                ))
            }
            WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
                let (vt, mut env1, mem1) = self.eval_sym_expr_stateful(
                    val,
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let base_len = env1.len();
                env1.push(vt);
                let (bt, mut env2, mem2) = self.eval_sym_expr_stateful(
                    body,
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                env2.truncate(base_len);
                Ok((bt, env2, mem2))
            }
            WireExpr::AssignMut(target, val, body) => {
                let (vt, mut env1, mem1) = self.eval_sym_expr_stateful(
                    val,
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let t_idx = *target as usize;
                if t_idx >= env1.len() {
                    return Err(VcError::UnboundVariable {
                        name: format!("AssignMut({target})"),
                    });
                }
                let pos = env1.len() - 1 - t_idx;
                env1[pos] = vt;
                self.eval_sym_expr_stateful(
                    body,
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )
            }
            WireExpr::Block(stmts) => {
                let mut cur_env = sym_env.to_vec();
                let mut cur_mem = mem_curr.clone();
                let mut last_val = self.unit_term();
                for s in stmts {
                    let (v, next_e, next_m) = self.eval_sym_expr_stateful(
                        s,
                        &cur_env,
                        &cur_mem,
                        path_cond,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    last_val = v;
                    cur_env = next_e;
                    cur_mem = next_m;
                }
                Ok((last_val, cur_env, cur_mem))
            }
            WireExpr::FieldAccess(target, field) => {
                let (t, env1, mem1) = self.eval_sym_expr_stateful(
                    target,
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                Ok((self.project_sym_field(&t, field)?, env1, mem1))
            }
            WireExpr::Reuse(_, ctor, args) | WireExpr::RegionAlloc(_, ctor, args) => {
                let base_ctor = strip_axiom_type_suffix(ctor);
                let mut cur_env = sym_env.to_vec();
                let mut cur_mem = mem_curr.clone();
                if let Some(td_fields) = self.type_defs.get(base_ctor) {
                    if td_fields.len() == args.len() {
                        let mut fterms = Vec::with_capacity(args.len());
                        for (a, (_, fty)) in args.iter().zip(td_fields.iter()) {
                            let (fsort, _) = parse_axiom_type_sort(fty, self.prefer_bitvectors);
                            let (raw, next_e, next_m) = self.eval_sym_expr_stateful(
                                a,
                                &cur_env,
                                &cur_mem,
                                path_cond,
                                Some(fsort),
                                collect_bounds,
                                aux_vcs,
                                depth + 1,
                            )?;
                            cur_env = next_e;
                            cur_mem = next_m;
                            fterms.push(coerce_term_to_sort(&raw, fsort));
                        }
                        return Ok((
                            SymTerm::FuncApp(
                                format!("{STRUCT_TAG_PREFIX}{base_ctor}"),
                                fterms,
                                self.default_scalar_sort(),
                            ),
                            cur_env,
                            cur_mem,
                        ));
                    }
                }
                let mut fterms = Vec::with_capacity(args.len());
                for a in args {
                    let (t, next_e, next_m) = self.eval_sym_expr_stateful(
                        a,
                        &cur_env,
                        &cur_mem,
                        path_cond,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    cur_env = next_e;
                    cur_mem = next_m;
                    fterms.push(t);
                }
                Ok((
                    SymTerm::FuncApp(
                        format!("{STRUCT_TAG_PREFIX}{base_ctor}"),
                        fterms,
                        self.default_scalar_sort(),
                    ),
                    cur_env,
                    cur_mem,
                ))
            }
            WireExpr::DialectOp {
                dialect,
                op,
                args,
                attrs,
            } => {
                let mut cur_env = sym_env.to_vec();
                let mut cur_mem = mem_curr.clone();
                if dialect == "core" {
                    if op == "tuple" {
                        let mut items = Vec::with_capacity(args.len());
                        for a in args {
                            let (t, next_e, next_m) = self.eval_sym_expr_stateful(
                                a,
                                &cur_env,
                                &cur_mem,
                                path_cond,
                                ret_sort,
                                collect_bounds,
                                aux_vcs,
                                depth + 1,
                            )?;
                            cur_env = next_e;
                            cur_mem = next_m;
                            items.push(t);
                        }
                        return Ok((
                            SymTerm::FuncApp(
                                "__axiom_tuple__".into(),
                                items,
                                self.default_scalar_sort(),
                            ),
                            cur_env,
                            cur_mem,
                        ));
                    }
                    if let Some(ctor) = op.strip_prefix("ctor_") {
                        let base_ctor = strip_axiom_type_suffix(ctor);
                        if let Some(td_fields) = self.type_defs.get(base_ctor) {
                            if td_fields.len() == args.len() && attrs.is_empty() {
                                let mut fterms = Vec::with_capacity(args.len());
                                for (a, (_, fty)) in args.iter().zip(td_fields.iter()) {
                                    let base_fty = strip_axiom_type_suffix(fty);
                                    if self.type_defs.contains_key(base_fty)
                                        || parse_slice_param_type(base_fty).is_some()
                                        || parse_vec_param_type(fty).is_some()
                                        || is_str_param_type(fty)
                                    {
                                        let (t, next_e, next_m) = self.eval_sym_expr_stateful(
                                            a,
                                            &cur_env,
                                            &cur_mem,
                                            path_cond,
                                            ret_sort,
                                            collect_bounds,
                                            aux_vcs,
                                            depth + 1,
                                        )?;
                                        cur_env = next_e;
                                        cur_mem = next_m;
                                        let needs_default_composite = (is_str_param_type(fty)
                                            && Self::extract_str_descriptor(&t).is_err())
                                            || (parse_vec_param_type(fty).is_some()
                                                && Self::extract_vec_descriptor(&t).is_err())
                                            || (self.type_defs.contains_key(base_fty)
                                                && !Self::is_composite_term(&t));
                                        let normalized = if needs_default_composite {
                                            self.default_zero_term_for_type(fty)
                                        } else {
                                            t
                                        };
                                        fterms.push(normalized);
                                    } else {
                                        let (fsort, _) =
                                            parse_axiom_type_sort(base_fty, self.prefer_bitvectors);
                                        let (raw, next_e, next_m) = self.eval_sym_expr_stateful(
                                            a,
                                            &cur_env,
                                            &cur_mem,
                                            path_cond,
                                            Some(fsort),
                                            collect_bounds,
                                            aux_vcs,
                                            depth + 1,
                                        )?;
                                        cur_env = next_e;
                                        cur_mem = next_m;
                                        fterms.push(coerce_term_to_sort(&raw, fsort));
                                    }
                                }
                                return Ok((
                                    SymTerm::FuncApp(
                                        format!("{STRUCT_TAG_PREFIX}{base_ctor}"),
                                        fterms,
                                        self.default_scalar_sort(),
                                    ),
                                    cur_env,
                                    cur_mem,
                                ));
                            }
                        }
                        let mut fterms = Vec::with_capacity(args.len());
                        for a in args {
                            let (t, next_e, next_m) = self.eval_sym_expr_stateful(
                                a,
                                &cur_env,
                                &cur_mem,
                                path_cond,
                                ret_sort,
                                collect_bounds,
                                aux_vcs,
                                depth + 1,
                            )?;
                            cur_env = next_e;
                            cur_mem = next_m;
                            fterms.push(t);
                        }
                        let csv = if attrs.len() == args.len()
                            && attrs.iter().all(|(k, _)| k == "field")
                        {
                            attrs
                                .iter()
                                .map(|(_, v)| v.as_str())
                                .collect::<Vec<_>>()
                                .join(",")
                        } else {
                            String::new()
                        };
                        return Ok((
                            SymTerm::FuncApp(
                                format!("{RECORD_TAG_PREFIX}{base_ctor}:{csv}"),
                                fterms,
                                self.default_scalar_sort(),
                            ),
                            cur_env,
                            cur_mem,
                        ));
                    }
                }
                Err(VcError::UnsupportedExpr {
                    expr_kind: format!("DialectOp({dialect}.{op})"),
                    reason: "cannot lower dialect operation directly to value term".into(),
                })
            }
            WireExpr::RegionScope(_, inner) | WireExpr::Ret(inner) => self.eval_sym_expr_stateful(
                inner,
                sym_env,
                mem_curr,
                path_cond,
                ret_sort,
                collect_bounds,
                aux_vcs,
                depth + 1,
            ),
            WireExpr::Call(callee, args) => {
                if self.is_builtin_v70_op(callee) {
                    return self.eval_builtin_v70_call(
                        callee,
                        args,
                        sym_env,
                        mem_curr,
                        path_cond,
                        ret_sort,
                        collect_bounds,
                        aux_vcs,
                        depth,
                    );
                }
                if self.is_builtin_v50_slice_op(callee) {
                    if callee == "slice_len" {
                        if args.len() != 1 {
                            return Err(VcError::InvalidContract {
                                clause: callee.clone(),
                                reason: format!(
                                    "slice_len expects 1 argument (s: &[T]), found {}",
                                    args.len()
                                ),
                            });
                        }
                        let (s_term, env1, mem1) = self.eval_sym_expr_stateful(
                            &args[0],
                            sym_env,
                            mem_curr,
                            path_cond,
                            ret_sort,
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let (_elem_ty, _arr_term, len_term) =
                            Self::extract_slice_descriptor(&s_term)?;
                        return Ok((len_term, env1, mem1));
                    }
                    if matches!(
                        callee.as_str(),
                        "slice_get_u64"
                            | "slice_get_i64"
                            | "slice_get_f64"
                            | "slice_get_f32"
                            | "slice_get_u8"
                    ) {
                        if args.len() != 2 {
                            return Err(VcError::InvalidContract {
                                clause: callee.clone(),
                                reason: format!(
                                    "{callee} expects 2 arguments (s, idx: u64), found {}",
                                    args.len()
                                ),
                            });
                        }
                        let (s_term, env1, mem1) = self.eval_sym_expr_stateful(
                            &args[0],
                            sym_env,
                            mem_curr,
                            path_cond,
                            ret_sort,
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let (raw_idx, env2, mem2) = self.eval_sym_expr_stateful(
                            &args[1],
                            &env1,
                            &mem1,
                            path_cond,
                            ret_sort,
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let expected_elem_ty = match callee.as_str() {
                            "slice_get_i64" => "i64",
                            "slice_get_f64" => "f64",
                            "slice_get_f32" => "f32",
                            "slice_get_u8" => "u8",
                            _ => "u64",
                        };
                        let mut leaves = Vec::new();
                        Self::extract_slice_leaves(&s_term, &SymFormula::True, &mut leaves)?;
                        for (_pk, _g, leaf_elem_ty, _a, _l) in &leaves {
                            if leaf_elem_ty != expected_elem_ty {
                                return Err(VcError::SortMismatch {
                                    expected: format!("slice of {expected_elem_ty}"),
                                    found: format!("slice of {leaf_elem_ty}"),
                                });
                            }
                        }
                        let (_elem_ty, arr_term, len_term) =
                            Self::extract_slice_descriptor(&s_term)?;
                        let idx_bv = coerce_term_to_sort(&raw_idx, SmtSort::BitVec(64));
                        if collect_bounds {
                            let bound_ok = SymFormula::Lt(
                                SymTerm::FuncApp(
                                    "__bv64_unsigned".into(),
                                    vec![idx_bv.clone()],
                                    SmtSort::BitVec(64),
                                ),
                                len_term,
                            );
                            aux_vcs.push((
                                format!(
                                    "{}: {callee} index < slice_len",
                                    crate::error::ERR_BUFFER_OUT_OF_BOUNDS
                                ),
                                path_cond.clone().implies(bound_ok),
                            ));
                        }
                        let expected_elem_sort = match callee.as_str() {
                            "slice_get_i64" => SmtSort::SignedBitVec(64),
                            "slice_get_f64" => SmtSort::Float64,
                            "slice_get_f32" => SmtSort::Float32,
                            "slice_get_u8" => SmtSort::BitVec(8),
                            _ => SmtSort::BitVec(64),
                        };
                        let arr_sort = infer_term_sort(&arr_term).unwrap_or(match expected_elem_sort {
                            SmtSort::SignedBitVec(64) => SmtSort::ArraySignedBv(64),
                            SmtSort::Float64 => SmtSort::ArrayFloat64,
                            SmtSort::Float32 => SmtSort::ArrayFloat32,
                            SmtSort::BitVec(8) => SmtSort::ArrayBv(8),
                            _ => SmtSort::ArrayBv64,
                        });
                        let elem_sort = arr_sort.array_elem_sort().unwrap_or(expected_elem_sort);
                        let raw_sel = SymTerm::FuncApp(
                            "__smt_select".into(),
                            vec![arr_term, idx_bv],
                            elem_sort,
                        );
                        let res = if callee == "slice_get_u8" {
                            if elem_sort == SmtSort::BitVec(8) {
                                SymTerm::FuncApp(
                                    BV_ZEXT_8_TO_64_FN.into(),
                                    vec![raw_sel],
                                    SmtSort::BitVec(64),
                                )
                            } else {
                                SymTerm::BitAnd(
                                    Box::new(raw_sel),
                                    Box::new(SymTerm::ConstBv(0xFF, 64)),
                                )
                            }
                        } else if callee == "slice_get_i64" && elem_sort == SmtSort::BitVec(64) {
                            SymTerm::FuncApp(
                                BV_REINTERP_64_FN.into(),
                                vec![raw_sel],
                                SmtSort::SignedBitVec(64),
                            )
                        } else {
                            raw_sel
                        };
                        return Ok((res, env2, mem2));
                    }
                    if matches!(
                        callee.as_str(),
                        "slice_set_u64"
                            | "slice_set_i64"
                            | "slice_set_f64"
                            | "slice_set_f32"
                            | "slice_set_u8"
                    ) {
                        if args.len() != 3 {
                            return Err(VcError::InvalidContract {
                                clause: callee.clone(),
                                reason: format!(
                                    "{callee} expects 3 arguments (s: &mut [T], idx: u64, val), found {}",
                                    args.len()
                                ),
                            });
                        }
                        let (expected_elem_ty, val_sort) = match callee.as_str() {
                            "slice_set_i64" => ("i64", SmtSort::SignedBitVec(64)),
                            "slice_set_f64" => ("f64", SmtSort::Float64),
                            "slice_set_f32" => ("f32", SmtSort::Float32),
                            "slice_set_u8" => ("u8", SmtSort::BitVec(64)),
                            _ => ("u64", SmtSort::BitVec(64)),
                        };
                        let (s_term, env1, mem1) = self.eval_sym_expr_stateful(
                            &args[0],
                            sym_env,
                            mem_curr,
                            path_cond,
                            None,
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let (raw_idx, env2, mem2) = self.eval_sym_expr_stateful(
                            &args[1],
                            &env1,
                            &mem1,
                            path_cond,
                            Some(SmtSort::BitVec(64)),
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let (raw_val, mut env3, mem3) = self.eval_sym_expr_stateful(
                            &args[2],
                            &env2,
                            &mem2,
                            path_cond,
                            Some(val_sort),
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let mut leaves = Vec::new();
                        Self::extract_slice_leaves(&s_term, &SymFormula::True, &mut leaves)?;
                        for (_pk, _g, leaf_elem_ty, _a, _l) in &leaves {
                            if leaf_elem_ty != expected_elem_ty {
                                return Err(VcError::SortMismatch {
                                    expected: format!("slice of {expected_elem_ty}"),
                                    found: format!("slice of {leaf_elem_ty}"),
                                });
                            }
                        }
                        let (elem_ty, arr_term, len_term) =
                            Self::extract_slice_descriptor(&s_term)?;
                        let idx_bv = coerce_term_to_sort(&raw_idx, SmtSort::BitVec(64));
                        let coerced_val = coerce_term_to_sort(&raw_val, val_sort);
                        if collect_bounds {
                            let bound_ok = SymFormula::Lt(
                                SymTerm::FuncApp(
                                    "__bv64_unsigned".into(),
                                    vec![idx_bv.clone()],
                                    SmtSort::BitVec(64),
                                ),
                                len_term.clone(),
                            );
                            aux_vcs.push((
                                format!(
                                    "{}: {callee} index < slice_len",
                                    crate::error::ERR_BUFFER_OUT_OF_BOUNDS
                                ),
                                path_cond.clone().implies(bound_ok),
                            ));
                            if val_sort.is_float() {
                                aux_vcs.push((
                                    format!(
                                        "{}: {callee} stored value must be finite (not NaN or Infinite)",
                                        crate::error::ERR_FLOAT_NAN_OR_INF
                                    ),
                                    path_cond
                                        .clone()
                                        .implies(fp_is_finite_formula(coerced_val.clone())),
                                ));
                            }
                        }
                        let arr_sort = infer_term_sort(&arr_term).unwrap_or(match callee.as_str() {
                            "slice_set_i64" => SmtSort::ArraySignedBv(64),
                            "slice_set_f64" => SmtSort::ArrayFloat64,
                            "slice_set_f32" => SmtSort::ArrayFloat32,
                            "slice_set_u8" => SmtSort::ArrayBv(8),
                            _ => SmtSort::ArrayBv64,
                        });
                        let (stored_elem, ret_val) = if callee == "slice_set_u8" {
                            let masked = SymTerm::BitAnd(
                                Box::new(coerced_val.clone()),
                                Box::new(SymTerm::ConstBv(0xFF, 64)),
                            );
                            let st = if arr_sort == SmtSort::ArrayBv(8) {
                                SymTerm::FuncApp(
                                    BV_TRUNC_64_TO_8_FN.into(),
                                    vec![coerced_val],
                                    SmtSort::BitVec(8),
                                )
                            } else {
                                masked.clone()
                            };
                            (st, masked)
                        } else {
                            let elem_sort = arr_sort.array_elem_sort().unwrap_or(val_sort);
                            (coerce_term_to_sort(&coerced_val, elem_sort), coerced_val)
                        };
                        let mut any_root_updated = false;
                        for (pk_opt, leaf_guard, _leaf_elem, _leaf_arr, _leaf_len) in &leaves {
                            if let Some(pk) = pk_opt {
                                any_root_updated = true;
                                let idx_clone = idx_bv.clone();
                                let elem_clone = stored_elem.clone();
                                let guard_clone = leaf_guard.clone();
                                Self::update_env_slice_root(&mut env3, *pk, &|old_arr| {
                                    let st_arr = SymTerm::FuncApp(
                                        "__smt_store".into(),
                                        vec![
                                            old_arr.clone(),
                                            idx_clone.clone(),
                                            elem_clone.clone(),
                                        ],
                                        arr_sort,
                                    );
                                    if matches!(guard_clone, SymFormula::True) {
                                        st_arr
                                    } else {
                                        Self::merge_ite_term(&guard_clone, &st_arr, old_arr)
                                    }
                                });
                            }
                        }
                        if !any_root_updated {
                            let new_arr = SymTerm::FuncApp(
                                "__smt_store".into(),
                                vec![arr_term, idx_bv, stored_elem],
                                arr_sort,
                            );
                            let target_var = match &args[0] {
                                WireExpr::Var(v) => Some(*v as usize),
                                WireExpr::Block(stmts) => match stmts.last() {
                                    Some(WireExpr::Var(v)) => Some(*v as usize),
                                    _ => None,
                                },
                                _ => None,
                            };
                            if let Some(v_idx) = target_var {
                                if v_idx < env3.len() {
                                    let slot_pos = env3.len() - 1 - v_idx;
                                    env3[slot_pos] = SymTerm::FuncApp(
                                        format!("{SLICE_TAG_PREFIX}{elem_ty}"),
                                        vec![new_arr, len_term],
                                        SmtSort::BitVec(64),
                                    );
                                }
                            }
                        }
                        return Ok((ret_val, env3, mem3));
                    }
                }
                if self.is_builtin_mem_op(callee) {
                    if callee == "mem_load_u64" {
                        if args.len() != 1 {
                            return Err(VcError::InvalidContract {
                                clause: callee.clone(),
                                reason: format!(
                                    "mem_load_u64 expects 1 argument (idx: u64), found {}",
                                    args.len()
                                ),
                            });
                        }
                        let (raw_idx, env1, mem1) = self.eval_sym_expr_stateful(
                            &args[0],
                            sym_env,
                            mem_curr,
                            path_cond,
                            Some(SmtSort::BitVec(64)),
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let idx_bv = coerce_term_to_sort(&raw_idx, SmtSort::BitVec(64));
                        if collect_bounds {
                            let bound_ok = SymFormula::Lt(
                                SymTerm::FuncApp(
                                    "__bv64_unsigned".into(),
                                    vec![idx_bv.clone()],
                                    SmtSort::BitVec(64),
                                ),
                                SymTerm::FuncApp(
                                    "#x0000000000010000".into(),
                                    Vec::new(),
                                    SmtSort::BitVec(64),
                                ),
                            );
                            aux_vcs.push((
                                format!(
                                    "{}: mem_load_u64 index < {}",
                                    crate::error::ERR_BUFFER_OUT_OF_BOUNDS,
                                    LINEAR_MEM_MAX_WORDS
                                ),
                                path_cond.clone().implies(bound_ok),
                            ));
                        }
                        let sel = SymTerm::FuncApp(
                            "__smt_select".into(),
                            vec![mem1.clone(), idx_bv],
                            SmtSort::BitVec(64),
                        );
                        return Ok((sel, env1, mem1));
                    }
                    if callee == "mem_store_u64" {
                        if args.len() != 2 {
                            return Err(VcError::InvalidContract {
                                clause: callee.clone(),
                                reason: format!(
                                    "mem_store_u64 expects 2 arguments (idx: u64, val: u64), found {}",
                                    args.len()
                                ),
                            });
                        }
                        let (raw_idx, env1, mem1) = self.eval_sym_expr_stateful(
                            &args[0],
                            sym_env,
                            mem_curr,
                            path_cond,
                            Some(SmtSort::BitVec(64)),
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let (raw_val, env2, mem2) = self.eval_sym_expr_stateful(
                            &args[1],
                            &env1,
                            &mem1,
                            path_cond,
                            Some(SmtSort::BitVec(64)),
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let idx_bv = coerce_term_to_sort(&raw_idx, SmtSort::BitVec(64));
                        let val_bv = coerce_term_to_sort(&raw_val, SmtSort::BitVec(64));
                        if collect_bounds {
                            let bound_ok = SymFormula::Lt(
                                SymTerm::FuncApp(
                                    "__bv64_unsigned".into(),
                                    vec![idx_bv.clone()],
                                    SmtSort::BitVec(64),
                                ),
                                SymTerm::FuncApp(
                                    "#x0000000000010000".into(),
                                    Vec::new(),
                                    SmtSort::BitVec(64),
                                ),
                            );
                            aux_vcs.push((
                                format!(
                                    "{}: mem_store_u64 index < {}",
                                    crate::error::ERR_BUFFER_OUT_OF_BOUNDS,
                                    LINEAR_MEM_MAX_WORDS
                                ),
                                path_cond.clone().implies(bound_ok),
                            ));
                        }
                        let next_mem = SymTerm::FuncApp(
                            "__smt_store".into(),
                            vec![mem2, idx_bv, val_bv.clone()],
                            SmtSort::ArrayBv64,
                        );
                        return Ok((val_bv, env2, next_mem));
                    }
                    if callee == "mem_load_u8" {
                        if args.len() != 1 {
                            return Err(VcError::InvalidContract {
                                clause: callee.clone(),
                                reason: format!(
                                    "mem_load_u8 expects 1 argument (addr: u64), found {}",
                                    args.len()
                                ),
                            });
                        }
                        let (raw_addr, env1, mem1) = self.eval_sym_expr_stateful(
                            &args[0],
                            sym_env,
                            mem_curr,
                            path_cond,
                            Some(SmtSort::BitVec(64)),
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let addr_bv = coerce_term_to_sort(&raw_addr, SmtSort::BitVec(64));
                        if collect_bounds {
                            let bound_ok = SymFormula::Lt(
                                SymTerm::FuncApp(
                                    "__bv64_unsigned".into(),
                                    vec![addr_bv.clone()],
                                    SmtSort::BitVec(64),
                                ),
                                SymTerm::ConstBv(LINEAR_MEM_MAX_WORDS * 8, 64),
                            );
                            aux_vcs.push((
                                format!(
                                    "{}: mem_load_u8 addr < {}",
                                    crate::error::ERR_BUFFER_OUT_OF_BOUNDS,
                                    LINEAR_MEM_MAX_WORDS * 8
                                ),
                                path_cond.clone().implies(bound_ok),
                            ));
                        }
                        let word_idx = SymTerm::Shr(
                            Box::new(addr_bv.clone()),
                            Box::new(SymTerm::ConstBv(3, 64)),
                        );
                        let word = SymTerm::FuncApp(
                            "__smt_select".into(),
                            vec![mem1.clone(), word_idx],
                            SmtSort::BitVec(64),
                        );
                        let shift = SymTerm::Shl(
                            Box::new(SymTerm::BitAnd(
                                Box::new(addr_bv),
                                Box::new(SymTerm::ConstBv(7, 64)),
                            )),
                            Box::new(SymTerm::ConstBv(3, 64)),
                        );
                        let byte_val = SymTerm::BitAnd(
                            Box::new(SymTerm::Shr(Box::new(word), Box::new(shift))),
                            Box::new(SymTerm::ConstBv(0xFF, 64)),
                        );
                        return Ok((byte_val, env1, mem1));
                    }
                    if callee == "mem_store_u8" {
                        if args.len() != 2 {
                            return Err(VcError::InvalidContract {
                                clause: callee.clone(),
                                reason: format!(
                                    "mem_store_u8 expects 2 arguments (addr: u64, val: u64), found {}",
                                    args.len()
                                ),
                            });
                        }
                        let (raw_addr, env1, mem1) = self.eval_sym_expr_stateful(
                            &args[0],
                            sym_env,
                            mem_curr,
                            path_cond,
                            Some(SmtSort::BitVec(64)),
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let (raw_val, env2, mem2) = self.eval_sym_expr_stateful(
                            &args[1],
                            &env1,
                            &mem1,
                            path_cond,
                            Some(SmtSort::BitVec(64)),
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let addr_bv = coerce_term_to_sort(&raw_addr, SmtSort::BitVec(64));
                        let val_bv = coerce_term_to_sort(&raw_val, SmtSort::BitVec(64));
                        if collect_bounds {
                            let bound_ok = SymFormula::Lt(
                                SymTerm::FuncApp(
                                    "__bv64_unsigned".into(),
                                    vec![addr_bv.clone()],
                                    SmtSort::BitVec(64),
                                ),
                                SymTerm::ConstBv(LINEAR_MEM_MAX_WORDS * 8, 64),
                            );
                            aux_vcs.push((
                                format!(
                                    "{}: mem_store_u8 addr < {}",
                                    crate::error::ERR_BUFFER_OUT_OF_BOUNDS,
                                    LINEAR_MEM_MAX_WORDS * 8
                                ),
                                path_cond.clone().implies(bound_ok),
                            ));
                        }
                        let b_val = SymTerm::BitAnd(
                            Box::new(val_bv),
                            Box::new(SymTerm::ConstBv(0xFF, 64)),
                        );
                        let word_idx = SymTerm::Shr(
                            Box::new(addr_bv.clone()),
                            Box::new(SymTerm::ConstBv(3, 64)),
                        );
                        let shift = SymTerm::Shl(
                            Box::new(SymTerm::BitAnd(
                                Box::new(addr_bv),
                                Box::new(SymTerm::ConstBv(7, 64)),
                            )),
                            Box::new(SymTerm::ConstBv(3, 64)),
                        );
                        let old_word = SymTerm::FuncApp(
                            "__smt_select".into(),
                            vec![mem2.clone(), word_idx.clone()],
                            SmtSort::BitVec(64),
                        );
                        let mask = SymTerm::BitNot(Box::new(SymTerm::Shl(
                            Box::new(SymTerm::ConstBv(0xFF, 64)),
                            Box::new(shift.clone()),
                        )));
                        let new_word = SymTerm::BitOr(
                            Box::new(SymTerm::BitAnd(Box::new(old_word), Box::new(mask))),
                            Box::new(SymTerm::Shl(Box::new(b_val.clone()), Box::new(shift))),
                        );
                        let next_mem = SymTerm::FuncApp(
                            "__smt_store".into(),
                            vec![mem2, word_idx, new_word],
                            SmtSort::ArrayBv64,
                        );
                        return Ok((b_val, env2, next_mem));
                    }
                    if callee == "mem_load_f64" || callee == "mem_load_f32" {
                        let fp_sort = if callee == "mem_load_f64" {
                            SmtSort::Float64
                        } else {
                            SmtSort::Float32
                        };
                        let bits_to_fp_fn = if callee == "mem_load_f64" {
                            "__axiom_bits_to_f64"
                        } else {
                            "__axiom_bits_to_f32"
                        };
                        if args.len() != 1 {
                            return Err(VcError::InvalidContract {
                                clause: callee.clone(),
                                reason: format!(
                                    "{callee} expects 1 argument (idx: u64), found {}",
                                    args.len()
                                ),
                            });
                        }
                        let (raw_idx, env1, mem1) = self.eval_sym_expr_stateful(
                            &args[0],
                            sym_env,
                            mem_curr,
                            path_cond,
                            Some(SmtSort::BitVec(64)),
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let idx_bv = coerce_term_to_sort(&raw_idx, SmtSort::BitVec(64));
                        if collect_bounds {
                            let bound_ok = SymFormula::Lt(
                                SymTerm::FuncApp(
                                    "__bv64_unsigned".into(),
                                    vec![idx_bv.clone()],
                                    SmtSort::BitVec(64),
                                ),
                                SymTerm::FuncApp(
                                    "#x0000000000010000".into(),
                                    Vec::new(),
                                    SmtSort::BitVec(64),
                                ),
                            );
                            aux_vcs.push((
                                format!(
                                    "{}: {callee} index < {}",
                                    crate::error::ERR_BUFFER_OUT_OF_BOUNDS,
                                    LINEAR_MEM_MAX_WORDS
                                ),
                                path_cond.clone().implies(bound_ok),
                            ));
                        }
                        let sel_word = SymTerm::FuncApp(
                            "__smt_select".into(),
                            vec![mem1.clone(), idx_bv],
                            SmtSort::BitVec(64),
                        );
                        let loaded_fp =
                            SymTerm::FuncApp(bits_to_fp_fn.into(), vec![sel_word], fp_sort);
                        return Ok((loaded_fp, env1, mem1));
                    }
                    if callee == "mem_store_f64" || callee == "mem_store_f32" {
                        let fp_sort = if callee == "mem_store_f64" {
                            SmtSort::Float64
                        } else {
                            SmtSort::Float32
                        };
                        let fp_to_bits_fn = if callee == "mem_store_f64" {
                            "__axiom_f64_to_bits"
                        } else {
                            "__axiom_f32_to_bits"
                        };
                        if args.len() != 2 {
                            return Err(VcError::InvalidContract {
                                clause: callee.clone(),
                                reason: format!(
                                    "{callee} expects 2 arguments (idx: u64, val: float), found {}",
                                    args.len()
                                ),
                            });
                        }
                        let (raw_idx, env1, mem1) = self.eval_sym_expr_stateful(
                            &args[0],
                            sym_env,
                            mem_curr,
                            path_cond,
                            Some(SmtSort::BitVec(64)),
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let (raw_val, env2, mem2) = self.eval_sym_expr_stateful(
                            &args[1],
                            &env1,
                            &mem1,
                            path_cond,
                            Some(fp_sort),
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let idx_bv = coerce_term_to_sort(&raw_idx, SmtSort::BitVec(64));
                        let val_fp = coerce_term_to_sort(&raw_val, fp_sort);
                        if collect_bounds {
                            let bound_ok = SymFormula::Lt(
                                SymTerm::FuncApp(
                                    "__bv64_unsigned".into(),
                                    vec![idx_bv.clone()],
                                    SmtSort::BitVec(64),
                                ),
                                SymTerm::FuncApp(
                                    "#x0000000000010000".into(),
                                    Vec::new(),
                                    SmtSort::BitVec(64),
                                ),
                            );
                            aux_vcs.push((
                                format!(
                                    "{}: {callee} index < {}",
                                    crate::error::ERR_BUFFER_OUT_OF_BOUNDS,
                                    LINEAR_MEM_MAX_WORDS
                                ),
                                path_cond.clone().implies(bound_ok),
                            ));
                            aux_vcs.push((
                                format!(
                                    "{}: {callee} stored float value must be finite",
                                    crate::error::ERR_FLOAT_NAN_OR_INF
                                ),
                                path_cond
                                    .clone()
                                    .implies(fp_is_finite_formula(val_fp.clone())),
                            ));
                        }
                        let encoded_bits = SymTerm::FuncApp(
                            fp_to_bits_fn.into(),
                            vec![val_fp.clone()],
                            SmtSort::BitVec(64),
                        );
                        let next_mem = SymTerm::FuncApp(
                            "__smt_store".into(),
                            vec![mem2, idx_bv, encoded_bits],
                            SmtSort::ArrayBv64,
                        );
                        return Ok((val_fp, env2, next_mem));
                    }
                }

                if self.is_builtin_v40_pure_op(callee) {
                    return self.eval_builtin_v40_pure_call(
                        callee,
                        args,
                        sym_env,
                        mem_curr,
                        path_cond,
                        collect_bounds,
                        aux_vcs,
                        depth,
                    );
                }

                let mut cur_env = sym_env.to_vec();
                let mut cur_mem = mem_curr.clone();
                if let Some(sig_fn) = self.callee_sigs.get(callee) {
                    if args.len() != sig_fn.params.len() {
                        return Err(VcError::InvalidContract {
                            clause: callee.clone(),
                            reason: format!(
                                "call to '{}' passed {} argument(s), expected {}",
                                callee,
                                args.len(),
                                sig_fn.params.len()
                            ),
                        });
                    }
                    let mut raw_arg_terms = Vec::with_capacity(args.len());
                    let mut flat_arg_terms = Vec::with_capacity(args.len());
                    for (a, p_ty) in args.iter().zip(sig_fn.params.iter()) {
                        let base_pty = strip_axiom_type_suffix(p_ty);
                        if self.type_defs.contains_key(base_pty)
                            || parse_slice_param_type(base_pty).is_some()
                            || parse_vec_param_type(p_ty).is_some()
                            || is_str_param_type(p_ty)
                        {
                            let (raw_arg, next_e, next_m) = self.eval_sym_expr_stateful(
                                a,
                                &cur_env,
                                &cur_mem,
                                path_cond,
                                None,
                                collect_bounds,
                                aux_vcs,
                                depth + 1,
                            )?;
                            cur_env = next_e;
                            cur_mem = next_m;
                            Self::flatten_state_leaves(&raw_arg, &mut flat_arg_terms);
                            raw_arg_terms.push(raw_arg);
                        } else {
                            let (expected_sort, _) =
                                parse_axiom_type_sort(base_pty, self.prefer_bitvectors);
                            let (raw_arg, next_e, next_m) = self.eval_sym_expr_stateful(
                                a,
                                &cur_env,
                                &cur_mem,
                                path_cond,
                                Some(expected_sort),
                                collect_bounds,
                                aux_vcs,
                                depth + 1,
                            )?;
                            cur_env = next_e;
                            cur_mem = next_m;
                            let coerced = coerce_term_to_sort(&raw_arg, expected_sort);
                            flat_arg_terms.push(coerced.clone());
                            raw_arg_terms.push(coerced);
                        }
                    }
                    for (raw_arg, p_ty) in raw_arg_terms.iter().zip(sig_fn.params.iter()) {
                        let base_pty = strip_axiom_type_suffix(p_ty);
                        if !is_pure_wire_func(sig_fn) {
                            if let Some((true, _elem_ty, arr_sort)) = parse_slice_param_type(base_pty)
                            {
                                let mut leaves = Vec::new();
                                if Self::extract_slice_leaves(raw_arg, &SymFormula::True, &mut leaves)
                                    .is_ok()
                                {
                                    for (pk_opt, leaf_guard, _le, leaf_arr, _ll) in &leaves {
                                        if let Some(pk) = pk_opt {
                                            let fresh_arr = Self::make_call_havoc_array_term(
                                                callee,
                                                *pk,
                                                leaf_arr,
                                                arr_sort,
                                                &flat_arg_terms,
                                            );
                                            let g_clone = leaf_guard.clone();
                                            Self::update_env_slice_root(
                                                &mut cur_env,
                                                *pk,
                                                &|old_arr| {
                                                    if matches!(g_clone, SymFormula::True) {
                                                        fresh_arr.clone()
                                                    } else {
                                                        Self::merge_ite_term(
                                                            &g_clone, &fresh_arr, old_arr,
                                                        )
                                                    }
                                                },
                                            );
                                        }
                                    }
                                }
                            }
                        }
                        if let Some((true, _elem_ty, arr_sort)) = parse_vec_param_type(p_ty) {
                            let may_resize = self.callee_may_resize_vec(sig_fn);
                            let mut leaves = Vec::new();
                            if Self::extract_vec_leaves(raw_arg, &SymFormula::True, &mut leaves)
                                .is_ok()
                            {
                                for (
                                    _pk_opt,
                                    leaf_tag,
                                    leaf_guard,
                                    _le,
                                    leaf_arr,
                                    leaf_len,
                                    leaf_cap,
                                ) in &leaves
                                {
                                    let (fresh_arr, fresh_len, fresh_cap) =
                                        Self::make_call_havoc_vec_terms(
                                            callee,
                                            leaf_tag,
                                            leaf_arr,
                                            leaf_len,
                                            leaf_cap,
                                            arr_sort,
                                            may_resize,
                                            &flat_arg_terms,
                                        );
                                    let g_clone = leaf_guard.clone();
                                    Self::update_env_vec_tag(
                                        &mut cur_env,
                                        leaf_tag,
                                        &|oa, ol, oc| {
                                            if matches!(g_clone, SymFormula::True) {
                                                (
                                                    fresh_arr.clone(),
                                                    fresh_len.clone(),
                                                    fresh_cap.clone(),
                                                )
                                            } else {
                                                (
                                                    Self::merge_ite_term(&g_clone, &fresh_arr, oa),
                                                    Self::merge_ite_term(&g_clone, &fresh_len, ol),
                                                    Self::merge_ite_term(&g_clone, &fresh_cap, oc),
                                                )
                                            }
                                        },
                                    );
                                }
                            }
                        }
                    }
                    if !is_pure_wire_func(sig_fn) && self.func_uses_linear_mem_in_ctx(sig_fn) {
                        cur_mem =
                            Self::make_call_havoc_mem_term(callee, &cur_mem, &flat_arg_terms);
                    }
                    let base_ret = strip_axiom_type_suffix(&sig_fn.ret_type);
                    if self.type_defs.contains_key(base_ret)
                        || parse_vec_param_type(&sig_fn.ret_type).is_some()
                        || is_str_param_type(&sig_fn.ret_type)
                    {
                        Ok((
                            self.build_call_struct_return_term(
                                callee,
                                &sig_fn.ret_type,
                                &flat_arg_terms,
                            ),
                            cur_env,
                            cur_mem,
                        ))
                    } else {
                        let (callee_ret_sort, _) =
                            parse_axiom_type_sort(base_ret, self.prefer_bitvectors);
                        Ok((
                            SymTerm::FuncApp(callee.clone(), flat_arg_terms, callee_ret_sort),
                            cur_env,
                            cur_mem,
                        ))
                    }
                } else {
                    let mut raw_arg_terms = Vec::with_capacity(args.len());
                    let mut arg_terms = Vec::with_capacity(args.len());
                    for a in args {
                        let (raw_arg, next_e, next_m) = self.eval_sym_expr_stateful(
                            a,
                            &cur_env,
                            &cur_mem,
                            path_cond,
                            None,
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        cur_env = next_e;
                        cur_mem = next_m;
                        if Self::is_composite_term(&raw_arg) {
                            Self::flatten_state_leaves(&raw_arg, &mut arg_terms);
                        } else {
                            let target_s = infer_term_sort(&raw_arg)
                                .unwrap_or_else(|| self.default_scalar_sort());
                            arg_terms.push(coerce_term_to_sort(&raw_arg, target_s));
                        }
                        raw_arg_terms.push(raw_arg);
                    }
                    // Conservatively havoc any mutable slice `&mut [T]` passed to an unknown/imported callee
                    for raw_arg in &raw_arg_terms {
                        let mut leaves = Vec::new();
                        if Self::extract_slice_leaves(raw_arg, &SymFormula::True, &mut leaves)
                            .is_ok()
                        {
                            for (pk_opt, leaf_guard, _le, leaf_arr, _ll) in &leaves {
                                if let Some(pk) = pk_opt {
                                    if self.mut_slice_param_indices.contains(pk) {
                                        let arr_sort = infer_term_sort(leaf_arr)
                                            .unwrap_or(SmtSort::ArrayBv64);
                                        let fresh_arr = Self::make_call_havoc_array_term(
                                            callee,
                                            *pk,
                                            leaf_arr,
                                            arr_sort,
                                            &arg_terms,
                                        );
                                        let g_clone = leaf_guard.clone();
                                        Self::update_env_slice_root(
                                            &mut cur_env,
                                            *pk,
                                            &|old_arr| {
                                                if matches!(g_clone, SymFormula::True) {
                                                    fresh_arr.clone()
                                                } else {
                                                    Self::merge_ite_term(
                                                        &g_clone, &fresh_arr, old_arr,
                                                    )
                                                }
                                            },
                                        );
                                    }
                                }
                            }
                        }
                    }
                    let non_array_arg_sort = arg_terms
                        .iter()
                        .filter_map(infer_var_sort)
                        .find_map(|s| {
                            if s.is_float_array() {
                                s.array_elem_sort()
                            } else if s.is_array_sort() {
                                None
                            } else {
                                Some(s)
                            }
                        })
                        .or_else(|| {
                            arg_terms
                                .iter()
                                .filter_map(infer_term_sort)
                                .find(|s| !s.is_array_sort())
                        });
                    let clean_ret_sort = ret_sort.filter(|s| !s.is_array_sort());
                    let inferred_ret = if clean_ret_sort
                        .is_some_and(|s| s.is_float() || s == SmtSort::Bool)
                    {
                        clean_ret_sort.unwrap()
                    } else {
                        non_array_arg_sort
                            .or(clean_ret_sort)
                            .unwrap_or_else(|| self.default_scalar_sort())
                    };
                    Ok((
                        SymTerm::FuncApp(callee.clone(), arg_terms, inferred_ret),
                        cur_env,
                        cur_mem,
                    ))
                }
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_builtin_v70_call(
        &self,
        callee: &str,
        args: &[WireExpr],
        sym_env: &[SymTerm],
        mem_curr: &SymTerm,
        path_cond: &SymFormula,
        ret_sort: Option<SmtSort>,
        collect_bounds: bool,
        aux_vcs: &mut Vec<(String, SymFormula)>,
        depth: usize,
    ) -> Result<(SymTerm, Vec<SymTerm>, SymTerm), VcError> {
        let (base_callee, explicit_targs) = axiom_codec::wire::ast::split_generic_header(callee);
        let spec = axiom_codec::v70::lookup_v70_intrinsic(callee).ok_or_else(|| {
            VcError::UnsupportedExpr {
                expr_kind: callee.to_string(),
                reason: "unknown v7.0 intrinsic".into(),
            }
        })?;
        if args.len() != spec.arity {
            return Err(VcError::InvalidContract {
                clause: callee.to_string(),
                reason: format!(
                    "{callee} expects {} argument(s), found {}",
                    spec.arity,
                    args.len()
                ),
            });
        }

        match base_callee {
            "vec_new" => {
                let (raw_cap, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let cap_bv = coerce_term_to_sort(&raw_cap, SmtSort::BitVec(64));
                let elem_ty = explicit_targs
                    .first()
                    .map(String::as_str)
                    .unwrap_or("u64");
                let arr_sort = vec_elem_array_sort(elem_ty);
                let id_hash = blake3::hash(
                    format!("{callee}:{depth}:{}:{cap_bv:?}:{elem_ty}", env1.len()).as_bytes(),
                )
                .to_hex();
                let short_id = &id_hash.as_str()[..10];
                let fresh_arr =
                    SymTerm::Var(format!("__v70_sym_vec_{short_id}"), arr_sort);
                let vec_term = SymTerm::FuncApp(
                    format!("{VEC_TAG_PREFIX}L{short_id}__{elem_ty}"),
                    vec![fresh_arr, SymTerm::ConstBv(0, 64), cap_bv],
                    SmtSort::BitVec(64),
                );
                Ok((vec_term, env1, mem1))
            }
            "vec_len" => {
                let (v_term, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (_elem_ty, _arr, len_t, _cap) = Self::extract_vec_descriptor(&v_term)?;
                Ok((len_t, env1, mem1))
            }
            "vec_cap" => {
                let (v_term, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (_elem_ty, _arr, _len, cap_t) = Self::extract_vec_descriptor(&v_term)?;
                Ok((cap_t, env1, mem1))
            }
            "vec_push" => {
                let (v_term, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (elem_ty, arr_t, len_t, cap_t) = Self::extract_vec_descriptor(&v_term)?;
                let arr_sort = infer_term_sort(&arr_t).unwrap_or_else(|| vec_elem_array_sort(&elem_ty));
                let elem_sort = arr_sort
                    .array_elem_sort()
                    .unwrap_or_else(|| parse_axiom_type_sort(&elem_ty, true).0);
                let (raw_val, mut env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let stored_val = if elem_sort == SmtSort::BitVec(8)
                    && infer_term_sort(&raw_val) == Some(SmtSort::BitVec(64))
                {
                    SymTerm::FuncApp(
                        BV_TRUNC_64_TO_8_FN.into(),
                        vec![raw_val],
                        SmtSort::BitVec(8),
                    )
                } else {
                    coerce_term_to_sort(&raw_val, elem_sort)
                };
                if collect_bounds && elem_sort.is_float() {
                    aux_vcs.push((
                        format!(
                            "{}: vec_push element must be finite (not NaN or Infinite)",
                            crate::error::ERR_FLOAT_NAN_OR_INF
                        ),
                        path_cond
                            .clone()
                            .implies(fp_is_finite_formula(stored_val.clone())),
                    ));
                }
                let compute_next = |old_arr: &SymTerm, old_len: &SymTerm, old_cap: &SymTerm| {
                    let next_arr = SymTerm::FuncApp(
                        "__smt_store".into(),
                        vec![old_arr.clone(), old_len.clone(), stored_val.clone()],
                        arr_sort,
                    );
                    let next_len = SymTerm::Add(
                        Box::new(old_len.clone()),
                        Box::new(SymTerm::ConstBv(1, 64)),
                    );
                    let cap_ge_next = SymFormula::Lt(
                        SymTerm::FuncApp(
                            "__bv64_unsigned".into(),
                            vec![old_len.clone()],
                            SmtSort::BitVec(64),
                        ),
                        old_cap.clone(),
                    );
                    let cap_is_zero = SymFormula::Eq(old_cap.clone(), SymTerm::ConstBv(0, 64));
                    let doubled = SymTerm::Mul(
                        Box::new(old_cap.clone()),
                        Box::new(SymTerm::ConstBv(2, 64)),
                    );
                    let doubled_ge = SymFormula::Ge(
                        SymTerm::FuncApp(
                            "__bv64_unsigned".into(),
                            vec![doubled.clone()],
                            SmtSort::BitVec(64),
                        ),
                        next_len.clone(),
                    );
                    let grown_nonzero = SymTerm::Ite(
                        Box::new(doubled_ge),
                        Box::new(doubled),
                        Box::new(next_len.clone()),
                    );
                    let grown = SymTerm::Ite(
                        Box::new(cap_is_zero),
                        Box::new(SymTerm::ConstBv(4, 64)),
                        Box::new(grown_nonzero),
                    );
                    let next_cap = SymTerm::Ite(
                        Box::new(cap_ge_next),
                        Box::new(old_cap.clone()),
                        Box::new(grown),
                    );
                    (next_arr, next_len, next_cap)
                };
                let (_next_arr, ret_new_len, _next_cap) = compute_next(&arr_t, &len_t, &cap_t);
                let mut leaves = Vec::new();
                Self::extract_vec_leaves(&v_term, &SymFormula::True, &mut leaves)?;
                for (_pk, leaf_tag, leaf_guard, _le, _la, _ll, _lc) in &leaves {
                    let g_clone = leaf_guard.clone();
                    Self::update_env_vec_tag(&mut env2, leaf_tag, &|oa, ol, oc| {
                        let (na, nl, nc) = compute_next(oa, ol, oc);
                        if matches!(g_clone, SymFormula::True) {
                            (na, nl, nc)
                        } else {
                            (
                                Self::merge_ite_term(&g_clone, &na, oa),
                                Self::merge_ite_term(&g_clone, &nl, ol),
                                Self::merge_ite_term(&g_clone, &nc, oc),
                            )
                        }
                    });
                }
                Ok((ret_new_len, env2, mem2))
            }
            "vec_get" => {
                let (v_term, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (raw_idx, env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (elem_ty, arr_t, len_t, _cap_t) = Self::extract_vec_descriptor(&v_term)?;
                let idx_bv = coerce_term_to_sort(&raw_idx, SmtSort::BitVec(64));
                if collect_bounds {
                    let bound_ok = SymFormula::Lt(
                        SymTerm::FuncApp(
                            "__bv64_unsigned".into(),
                            vec![idx_bv.clone()],
                            SmtSort::BitVec(64),
                        ),
                        len_t,
                    );
                    aux_vcs.push((
                        format!(
                            "{}: vec_get index < vec_len",
                            crate::error::ERR_BUFFER_OUT_OF_BOUNDS
                        ),
                        path_cond.clone().implies(bound_ok),
                    ));
                }
                let arr_sort = infer_term_sort(&arr_t).unwrap_or_else(|| vec_elem_array_sort(&elem_ty));
                let elem_sort = arr_sort
                    .array_elem_sort()
                    .unwrap_or_else(|| parse_axiom_type_sort(&elem_ty, true).0);
                let sel = SymTerm::FuncApp(
                    "__smt_select".into(),
                    vec![arr_t, idx_bv],
                    elem_sort,
                );
                let res = if elem_ty == "u8" && elem_sort == SmtSort::BitVec(8) {
                    SymTerm::FuncApp(
                        BV_ZEXT_8_TO_64_FN.into(),
                        vec![sel],
                        SmtSort::BitVec(64),
                    )
                } else {
                    sel
                };
                Ok((res, env2, mem2))
            }
            "vec_set" => {
                let (v_term, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (elem_ty, arr_t, len_t, _cap_t) = Self::extract_vec_descriptor(&v_term)?;
                let arr_sort = infer_term_sort(&arr_t).unwrap_or_else(|| vec_elem_array_sort(&elem_ty));
                let elem_sort = arr_sort
                    .array_elem_sort()
                    .unwrap_or_else(|| parse_axiom_type_sort(&elem_ty, true).0);
                let (raw_idx, env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (raw_val, mut env3, mem3) = self.eval_sym_expr_stateful(
                    &args[2],
                    &env2,
                    &mem2,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let idx_bv = coerce_term_to_sort(&raw_idx, SmtSort::BitVec(64));
                let stored_val = if elem_sort == SmtSort::BitVec(8)
                    && infer_term_sort(&raw_val) == Some(SmtSort::BitVec(64))
                {
                    SymTerm::FuncApp(
                        BV_TRUNC_64_TO_8_FN.into(),
                        vec![raw_val],
                        SmtSort::BitVec(8),
                    )
                } else {
                    coerce_term_to_sort(&raw_val, elem_sort)
                };
                if collect_bounds {
                    let bound_ok = SymFormula::Lt(
                        SymTerm::FuncApp(
                            "__bv64_unsigned".into(),
                            vec![idx_bv.clone()],
                            SmtSort::BitVec(64),
                        ),
                        len_t.clone(),
                    );
                    aux_vcs.push((
                        format!(
                            "{}: vec_set index < vec_len",
                            crate::error::ERR_BUFFER_OUT_OF_BOUNDS
                        ),
                        path_cond.clone().implies(bound_ok),
                    ));
                    if elem_sort.is_float() {
                        aux_vcs.push((
                            format!(
                                "{}: vec_set element must be finite (not NaN or Infinite)",
                                crate::error::ERR_FLOAT_NAN_OR_INF
                            ),
                            path_cond
                                .clone()
                                .implies(fp_is_finite_formula(stored_val.clone())),
                        ));
                    }
                }
                let mut leaves = Vec::new();
                Self::extract_vec_leaves(&v_term, &SymFormula::True, &mut leaves)?;
                for (_pk, leaf_tag, leaf_guard, _le, _la, _ll, _lc) in &leaves {
                    let g_clone = leaf_guard.clone();
                    let idx_c = idx_bv.clone();
                    let val_c = stored_val.clone();
                    Self::update_env_vec_tag(&mut env3, leaf_tag, &|oa, ol, oc| {
                        let na = SymTerm::FuncApp(
                            "__smt_store".into(),
                            vec![oa.clone(), idx_c.clone(), val_c.clone()],
                            arr_sort,
                        );
                        if matches!(g_clone, SymFormula::True) {
                            (na, ol.clone(), oc.clone())
                        } else {
                            (
                                Self::merge_ite_term(&g_clone, &na, oa),
                                ol.clone(),
                                oc.clone(),
                            )
                        }
                    });
                }
                Ok((len_t, env3, mem3))
            }
            "vec_pop" => {
                let (v_term, mut env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (elem_ty, arr_t, len_t, _cap_t) = Self::extract_vec_descriptor(&v_term)?;
                let arr_sort = infer_term_sort(&arr_t).unwrap_or_else(|| vec_elem_array_sort(&elem_ty));
                let elem_sort = arr_sort
                    .array_elem_sort()
                    .unwrap_or_else(|| parse_axiom_type_sort(&elem_ty, true).0);
                let non_empty = SymFormula::Gt(
                    SymTerm::FuncApp(
                        "__bv64_unsigned".into(),
                        vec![len_t.clone()],
                        SmtSort::BitVec(64),
                    ),
                    SymTerm::ConstBv(0, 64),
                );
                let last_idx = SymTerm::Sub(
                    Box::new(len_t.clone()),
                    Box::new(SymTerm::ConstBv(1, 64)),
                );
                let popped_raw = SymTerm::FuncApp(
                    "__smt_select".into(),
                    vec![arr_t, last_idx],
                    elem_sort,
                );
                let popped_val = if elem_ty == "u8" && elem_sort == SmtSort::BitVec(8) {
                    SymTerm::FuncApp(
                        BV_ZEXT_8_TO_64_FN.into(),
                        vec![popped_raw],
                        SmtSort::BitVec(64),
                    )
                } else {
                    popped_raw
                };
                let mut leaves = Vec::new();
                Self::extract_vec_leaves(&v_term, &SymFormula::True, &mut leaves)?;
                for (_pk, leaf_tag, leaf_guard, _le, _la, _ll, _lc) in &leaves {
                    let g_clone = leaf_guard.clone();
                    Self::update_env_vec_tag(&mut env1, leaf_tag, &|oa, ol, oc| {
                        let ne = SymFormula::Gt(
                            SymTerm::FuncApp(
                                "__bv64_unsigned".into(),
                                vec![ol.clone()],
                                SmtSort::BitVec(64),
                            ),
                            SymTerm::ConstBv(0, 64),
                        );
                        let nl = SymTerm::Ite(
                            Box::new(ne),
                            Box::new(SymTerm::Sub(
                                Box::new(ol.clone()),
                                Box::new(SymTerm::ConstBv(1, 64)),
                            )),
                            Box::new(SymTerm::ConstBv(0, 64)),
                        );
                        if matches!(g_clone, SymFormula::True) {
                            (oa.clone(), nl, oc.clone())
                        } else {
                            (
                                oa.clone(),
                                Self::merge_ite_term(&g_clone, &nl, ol),
                                oc.clone(),
                            )
                        }
                    });
                }
                let opt = self.build_option_sym_term(&elem_ty, non_empty, popped_val);
                Ok((opt, env1, mem1))
            }
            "vec_clear" => {
                let (v_term, mut env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let mut leaves = Vec::new();
                Self::extract_vec_leaves(&v_term, &SymFormula::True, &mut leaves)?;
                for (_pk, leaf_tag, leaf_guard, _le, _la, _ll, _lc) in &leaves {
                    let g_clone = leaf_guard.clone();
                    Self::update_env_vec_tag(&mut env1, leaf_tag, &|oa, ol, oc| {
                        let nl = SymTerm::ConstBv(0, 64);
                        if matches!(g_clone, SymFormula::True) {
                            (oa.clone(), nl, oc.clone())
                        } else {
                            (
                                oa.clone(),
                                Self::merge_ite_term(&g_clone, &nl, ol),
                                oc.clone(),
                            )
                        }
                    });
                }
                Ok((SymTerm::ConstBv(0, 64), env1, mem1))
            }
            "vec_reserve" => {
                let (v_term, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (raw_extra, mut env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let extra_bv = coerce_term_to_sort(&raw_extra, SmtSort::BitVec(64));
                let (_elem_ty, _arr_t, len_t, cap_t) = Self::extract_vec_descriptor(&v_term)?;
                let calc_cap = |ol: &SymTerm, oc: &SymTerm| {
                    let needed = SymTerm::Add(Box::new(ol.clone()), Box::new(extra_bv.clone()));
                    let cap_ok = SymFormula::Ge(
                        SymTerm::FuncApp(
                            "__bv64_unsigned".into(),
                            vec![oc.clone()],
                            SmtSort::BitVec(64),
                        ),
                        needed.clone(),
                    );
                    SymTerm::Ite(Box::new(cap_ok), Box::new(oc.clone()), Box::new(needed))
                };
                let ret_cap = calc_cap(&len_t, &cap_t);
                let mut leaves = Vec::new();
                Self::extract_vec_leaves(&v_term, &SymFormula::True, &mut leaves)?;
                for (_pk, leaf_tag, leaf_guard, _le, _la, _ll, _lc) in &leaves {
                    let g_clone = leaf_guard.clone();
                    Self::update_env_vec_tag(&mut env2, leaf_tag, &|oa, ol, oc| {
                        let nc = calc_cap(ol, oc);
                        if matches!(g_clone, SymFormula::True) {
                            (oa.clone(), ol.clone(), nc)
                        } else {
                            (
                                oa.clone(),
                                ol.clone(),
                                Self::merge_ite_term(&g_clone, &nc, oc),
                            )
                        }
                    });
                }
                Ok((ret_cap, env2, mem2))
            }
            "vec_as_slice" => {
                let (v_term, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (elem_ty, arr_t, len_t, _cap_t) = Self::extract_vec_descriptor(&v_term)?;
                let slice_t = SymTerm::FuncApp(
                    format!("{SLICE_TAG_PREFIX}{elem_ty}"),
                    vec![arr_t, len_t],
                    SmtSort::BitVec(64),
                );
                Ok((slice_t, env1, mem1))
            }
            "str_from_utf8" => {
                let (raw_t, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (bytes_arr, len_t, known_valid) =
                    if let Ok((_e, a, l)) = Self::extract_slice_descriptor(&raw_t) {
                        (a, l, false)
                    } else if let Ok((_e, a, l, _c)) = Self::extract_vec_descriptor(&raw_t) {
                        (a, l, false)
                    } else if let Ok((b, l, _v)) = Self::extract_str_descriptor(&raw_t) {
                        (b, l, true)
                    } else {
                        return Err(VcError::UnsupportedExpr {
                            expr_kind: format!("{raw_t:?}"),
                            reason: "str_from_utf8 expects &[u8], Vec<u8>, or Str".into(),
                        });
                    };
                let is_ok = if known_valid {
                    SymFormula::True
                } else {
                    SymFormula::Eq(
                        SymTerm::FuncApp(
                            "__axiom_utf8_valid".into(),
                            vec![bytes_arr.clone(), len_t.clone()],
                            SmtSort::Bool,
                        ),
                        SymTerm::ConstBool(true),
                    )
                };
                let err_off = SymTerm::FuncApp(
                    "__axiom_utf8_err_offset".into(),
                    vec![bytes_arr.clone(), len_t.clone()],
                    SmtSort::BitVec(64),
                );
                let ok_str = SymTerm::FuncApp(
                    format!("{STR_TAG_PREFIX}utf8"),
                    vec![bytes_arr, len_t, SymTerm::ConstBool(true)],
                    SmtSort::BitVec(64),
                );
                let res = self.build_result_sym_term("Str", "u64", is_ok, ok_str, err_off);
                Ok((res, env1, mem1))
            }
            "str_len" => {
                let (s_term, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (_bytes, len_t, _valid) = Self::extract_str_descriptor(&s_term)?;
                Ok((len_t, env1, mem1))
            }
            "str_byte_at" => {
                let (s_term, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (raw_idx, env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (bytes_t, len_t, _valid) = Self::extract_str_descriptor(&s_term)?;
                let idx_bv = coerce_term_to_sort(&raw_idx, SmtSort::BitVec(64));
                if collect_bounds {
                    let bound_ok = SymFormula::Lt(
                        SymTerm::FuncApp(
                            "__bv64_unsigned".into(),
                            vec![idx_bv.clone()],
                            SmtSort::BitVec(64),
                        ),
                        len_t,
                    );
                    aux_vcs.push((
                        format!(
                            "{}: str_byte_at index < str_len",
                            crate::error::ERR_BUFFER_OUT_OF_BOUNDS
                        ),
                        path_cond.clone().implies(bound_ok),
                    ));
                }
                let sel8 = SymTerm::FuncApp(
                    "__smt_select".into(),
                    vec![bytes_t, idx_bv],
                    SmtSort::BitVec(8),
                );
                let zext = SymTerm::FuncApp(
                    BV_ZEXT_8_TO_64_FN.into(),
                    vec![sel8],
                    SmtSort::BitVec(64),
                );
                Ok((zext, env2, mem2))
            }
            "str_eq" => {
                let (a_term, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (b_term, env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (ba, la, _va) = Self::extract_str_descriptor(&a_term)?;
                let (bb, lb, _vb) = Self::extract_str_descriptor(&b_term)?;
                let res = if ba == bb && la == lb {
                    SymTerm::ConstBool(true)
                } else {
                    let eq_bytes_uf = SymTerm::FuncApp(
                        "__axiom_str_eq_bytes".into(),
                        vec![ba.clone(), bb.clone(), la.clone()],
                        SmtSort::Bool,
                    );
                    let same_bytes = SymTerm::Ite(
                        Box::new(SymFormula::Eq(ba, bb)),
                        Box::new(SymTerm::ConstBool(true)),
                        Box::new(eq_bytes_uf),
                    );
                    SymTerm::Ite(
                        Box::new(SymFormula::Eq(la, lb)),
                        Box::new(same_bytes),
                        Box::new(SymTerm::ConstBool(false)),
                    )
                };
                Ok((res, env2, mem2))
            }
            "str_concat" => {
                let (a_term, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (b_term, env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (ba, la, va) = Self::extract_str_descriptor(&a_term)?;
                let (bb, lb, vb) = Self::extract_str_descriptor(&b_term)?;
                let new_len = SymTerm::Add(Box::new(la.clone()), Box::new(lb.clone()));
                let new_bytes = SymTerm::FuncApp(
                    "__axiom_str_concat_bytes".into(),
                    vec![ba, la, bb, lb],
                    SmtSort::ArrayBv(8),
                );
                let new_valid = SymTerm::Ite(
                    Box::new(SymFormula::Eq(va, SymTerm::ConstBool(true))),
                    Box::new(vb),
                    Box::new(SymTerm::ConstBool(false)),
                );
                let out = SymTerm::FuncApp(
                    format!("{STR_TAG_PREFIX}concat"),
                    vec![new_bytes, new_len, new_valid],
                    SmtSort::BitVec(64),
                );
                Ok((out, env2, mem2))
            }
            "str_slice" => {
                let (s_term, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (raw_lo, env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (raw_hi, env3, mem3) = self.eval_sym_expr_stateful(
                    &args[2],
                    &env2,
                    &mem2,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (bytes_t, len_t, valid_t) = Self::extract_str_descriptor(&s_term)?;
                let lo_bv = coerce_term_to_sort(&raw_lo, SmtSort::BitVec(64));
                let hi_bv = coerce_term_to_sort(&raw_hi, SmtSort::BitVec(64));
                if collect_bounds {
                    let lo_le_hi = SymFormula::Le(
                        SymTerm::FuncApp(
                            "__bv64_unsigned".into(),
                            vec![lo_bv.clone()],
                            SmtSort::BitVec(64),
                        ),
                        hi_bv.clone(),
                    );
                    let hi_le_len = SymFormula::Le(
                        SymTerm::FuncApp(
                            "__bv64_unsigned".into(),
                            vec![hi_bv.clone()],
                            SmtSort::BitVec(64),
                        ),
                        len_t,
                    );
                    aux_vcs.push((
                        format!(
                            "{}: str_slice bounds lo <= hi && hi <= str_len",
                            crate::error::ERR_BUFFER_OUT_OF_BOUNDS
                        ),
                        path_cond.clone().implies(lo_le_hi.and(hi_le_len)),
                    ));
                }
                let new_len = SymTerm::Sub(Box::new(hi_bv.clone()), Box::new(lo_bv.clone()));
                let new_bytes = SymTerm::FuncApp(
                    "__axiom_str_slice_bytes".into(),
                    vec![bytes_t, lo_bv, hi_bv],
                    SmtSort::ArrayBv(8),
                );
                let out = SymTerm::FuncApp(
                    format!("{STR_TAG_PREFIX}slice"),
                    vec![new_bytes, new_len, valid_t],
                    SmtSort::BitVec(64),
                );
                Ok((out, env3, mem3))
            }
            "str_find" => {
                let (h_term, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (n_term, env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (bh, lh, _vh) = Self::extract_str_descriptor(&h_term)?;
                let (bn, ln, _vn) = Self::extract_str_descriptor(&n_term)?;
                let uf_ok = SymTerm::FuncApp(
                    "__axiom_str_find_ok".into(),
                    vec![bh.clone(), lh.clone(), bn.clone(), ln.clone()],
                    SmtSort::Bool,
                );
                let ok_term = SymTerm::Ite(
                    Box::new(SymFormula::Gt(
                        SymTerm::FuncApp(
                            "__bv64_unsigned".into(),
                            vec![ln.clone()],
                            SmtSort::BitVec(64),
                        ),
                        lh.clone(),
                    )),
                    Box::new(SymTerm::ConstBool(false)),
                    Box::new(uf_ok),
                );
                let idx = SymTerm::FuncApp(
                    "__axiom_str_find_idx".into(),
                    vec![bh, lh, bn, ln],
                    SmtSort::BitVec(64),
                );
                let opt = self.build_option_sym_term(
                    "u64",
                    SymFormula::Eq(ok_term, SymTerm::ConstBool(true)),
                    idx,
                );
                Ok((opt, env2, mem2))
            }
            "str_starts_with" => {
                let (s_term, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (p_term, env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (bs, ls, _vs) = Self::extract_str_descriptor(&s_term)?;
                let (bp, lp, _vp) = Self::extract_str_descriptor(&p_term)?;
                let uf_sw = SymTerm::FuncApp(
                    "__axiom_str_starts_with".into(),
                    vec![bs, ls.clone(), bp, lp.clone()],
                    SmtSort::Bool,
                );
                let nonempty_res = SymTerm::Ite(
                    Box::new(SymFormula::Eq(lp.clone(), SymTerm::ConstBv(0, 64))),
                    Box::new(SymTerm::ConstBool(true)),
                    Box::new(uf_sw),
                );
                let res = SymTerm::Ite(
                    Box::new(SymFormula::Gt(
                        SymTerm::FuncApp(
                            "__bv64_unsigned".into(),
                            vec![lp],
                            SmtSort::BitVec(64),
                        ),
                        ls,
                    )),
                    Box::new(SymTerm::ConstBool(false)),
                    Box::new(nonempty_res),
                );
                Ok((res, env2, mem2))
            }
            "str_parse_u64" => {
                let (s_term, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (bs, ls, _vs) = Self::extract_str_descriptor(&s_term)?;
                let ok_term = SymTerm::Ite(
                    Box::new(SymFormula::Eq(ls.clone(), SymTerm::ConstBv(0, 64))),
                    Box::new(SymTerm::ConstBool(false)),
                    Box::new(SymTerm::FuncApp(
                        "__axiom_str_parse_u64_ok".into(),
                        vec![bs.clone(), ls.clone()],
                        SmtSort::Bool,
                    )),
                );
                let val_t = SymTerm::FuncApp(
                    "__axiom_str_parse_u64_val".into(),
                    vec![bs.clone(), ls.clone()],
                    SmtSort::BitVec(64),
                );
                let err_t = SymTerm::Ite(
                    Box::new(SymFormula::Eq(ls.clone(), SymTerm::ConstBv(0, 64))),
                    Box::new(SymTerm::ConstBv(1, 64)),
                    Box::new(SymTerm::FuncApp(
                        "__axiom_str_parse_u64_err".into(),
                        vec![bs, ls],
                        SmtSort::BitVec(64),
                    )),
                );
                let res = self.build_result_sym_term(
                    "u64",
                    "u64",
                    SymFormula::Eq(ok_term, SymTerm::ConstBool(true)),
                    val_t,
                    err_t,
                );
                Ok((res, env1, mem1))
            }
            "str_from_u64" => {
                let (raw_n, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let n_bv = coerce_term_to_sort(&raw_n, SmtSort::BitVec(64));
                let len_t = Self::exact_u64_decimal_len_term(&n_bv);
                let bytes_t = SymTerm::FuncApp(
                    "__axiom_str_from_u64_bytes".into(),
                    vec![n_bv],
                    SmtSort::ArrayBv(8),
                );
                let out = SymTerm::FuncApp(
                    format!("{STR_TAG_PREFIX}from_u64"),
                    vec![bytes_t, len_t, SymTerm::ConstBool(true)],
                    SmtSort::BitVec(64),
                );
                Ok((out, env1, mem1))
            }
            "clock_now_ms" => {
                let (cap_t, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let res = SymTerm::FuncApp(
                    "__wasi_clock_now_ms".into(),
                    vec![coerce_term_to_sort(&cap_t, SmtSort::BitVec(64))],
                    SmtSort::BitVec(64),
                );
                Ok((res, env1, mem1))
            }
            "io_print" => {
                let (_cap_t, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (msg_t, env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (_b, len_t, _v) = Self::extract_str_descriptor(&msg_t)?;
                Ok((len_t, env2, mem2))
            }
            "io_read_line" => {
                let (cap_t, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let cap_bv = coerce_term_to_sort(&cap_t, SmtSort::BitVec(64));
                let ok = SymFormula::Eq(
                    SymTerm::FuncApp("__wasi_io_read_ok".into(), vec![cap_bv.clone()], SmtSort::Bool),
                    SymTerm::ConstBool(true),
                );
                let ok_str = SymTerm::FuncApp(
                    format!("{STR_TAG_PREFIX}wasi_line"),
                    vec![
                        SymTerm::FuncApp(
                            "__wasi_io_read_bytes".into(),
                            vec![cap_bv.clone()],
                            SmtSort::ArrayBv(8),
                        ),
                        SymTerm::FuncApp(
                            "__wasi_io_read_len".into(),
                            vec![cap_bv.clone()],
                            SmtSort::BitVec(64),
                        ),
                        SymTerm::ConstBool(true),
                    ],
                    SmtSort::BitVec(64),
                );
                let err_c = SymTerm::FuncApp(
                    "__wasi_io_read_err".into(),
                    vec![cap_bv],
                    SmtSort::BitVec(64),
                );
                Ok((self.build_result_sym_term("Str", "u64", ok, ok_str, err_c), env1, mem1))
            }
            "fs_read_str" | "http_get" => {
                let (cap_t, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (arg_s, env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let cap_bv = coerce_term_to_sort(&cap_t, SmtSort::BitVec(64));
                let (ab, al, _av) = Self::extract_str_descriptor(&arg_s)?;
                let uf_args = vec![cap_bv, ab, al];
                let ok = SymFormula::Eq(
                    SymTerm::FuncApp(format!("__wasi_{base_callee}_ok"), uf_args.clone(), SmtSort::Bool),
                    SymTerm::ConstBool(true),
                );
                let ok_str = SymTerm::FuncApp(
                    format!("{STR_TAG_PREFIX}wasi_{base_callee}"),
                    vec![
                        SymTerm::FuncApp(
                            format!("__wasi_{base_callee}_bytes"),
                            uf_args.clone(),
                            SmtSort::ArrayBv(8),
                        ),
                        SymTerm::FuncApp(
                            format!("__wasi_{base_callee}_len"),
                            uf_args.clone(),
                            SmtSort::BitVec(64),
                        ),
                        SymTerm::ConstBool(true),
                    ],
                    SmtSort::BitVec(64),
                );
                let err_c = SymTerm::FuncApp(
                    format!("__wasi_{base_callee}_err"),
                    uf_args,
                    SmtSort::BitVec(64),
                );
                Ok((self.build_result_sym_term("Str", "u64", ok, ok_str, err_c), env2, mem2))
            }
            "fs_write_str" => {
                let (cap_t, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (path_s, env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (data_s, env3, mem3) = self.eval_sym_expr_stateful(
                    &args[2],
                    &env2,
                    &mem2,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let cap_bv = coerce_term_to_sort(&cap_t, SmtSort::BitVec(64));
                let (pb, pl, _pv) = Self::extract_str_descriptor(&path_s)?;
                let (db, dl, _dv) = Self::extract_str_descriptor(&data_s)?;
                let uf_args = vec![cap_bv, pb, pl, db, dl.clone()];
                let ok = SymFormula::Eq(
                    SymTerm::FuncApp("__wasi_fs_write_ok".into(), uf_args.clone(), SmtSort::Bool),
                    SymTerm::ConstBool(true),
                );
                let err_c = SymTerm::FuncApp(
                    "__wasi_fs_write_err".into(),
                    uf_args,
                    SmtSort::BitVec(64),
                );
                Ok((self.build_result_sym_term("u64", "u64", ok, dl, err_c), env3, mem3))
            }
            "http_post" => {
                let (cap_t, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (url_s, env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (body_s, env3, mem3) = self.eval_sym_expr_stateful(
                    &args[2],
                    &env2,
                    &mem2,
                    path_cond,
                    ret_sort,
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let cap_bv = coerce_term_to_sort(&cap_t, SmtSort::BitVec(64));
                let (ub, ul, _uv) = Self::extract_str_descriptor(&url_s)?;
                let (bb, bl, _bv) = Self::extract_str_descriptor(&body_s)?;
                let uf_args = vec![cap_bv, ub, ul, bb, bl];
                let ok = SymFormula::Eq(
                    SymTerm::FuncApp("__wasi_http_post_ok".into(), uf_args.clone(), SmtSort::Bool),
                    SymTerm::ConstBool(true),
                );
                let ok_str = SymTerm::FuncApp(
                    format!("{STR_TAG_PREFIX}wasi_http_post"),
                    vec![
                        SymTerm::FuncApp(
                            "__wasi_http_post_bytes".into(),
                            uf_args.clone(),
                            SmtSort::ArrayBv(8),
                        ),
                        SymTerm::FuncApp(
                            "__wasi_http_post_len".into(),
                            uf_args.clone(),
                            SmtSort::BitVec(64),
                        ),
                        SymTerm::ConstBool(true),
                    ],
                    SmtSort::BitVec(64),
                );
                let err_c = SymTerm::FuncApp(
                    "__wasi_http_post_err".into(),
                    uf_args,
                    SmtSort::BitVec(64),
                );
                Ok((self.build_result_sym_term("Str", "u64", ok, ok_str, err_c), env3, mem3))
            }
            other => Err(VcError::UnsupportedExpr {
                expr_kind: other.to_string(),
                reason: "unhandled v7.0 intrinsic in vcgen".into(),
            }),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn eval_builtin_v40_pure_call(
        &self,
        callee: &str,
        args: &[WireExpr],
        sym_env: &[SymTerm],
        mem_curr: &SymTerm,
        path_cond: &SymFormula,
        collect_bounds: bool,
        aux_vcs: &mut Vec<(String, SymFormula)>,
        depth: usize,
    ) -> Result<(SymTerm, Vec<SymTerm>, SymTerm), VcError> {
        let check_arity = |expected: usize| -> Result<(), VcError> {
            if args.len() != expected {
                Err(VcError::InvalidContract {
                    clause: callee.to_string(),
                    reason: format!(
                        "built-in intrinsic '{callee}' expects {expected} argument(s), found {}",
                        args.len()
                    ),
                })
            } else {
                Ok(())
            }
        };

        match callee {
            "abs_f64" | "abs_f32" | "floor_f64" | "floor_f32" | "sqrt_f64" | "sqrt_f32"
            | "rsqrt_f64" | "rsqrt_f32" | "sin_f64" | "sin_f32" | "cos_f64" | "cos_f32"
            | "exp_f64" | "exp_f32" => {
                check_arity(1)?;
                let fp_sort = if callee.ends_with("_f32") {
                    SmtSort::Float32
                } else {
                    SmtSort::Float64
                };
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(fp_sort),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_fp = coerce_term_to_sort(&raw_x, fp_sort);
                if collect_bounds {
                    let known_interval = extract_constant_clamp_bounds(&x_fp)
                        .or_else(|| extract_const_f64_term(&x_fp).map(|c| (c, c)));
                    match callee {
                        "sqrt_f64" | "sqrt_f32" => {
                            let ok = if known_interval.is_some_and(|(lo, _hi)| lo >= 0.0) {
                                SymFormula::True
                            } else {
                                fp_is_finite_formula(x_fp.clone()).and(SymFormula::Ge(
                                    x_fp.clone(),
                                    fp_const_from_f64(0.0, fp_sort),
                                ))
                            };
                            aux_vcs.push((
                                format!(
                                    "{}: {callee} requires finite argument x >= 0.0",
                                    crate::error::ERR_FLOAT_NAN_OR_INF
                                ),
                                path_cond.clone().implies(ok),
                            ));
                        }
                        "rsqrt_f64" | "rsqrt_f32" => {
                            let min_pos_val = if fp_sort == SmtSort::Float32 {
                                1.0e-36_f32 as f64
                            } else {
                                1.0e-300_f64
                            };
                            let ok = if known_interval.is_some_and(|(lo, _hi)| lo >= min_pos_val) {
                                SymFormula::True
                            } else {
                                let min_pos = if fp_sort == SmtSort::Float32 {
                                    fp32_const_term(1.0e-36_f32.to_bits())
                                } else {
                                    fp64_const_term(1.0e-300_f64.to_bits())
                                };
                                fp_is_finite_formula(x_fp.clone())
                                    .and(SymFormula::Ge(x_fp.clone(), min_pos))
                            };
                            aux_vcs.push((
                                format!(
                                    "{}: {callee} requires strictly positive non-overflowing finite argument",
                                    crate::error::ERR_FLOAT_NAN_OR_INF
                                ),
                                path_cond.clone().implies(ok),
                            ));
                        }
                        "exp_f64" | "exp_f32" => {
                            let max_exp_val = if fp_sort == SmtSort::Float32 {
                                88.0_f32 as f64
                            } else {
                                709.0_f64
                            };
                            let ok = if known_interval.is_some_and(|(_lo, hi)| hi <= max_exp_val) {
                                SymFormula::True
                            } else {
                                let max_exp = if fp_sort == SmtSort::Float32 {
                                    fp32_const_term(88.0_f32.to_bits())
                                } else {
                                    fp64_const_term(709.0_f64.to_bits())
                                };
                                fp_is_finite_formula(x_fp.clone())
                                    .and(SymFormula::Le(x_fp.clone(), max_exp))
                            };
                            aux_vcs.push((
                                format!(
                                    "{}: {callee} requires finite argument within non-overflowing domain",
                                    crate::error::ERR_FLOAT_NAN_OR_INF
                                ),
                                path_cond.clone().implies(ok),
                            ));
                        }
                        _ => {
                            let fin = fp_is_finite_formula(x_fp.clone());
                            if fin != SymFormula::True {
                                aux_vcs.push((
                                    format!(
                                        "{}: {callee} argument must be finite",
                                        crate::error::ERR_FLOAT_NAN_OR_INF
                                    ),
                                    path_cond.clone().implies(fin),
                                ));
                            }
                        }
                    }
                }
                let fn_tag = match callee {
                    "abs_f64" | "abs_f32" => FP_ABS_FN.to_string(),
                    "floor_f64" | "floor_f32" => FP_FLOOR_FN.to_string(),
                    "sqrt_f64" | "sqrt_f32" => FP_SQRT_FN.to_string(),
                    _ => format!("__axiom_{callee}"),
                };
                Ok((SymTerm::FuncApp(fn_tag, vec![x_fp], fp_sort), env1, mem1))
            }
            "min_f64" | "min_f32" | "max_f64" | "max_f32" => {
                check_arity(2)?;
                let fp_sort = if callee.ends_with("_f32") {
                    SmtSort::Float32
                } else {
                    SmtSort::Float64
                };
                let outer_fn_tag = if callee.starts_with("min_") {
                    FP_MIN_FN
                } else {
                    FP_MAX_FN
                };
                let inner_fn_tag = if callee.starts_with("min_") {
                    FP_MAX_FN
                } else {
                    FP_MIN_FN
                };
                let opposite_callee = match callee {
                    "min_f64" => "max_f64",
                    "max_f64" => "min_f64",
                    "min_f32" => "max_f32",
                    _ => "min_f32",
                };

                // Fast path: two-sided finite constant clamp `min(max(x, C_lo), C_hi)` or
                // `max(min(x, C_hi), C_lo)` (in either operand order). IEEE-754 `fp.min`/`fp.max`
                // with finite constants guarantees a finite result in `[min(C1, C2), max(C1, C2)]`
                // even when `x` is NaN or +/-Inf, so skip redundant intermediate `fp_is_finite`
                // aux VCs while still evaluating `x` with `collect_bounds` for inner domain/slice checks.
                if let WireExpr::Call(inner_c, inner_args) = &args[0] {
                    if inner_c == opposite_callee
                        && self.is_builtin_v40_pure_op(inner_c)
                        && inner_args.len() == 2
                        && extract_wire_finite_fp_const(&args[1], fp_sort).is_some()
                        && (extract_wire_finite_fp_const(&inner_args[0], fp_sort).is_some()
                            || extract_wire_finite_fp_const(&inner_args[1], fp_sort).is_some())
                    {
                        let (raw_ia, e1, m1) = self.eval_sym_expr_stateful(
                            &inner_args[0],
                            sym_env,
                            mem_curr,
                            path_cond,
                            Some(fp_sort),
                            collect_bounds,
                            aux_vcs,
                            depth + 2,
                        )?;
                        let (raw_ib, e2, m2) = self.eval_sym_expr_stateful(
                            &inner_args[1],
                            &e1,
                            &m1,
                            path_cond,
                            Some(fp_sort),
                            collect_bounds,
                            aux_vcs,
                            depth + 2,
                        )?;
                        let (raw_ob, e3, m3) = self.eval_sym_expr_stateful(
                            &args[1],
                            &e2,
                            &m2,
                            path_cond,
                            Some(fp_sort),
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let ia_fp = coerce_term_to_sort(&raw_ia, fp_sort);
                        let ib_fp = coerce_term_to_sort(&raw_ib, fp_sort);
                        let ob_fp = coerce_term_to_sort(&raw_ob, fp_sort);
                        let inner_t =
                            SymTerm::FuncApp(inner_fn_tag.into(), vec![ia_fp, ib_fp], fp_sort);
                        return Ok((
                            SymTerm::FuncApp(outer_fn_tag.into(), vec![inner_t, ob_fp], fp_sort),
                            e3,
                            m3,
                        ));
                    }
                }
                if let WireExpr::Call(inner_c, inner_args) = &args[1] {
                    if inner_c == opposite_callee
                        && self.is_builtin_v40_pure_op(inner_c)
                        && inner_args.len() == 2
                        && extract_wire_finite_fp_const(&args[0], fp_sort).is_some()
                        && (extract_wire_finite_fp_const(&inner_args[0], fp_sort).is_some()
                            || extract_wire_finite_fp_const(&inner_args[1], fp_sort).is_some())
                    {
                        let (raw_oa, e1, m1) = self.eval_sym_expr_stateful(
                            &args[0],
                            sym_env,
                            mem_curr,
                            path_cond,
                            Some(fp_sort),
                            collect_bounds,
                            aux_vcs,
                            depth + 1,
                        )?;
                        let (raw_ia, e2, m2) = self.eval_sym_expr_stateful(
                            &inner_args[0],
                            &e1,
                            &m1,
                            path_cond,
                            Some(fp_sort),
                            collect_bounds,
                            aux_vcs,
                            depth + 2,
                        )?;
                        let (raw_ib, e3, m3) = self.eval_sym_expr_stateful(
                            &inner_args[1],
                            &e2,
                            &m2,
                            path_cond,
                            Some(fp_sort),
                            collect_bounds,
                            aux_vcs,
                            depth + 2,
                        )?;
                        let oa_fp = coerce_term_to_sort(&raw_oa, fp_sort);
                        let ia_fp = coerce_term_to_sort(&raw_ia, fp_sort);
                        let ib_fp = coerce_term_to_sort(&raw_ib, fp_sort);
                        let inner_t =
                            SymTerm::FuncApp(inner_fn_tag.into(), vec![ia_fp, ib_fp], fp_sort);
                        return Ok((
                            SymTerm::FuncApp(outer_fn_tag.into(), vec![oa_fp, inner_t], fp_sort),
                            e3,
                            m3,
                        ));
                    }
                }

                let (raw_a, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(fp_sort),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (raw_b, env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    Some(fp_sort),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let a_fp = coerce_term_to_sort(&raw_a, fp_sort);
                let b_fp = coerce_term_to_sort(&raw_b, fp_sort);
                if collect_bounds {
                    let ok = fp_is_finite_formula(a_fp.clone())
                        .and(fp_is_finite_formula(b_fp.clone()));
                    if ok != SymFormula::True {
                        aux_vcs.push((
                            format!(
                                "{}: {callee} arguments must be finite",
                                crate::error::ERR_FLOAT_NAN_OR_INF
                            ),
                            path_cond.clone().implies(ok),
                        ));
                    }
                }
                Ok((
                    SymTerm::FuncApp(outer_fn_tag.into(), vec![a_fp, b_fp], fp_sort),
                    env2,
                    mem2,
                ))
            }
            "fma_f64" | "fma_f32" => {
                check_arity(3)?;
                let fp_sort = if callee.ends_with("_f32") {
                    SmtSort::Float32
                } else {
                    SmtSort::Float64
                };
                let (raw_a, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(fp_sort),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (raw_b, env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    Some(fp_sort),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (raw_c, env3, mem3) = self.eval_sym_expr_stateful(
                    &args[2],
                    &env2,
                    &mem2,
                    path_cond,
                    Some(fp_sort),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let a_fp = coerce_term_to_sort(&raw_a, fp_sort);
                let b_fp = coerce_term_to_sort(&raw_b, fp_sort);
                let c_fp = coerce_term_to_sort(&raw_c, fp_sort);
                let res = SymTerm::FuncApp(
                    FP_FMA_FN.into(),
                    vec![a_fp.clone(), b_fp.clone(), c_fp.clone()],
                    fp_sort,
                );
                if collect_bounds {
                    let ok = fp_is_finite_formula(a_fp)
                        .and(fp_is_finite_formula(b_fp))
                        .and(fp_is_finite_formula(c_fp))
                        .and(fp_is_finite_formula(res.clone()));
                    aux_vcs.push((
                        format!(
                            "{}: {callee} operands and fused result must be finite",
                            crate::error::ERR_FLOAT_NAN_OR_INF
                        ),
                        path_cond.clone().implies(ok),
                    ));
                }
                Ok((res, env3, mem3))
            }
            "f64_to_f32" => {
                check_arity(1)?;
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(SmtSort::Float64),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_fp = coerce_term_to_sort(&raw_x, SmtSort::Float64);
                let res =
                    SymTerm::FuncApp(FP_F64_TO_F32_FN.into(), vec![x_fp.clone()], SmtSort::Float32);
                if collect_bounds {
                    let max_f32_in_f64 = fp64_const_term(3.402_823_4e38_f64.to_bits());
                    let min_f32_in_f64 = fp64_const_term((-3.402_823_4e38_f64).to_bits());
                    let ok = fp_is_finite_formula(x_fp.clone())
                        .and(SymFormula::Ge(x_fp.clone(), min_f32_in_f64))
                        .and(SymFormula::Le(x_fp, max_f32_in_f64))
                        .and(fp_is_finite_formula(res.clone()));
                    aux_vcs.push((
                        format!(
                            "{}: f64_to_f32 requires |x| <= 3.4028234e38 to prevent f32 overflow",
                            crate::error::ERR_FLOAT_NAN_OR_INF
                        ),
                        path_cond.clone().implies(ok),
                    ));
                }
                Ok((res, env1, mem1))
            }
            "f32_to_f64" => {
                check_arity(1)?;
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(SmtSort::Float32),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_fp = coerce_term_to_sort(&raw_x, SmtSort::Float32);
                if collect_bounds {
                    let fin = fp_is_finite_formula(x_fp.clone());
                    if fin != SymFormula::True {
                        aux_vcs.push((
                            format!(
                                "{}: f32_to_f64 argument must be finite",
                                crate::error::ERR_FLOAT_NAN_OR_INF
                            ),
                            path_cond.clone().implies(fin),
                        ));
                    }
                }
                Ok((
                    SymTerm::FuncApp(FP_F32_TO_F64_FN.into(), vec![x_fp], SmtSort::Float64),
                    env1,
                    mem1,
                ))
            }
            "i64_to_f64" => {
                check_arity(1)?;
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(SmtSort::SignedBitVec(64)),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_sbv = coerce_term_to_sort(&raw_x, SmtSort::SignedBitVec(64));
                Ok((
                    SymTerm::FuncApp(FP_I64_TO_F64_FN.into(), vec![x_sbv], SmtSort::Float64),
                    env1,
                    mem1,
                ))
            }
            "i32_to_f64" => {
                check_arity(1)?;
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(SmtSort::SignedBitVec(32)),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_sbv = coerce_term_to_sort(&raw_x, SmtSort::SignedBitVec(32));
                Ok((
                    SymTerm::FuncApp(FP_I32_TO_F64_FN.into(), vec![x_sbv], SmtSort::Float64),
                    env1,
                    mem1,
                ))
            }
            "u32_to_f64" => {
                check_arity(1)?;
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(SmtSort::BitVec(32)),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_bv = coerce_term_to_sort(&raw_x, SmtSort::BitVec(32));
                Ok((
                    SymTerm::FuncApp(FP_U32_TO_F64_FN.into(), vec![x_bv], SmtSort::Float64),
                    env1,
                    mem1,
                ))
            }
            "u64_to_f64" => {
                check_arity(1)?;
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(SmtSort::BitVec(64)),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_bv = coerce_term_to_sort(&raw_x, SmtSort::BitVec(64));
                Ok((
                    SymTerm::FuncApp(FP_U64_TO_F64_FN.into(), vec![x_bv], SmtSort::Float64),
                    env1,
                    mem1,
                ))
            }
            "i64_to_f32" => {
                check_arity(1)?;
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(SmtSort::SignedBitVec(64)),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_sbv = coerce_term_to_sort(&raw_x, SmtSort::SignedBitVec(64));
                Ok((
                    SymTerm::FuncApp(FP_I64_TO_F32_FN.into(), vec![x_sbv], SmtSort::Float32),
                    env1,
                    mem1,
                ))
            }
            "i32_to_f32" => {
                check_arity(1)?;
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(SmtSort::SignedBitVec(32)),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_sbv = coerce_term_to_sort(&raw_x, SmtSort::SignedBitVec(32));
                Ok((
                    SymTerm::FuncApp(FP_I32_TO_F32_FN.into(), vec![x_sbv], SmtSort::Float32),
                    env1,
                    mem1,
                ))
            }
            "u32_to_f32" => {
                check_arity(1)?;
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(SmtSort::BitVec(32)),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_bv = coerce_term_to_sort(&raw_x, SmtSort::BitVec(32));
                Ok((
                    SymTerm::FuncApp(FP_U32_TO_F32_FN.into(), vec![x_bv], SmtSort::Float32),
                    env1,
                    mem1,
                ))
            }
            "u64_to_f32" => {
                check_arity(1)?;
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(SmtSort::BitVec(64)),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_bv = coerce_term_to_sort(&raw_x, SmtSort::BitVec(64));
                Ok((
                    SymTerm::FuncApp(FP_U64_TO_F32_FN.into(), vec![x_bv], SmtSort::Float32),
                    env1,
                    mem1,
                ))
            }
            "u32_to_u64" | "u32_to_i64" => {
                check_arity(1)?;
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(SmtSort::BitVec(32)),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_bv = coerce_term_to_sort(&raw_x, SmtSort::BitVec(32));
                let out_sort = if callee == "u32_to_u64" {
                    SmtSort::BitVec(64)
                } else {
                    SmtSort::SignedBitVec(64)
                };
                Ok((
                    SymTerm::FuncApp(BV_ZEXT_32_TO_64_FN.into(), vec![x_bv], out_sort),
                    env1,
                    mem1,
                ))
            }
            "i32_to_i64" => {
                check_arity(1)?;
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(SmtSort::SignedBitVec(32)),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_sbv = coerce_term_to_sort(&raw_x, SmtSort::SignedBitVec(32));
                Ok((
                    SymTerm::FuncApp(
                        BV_SEXT_32_TO_64_FN.into(),
                        vec![x_sbv],
                        SmtSort::SignedBitVec(64),
                    ),
                    env1,
                    mem1,
                ))
            }
            "u64_to_u32" | "i64_to_i32" => {
                check_arity(1)?;
                let in_sort = if callee == "u64_to_u32" {
                    SmtSort::BitVec(64)
                } else {
                    SmtSort::SignedBitVec(64)
                };
                let out_sort = if callee == "u64_to_u32" {
                    SmtSort::BitVec(32)
                } else {
                    SmtSort::SignedBitVec(32)
                };
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(in_sort),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_bv = coerce_term_to_sort(&raw_x, in_sort);
                Ok((
                    SymTerm::FuncApp(BV_TRUNC_64_TO_32_FN.into(), vec![x_bv], out_sort),
                    env1,
                    mem1,
                ))
            }
            "u64_to_i64" | "i64_to_u64" => {
                check_arity(1)?;
                let in_sort = if callee == "u64_to_i64" {
                    SmtSort::BitVec(64)
                } else {
                    SmtSort::SignedBitVec(64)
                };
                let out_sort = if callee == "u64_to_i64" {
                    SmtSort::SignedBitVec(64)
                } else {
                    SmtSort::BitVec(64)
                };
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(in_sort),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_bv = coerce_term_to_sort(&raw_x, in_sort);
                Ok((
                    SymTerm::FuncApp(BV_REINTERP_64_FN.into(), vec![x_bv], out_sort),
                    env1,
                    mem1,
                ))
            }
            "f32_to_u32_sat" | "f32_to_u64_sat" | "f32_to_i64_sat" => {
                check_arity(1)?;
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(SmtSort::Float32),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_fp = coerce_term_to_sort(&raw_x, SmtSort::Float32);
                if collect_bounds {
                    let fin = fp_is_finite_formula(x_fp.clone());
                    if fin != SymFormula::True {
                        aux_vcs.push((
                            format!(
                                "{}: {callee} argument must be finite",
                                crate::error::ERR_FLOAT_NAN_OR_INF
                            ),
                            path_cond.clone().implies(fin),
                        ));
                    }
                }
                let (fn_tag, out_sort) = match callee {
                    "f32_to_u32_sat" => (FP_F32_TO_U32_SAT_FN, SmtSort::BitVec(32)),
                    "f32_to_u64_sat" => (FP_F32_TO_U64_SAT_FN, SmtSort::BitVec(64)),
                    _ => (FP_F32_TO_I64_SAT_FN, SmtSort::SignedBitVec(64)),
                };
                Ok((SymTerm::FuncApp(fn_tag.into(), vec![x_fp], out_sort), env1, mem1))
            }
            "f64_to_u32_sat" | "f64_to_u64_sat" | "f64_to_i64_sat" => {
                check_arity(1)?;
                let (raw_x, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(SmtSort::Float64),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let x_fp = coerce_term_to_sort(&raw_x, SmtSort::Float64);
                if collect_bounds {
                    let fin = fp_is_finite_formula(x_fp.clone());
                    if fin != SymFormula::True {
                        aux_vcs.push((
                            format!(
                                "{}: {callee} argument must be finite",
                                crate::error::ERR_FLOAT_NAN_OR_INF
                            ),
                            path_cond.clone().implies(fin),
                        ));
                    }
                }
                let (fn_tag, out_sort) = match callee {
                    "f64_to_u32_sat" => (FP_F64_TO_U32_SAT_FN, SmtSort::BitVec(32)),
                    "f64_to_u64_sat" => (FP_F64_TO_U64_SAT_FN, SmtSort::BitVec(64)),
                    _ => (FP_F64_TO_I64_SAT_FN, SmtSort::SignedBitVec(64)),
                };
                Ok((SymTerm::FuncApp(fn_tag.into(), vec![x_fp], out_sort), env1, mem1))
            }
            "pack_bgra8_f32" => {
                check_arity(4)?;
                let mut cur_e = sym_env.to_vec();
                let mut cur_m = mem_curr.clone();
                let mut f_args = Vec::with_capacity(4);
                for a in args {
                    let (raw_v, next_e, next_m) = self.eval_sym_expr_stateful(
                        a,
                        &cur_e,
                        &cur_m,
                        path_cond,
                        Some(SmtSort::Float32),
                        collect_bounds,
                        aux_vcs,
                        depth + 1,
                    )?;
                    cur_e = next_e;
                    cur_m = next_m;
                    f_args.push(coerce_term_to_sort(&raw_v, SmtSort::Float32));
                }
                if collect_bounds {
                    let mut ok = SymFormula::True;
                    for fa in &f_args {
                        ok = ok.and(fp_is_finite_formula(fa.clone()));
                    }
                    aux_vcs.push((
                        format!(
                            "{}: pack_bgra8_f32 channel arguments must be finite",
                            crate::error::ERR_FLOAT_NAN_OR_INF
                        ),
                        path_cond.clone().implies(ok),
                    ));
                }
                Ok((
                    SymTerm::FuncApp(
                        "__axiom_pack_bgra8_f32".into(),
                        f_args,
                        SmtSort::BitVec(32),
                    ),
                    cur_e,
                    cur_m,
                ))
            }
            "slice_load_f32" | "slice_load_f64" => {
                check_arity(2)?;
                let fp_sort = if callee == "slice_load_f32" {
                    SmtSort::Float32
                } else {
                    SmtSort::Float64
                };
                let (raw_idx, env1, mem1) = self.eval_sym_expr_stateful(
                    &args[0],
                    sym_env,
                    mem_curr,
                    path_cond,
                    Some(SmtSort::BitVec(64)),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let (raw_len, env2, mem2) = self.eval_sym_expr_stateful(
                    &args[1],
                    &env1,
                    &mem1,
                    path_cond,
                    Some(SmtSort::BitVec(64)),
                    collect_bounds,
                    aux_vcs,
                    depth + 1,
                )?;
                let idx_bv = coerce_term_to_sort(&raw_idx, SmtSort::BitVec(64));
                let len_bv = coerce_term_to_sort(&raw_len, SmtSort::BitVec(64));
                if collect_bounds {
                    let bound_ok = SymFormula::Lt(
                        SymTerm::FuncApp(
                            "__bv64_unsigned".into(),
                            vec![idx_bv.clone()],
                            SmtSort::BitVec(64),
                        ),
                        SymTerm::FuncApp(
                            "__bv64_unsigned".into(),
                            vec![len_bv.clone()],
                            SmtSort::BitVec(64),
                        ),
                    );
                    aux_vcs.push((
                        format!(
                            "{}: {callee} requires index < len",
                            crate::error::ERR_BUFFER_OUT_OF_BOUNDS
                        ),
                        path_cond.clone().implies(bound_ok),
                    ));
                }
                Ok((
                    SymTerm::FuncApp(
                        format!("__axiom_{callee}"),
                        vec![idx_bv, len_bv],
                        fp_sort,
                    ),
                    env2,
                    mem2,
                ))
            }
            _ => Err(VcError::UnsupportedExpr {
                expr_kind: format!("Call({callee})"),
                reason: "unrecognized built-in v4.0 intrinsic".into(),
            }),
        }
    }

    fn resolve_sym_var(&self, idx: u32, sym_env: &[SymTerm]) -> Result<SymTerm, VcError> {
        let i = idx as usize;
        let depth = sym_env.len();
        if i < depth {
            Ok(sym_env[depth - 1 - i].clone())
        } else {
            Err(VcError::UnboundVariable {
                name: format!("Var({idx})"),
            })
        }
    }

    pub fn resolve_var(&self, idx: u32, env: &[String]) -> Result<String, VcError> {
        let i = idx as usize;
        let depth = env.len();
        if i < depth {
            Ok(env[depth - 1 - i].clone())
        } else {
            Err(VcError::UnboundVariable {
                name: format!("Var({idx})"),
            })
        }
    }

    pub(crate) fn build_call_struct_return_term(
        &self,
        callee: &str,
        ret_type_name: &str,
        flat_args: &[SymTerm],
    ) -> SymTerm {
        let base_ty = strip_axiom_type_suffix(ret_type_name);
        if let Some(td_fields) = self.type_defs.get(base_ty) {
            let mut field_terms = Vec::with_capacity(td_fields.len());
            for (fname, fty) in td_fields {
                let sub_callee = format!("{callee}__ret__{fname}");
                let base_fty = strip_axiom_type_suffix(fty);
                if self.type_defs.contains_key(base_fty)
                    || parse_vec_param_type(fty).is_some()
                    || is_str_param_type(fty)
                {
                    field_terms.push(self.build_call_struct_return_term(
                        &sub_callee,
                        fty,
                        flat_args,
                    ));
                } else {
                    let (fsort, _) = parse_axiom_type_sort(base_fty, self.prefer_bitvectors);
                    field_terms.push(SymTerm::FuncApp(
                        sub_callee,
                        flat_args.to_vec(),
                        fsort,
                    ));
                }
            }
            SymTerm::FuncApp(
                format!("{STRUCT_TAG_PREFIX}{base_ty}"),
                field_terms,
                self.default_scalar_sort(),
            )
        } else if let Some((_is_mut, elem_ty, arr_sort)) = parse_vec_param_type(ret_type_name) {
            let mut hasher = blake3::Hasher::new();
            hasher.update(callee.as_bytes());
            hasher.update(elem_ty.as_bytes());
            hasher.update(format!("{flat_args:?}").as_bytes());
            let digest_hex = hasher.finalize().to_hex();
            let short_id = &digest_hex.as_str()[..10];
            let arr = SymTerm::FuncApp(
                format!("{callee}__vec_arr"),
                flat_args.to_vec(),
                arr_sort,
            );
            let len = SymTerm::FuncApp(
                format!("{callee}__vec_len"),
                flat_args.to_vec(),
                SmtSort::BitVec(64),
            );
            let cap = SymTerm::FuncApp(
                format!("{callee}__vec_cap"),
                flat_args.to_vec(),
                SmtSort::BitVec(64),
            );
            SymTerm::FuncApp(
                format!("{VEC_TAG_PREFIX}C{short_id}__{elem_ty}"),
                vec![arr, len, cap],
                SmtSort::BitVec(64),
            )
        } else if is_str_param_type(ret_type_name) {
            let bytes = SymTerm::FuncApp(
                format!("{callee}__str_bytes"),
                flat_args.to_vec(),
                SmtSort::ArrayBv(8),
            );
            let len = SymTerm::FuncApp(
                format!("{callee}__str_len"),
                flat_args.to_vec(),
                SmtSort::BitVec(64),
            );
            let valid = SymTerm::FuncApp(
                format!("{callee}__str_valid"),
                flat_args.to_vec(),
                SmtSort::Bool,
            );
            SymTerm::FuncApp(
                format!("{STR_TAG_PREFIX}call_{callee}"),
                vec![bytes, len, valid],
                SmtSort::BitVec(64),
            )
        } else {
            let (rsort, _) = parse_axiom_type_sort(base_ty, self.prefer_bitvectors);
            SymTerm::FuncApp(callee.to_string(), flat_args.to_vec(), rsort)
        }
    }

    pub(crate) fn build_post_sym_env(&self, func: &WireFunc, entry_env: &[SymTerm]) -> Vec<SymTerm> {
        let mut post_env = entry_env.to_vec();
        for (k, p_ty) in func.params.iter().enumerate() {
            if let Some((true, elem_ty, arr_sort)) = parse_slice_param_type(p_ty) {
                if let Some(slot) = post_env.get_mut(k) {
                    if let Ok((_, _, len_term)) = Self::extract_slice_descriptor(slot) {
                        *slot = SymTerm::FuncApp(
                            format!("{SLICE_TAG_PREFIX}{k}__{elem_ty}"),
                            vec![
                                SymTerm::Var(format!("arr__post_{k}"), arr_sort),
                                len_term,
                            ],
                            SmtSort::BitVec(64),
                        );
                    }
                }
            } else if let Some((true, elem_ty, arr_sort)) = parse_vec_param_type(p_ty) {
                if let Some(slot) = post_env.get_mut(k) {
                    *slot = SymTerm::FuncApp(
                        format!("{VEC_TAG_PREFIX}{k}__{elem_ty}"),
                        vec![
                            SymTerm::Var(format!("vec_arr__post_{k}"), arr_sort),
                            SymTerm::Var(format!("vec_len__post_{k}"), SmtSort::BitVec(64)),
                            SymTerm::Var(format!("vec_cap__post_{k}"), SmtSort::BitVec(64)),
                        ],
                        SmtSort::BitVec(64),
                    );
                }
            }
        }
        post_env
    }

    pub(crate) fn slice_length_bounds_formula(declarations: &[(String, SmtSort)]) -> SymFormula {
        let mut f = SymFormula::True;
        let decl_set: BTreeSet<&str> = declarations.iter().map(|(n, _)| n.as_str()).collect();
        for (name, sort) in declarations {
            if name.starts_with("len__param_") && *sort == SmtSort::BitVec(64) {
                f = f.and(SymFormula::Le(
                    SymTerm::Var(name.clone(), SmtSort::BitVec(64)),
                    SymTerm::ConstBv(MAX_SLICE_ELEMENTS, 64),
                ));
            } else if let Some(idx_suffix) = name.strip_prefix("vec_len__param_") {
                if *sort == SmtSort::BitVec(64) {
                    let cap_name = format!("vec_cap__param_{idx_suffix}");
                    if decl_set.contains(cap_name.as_str()) {
                        f = f
                            .and(SymFormula::Le(
                                SymTerm::FuncApp(
                                    "__bv64_unsigned".into(),
                                    vec![SymTerm::Var(name.clone(), SmtSort::BitVec(64))],
                                    SmtSort::BitVec(64),
                                ),
                                SymTerm::Var(cap_name.clone(), SmtSort::BitVec(64)),
                            ))
                            .and(SymFormula::Le(
                                SymTerm::FuncApp(
                                    "__bv64_unsigned".into(),
                                    vec![SymTerm::Var(cap_name, SmtSort::BitVec(64))],
                                    SmtSort::BitVec(64),
                                ),
                                SymTerm::ConstBv(MAX_VEC_ELEMENTS, 64),
                            ));
                    }
                }
            } else if name.starts_with("str_len__param_") && *sort == SmtSort::BitVec(64) {
                f = f.and(SymFormula::Le(
                    SymTerm::FuncApp(
                        "__bv64_unsigned".into(),
                        vec![SymTerm::Var(name.clone(), SmtSort::BitVec(64))],
                        SmtSort::BitVec(64),
                    ),
                    SymTerm::ConstBv(MAX_STR_BYTES, 64),
                ));
            } else if name.starts_with("str_valid__param_") && *sort == SmtSort::Bool {
                f = f.and(SymFormula::Eq(
                    SymTerm::Var(name.clone(), SmtSort::Bool),
                    SymTerm::ConstBool(true),
                ));
            }
        }
        f
    }

    pub(crate) fn build_func_declarations(
        &self,
        func: &WireFunc,
    ) -> (SmtLogic, Vec<(String, SmtSort)>, Vec<SymTerm>, SmtSort) {
        let depth = func.params.len();
        let mut declarations = Vec::with_capacity(depth * 3);
        let mut sym_env = Vec::with_capacity(depth);
        let uses_linear_mem = self.func_uses_linear_mem_in_ctx(func);
        let uses_slices = func_uses_v50_slices(func);
        let uses_v70 = func_uses_v70_collections(func);
        let ensures_uses_slices = func.ensures.iter().any(expr_uses_v50_slices);
        let ensures_uses_v70 = func.ensures.iter().any(expr_uses_v70_collections);
        let mut uses_bv = self.prefer_bitvectors
            || uses_linear_mem
            || uses_slices
            || uses_v70
            || func.requires.iter().any(expr_uses_bv_ops)
            || func.ensures.iter().any(expr_uses_bv_ops)
            || expr_uses_bv_ops(&func.body);

        for p_ty in &func.params {
            let base = strip_axiom_type_suffix(p_ty);
            if parse_slice_param_type(base).is_some()
                || parse_vec_param_type(p_ty).is_some()
                || is_str_param_type(p_ty)
                || is_cap_param_type(p_ty)
            {
                uses_bv = true;
            } else if let Some(td_fields) = self.type_defs.get(base) {
                if td_fields.iter().any(|(_, fty)| {
                    parse_axiom_type_sort(fty, self.prefer_bitvectors).1
                }) {
                    uses_bv = true;
                }
            } else {
                let (_, req_bv) = parse_axiom_type_sort(base, self.prefer_bitvectors);
                if req_bv {
                    uses_bv = true;
                }
            }
        }
        let base_ret = strip_axiom_type_suffix(&func.ret_type);
        if let Some(td_fields) = self.type_defs.get(base_ret) {
            if td_fields
                .iter()
                .any(|(_, fty)| parse_axiom_type_sort(fty, self.prefer_bitvectors).1)
            {
                uses_bv = true;
            }
        } else {
            let (_, ret_req_bv) = parse_axiom_type_sort(base_ret, self.prefer_bitvectors);
            if ret_req_bv {
                uses_bv = true;
            }
        }

        for (i, p_ty) in func.params.iter().enumerate() {
            if let Some((is_mut, elem_ty, arr_sort)) = parse_slice_param_type(p_ty) {
                let arr_name = format!("arr__param_{i}");
                let len_name = format!("len__param_{i}");
                declarations.push((arr_name.clone(), arr_sort));
                declarations.push((len_name.clone(), SmtSort::BitVec(64)));
                if is_mut && ensures_uses_slices {
                    declarations.push((format!("arr__post_{i}"), arr_sort));
                }
                sym_env.push(SymTerm::FuncApp(
                    format!("{SLICE_TAG_PREFIX}{i}__{elem_ty}"),
                    vec![
                        SymTerm::Var(arr_name, arr_sort),
                        SymTerm::Var(len_name, SmtSort::BitVec(64)),
                    ],
                    SmtSort::BitVec(64),
                ));
            } else if let Some((is_mut, elem_ty, arr_sort)) = parse_vec_param_type(p_ty) {
                let arr_name = format!("vec_arr__param_{i}");
                let len_name = format!("vec_len__param_{i}");
                let cap_name = format!("vec_cap__param_{i}");
                declarations.push((arr_name.clone(), arr_sort));
                declarations.push((len_name.clone(), SmtSort::BitVec(64)));
                declarations.push((cap_name.clone(), SmtSort::BitVec(64)));
                if is_mut && (ensures_uses_v70 || ensures_uses_slices) {
                    declarations.push((format!("vec_arr__post_{i}"), arr_sort));
                    declarations.push((format!("vec_len__post_{i}"), SmtSort::BitVec(64)));
                    declarations.push((format!("vec_cap__post_{i}"), SmtSort::BitVec(64)));
                }
                sym_env.push(SymTerm::FuncApp(
                    format!("{VEC_TAG_PREFIX}{i}__{elem_ty}"),
                    vec![
                        SymTerm::Var(arr_name, arr_sort),
                        SymTerm::Var(len_name, SmtSort::BitVec(64)),
                        SymTerm::Var(cap_name, SmtSort::BitVec(64)),
                    ],
                    SmtSort::BitVec(64),
                ));
            } else if is_str_param_type(p_ty) {
                let bytes_name = format!("str_bytes__param_{i}");
                let len_name = format!("str_len__param_{i}");
                let valid_name = format!("str_valid__param_{i}");
                declarations.push((bytes_name.clone(), SmtSort::ArrayBv(8)));
                declarations.push((len_name.clone(), SmtSort::BitVec(64)));
                declarations.push((valid_name.clone(), SmtSort::Bool));
                sym_env.push(SymTerm::FuncApp(
                    format!("{STR_TAG_PREFIX}{i}"),
                    vec![
                        SymTerm::Var(bytes_name, SmtSort::ArrayBv(8)),
                        SymTerm::Var(len_name, SmtSort::BitVec(64)),
                        SymTerm::Var(valid_name, SmtSort::Bool),
                    ],
                    SmtSort::BitVec(64),
                ));
            } else if is_cap_param_type(p_ty) {
                let cap_name = format!("cap__param_{i}");
                declarations.push((cap_name.clone(), SmtSort::BitVec(64)));
                sym_env.push(SymTerm::Var(cap_name, SmtSort::BitVec(64)));
            } else {
                let name = format!("v_{}", i + 1);
                let param_term =
                    self.build_var_term_for_type(&name, p_ty, uses_bv, &mut declarations, true);
                sym_env.push(param_term);
            }
        }

        if uses_linear_mem {
            declarations.push(("__mem_0".to_string(), SmtSort::ArrayBv64));
            if func
                .ensures
                .iter()
                .any(|e| self.expr_uses_linear_mem_in_ctx(e))
            {
                declarations.push(("__mem_post".to_string(), SmtSort::ArrayBv64));
            }
        }

        let (ret_sort, _) = parse_axiom_type_sort(base_ret, uses_bv);
        let has_array_decl = declarations.iter().any(|(_, s)| s.is_array_sort());
        let uses_float = declarations
            .iter()
            .any(|(_, s)| s.is_float() || s.is_float_array())
            || ret_sort.is_float()
            || func.requires.iter().any(expr_uses_float_ops)
            || func.ensures.iter().any(expr_uses_float_ops)
            || (!crate::is_extern_import_func(func) && expr_uses_float_ops(&func.body));
        let logic = if uses_float {
            SmtLogic::All
        } else if uses_linear_mem || has_array_decl {
            SmtLogic::QfAufbv
        } else if uses_bv {
            SmtLogic::QfBv
        } else {
            SmtLogic::QfLia
        };

        (logic, declarations, sym_env, ret_sort)
    }
}

fn term_has_float_ops(t: &SymTerm) -> bool {
    match t {
        SymTerm::Var(_, s) => s.is_float() || s.is_float_array(),
        SymTerm::Add(l, r)
        | SymTerm::Sub(l, r)
        | SymTerm::Mul(l, r)
        | SymTerm::Div(l, r)
        | SymTerm::Mod(l, r)
        | SymTerm::BitAnd(l, r)
        | SymTerm::BitOr(l, r)
        | SymTerm::BitXor(l, r)
        | SymTerm::Shl(l, r)
        | SymTerm::Shr(l, r) => term_has_float_ops(l) || term_has_float_ops(r),
        SymTerm::Neg(e) | SymTerm::BitNot(e) => term_has_float_ops(e),
        SymTerm::Ite(c, t1, t2) => {
            formula_has_float_ops(c) || term_has_float_ops(t1) || term_has_float_ops(t2)
        }
        SymTerm::FuncApp(name, args, ret_s) => {
            ret_s.is_float()
                || name == FP_IS_NAN_FN
                || name == FP_IS_INF_FN
                || is_fp_const_func_name(name)
                || is_fp_builtin_func_name(name)
                || args.iter().any(term_has_float_ops)
        }
        _ => false,
    }
}

pub(crate) fn formula_has_float_ops(f: &SymFormula) -> bool {
    match f {
        SymFormula::True | SymFormula::False => false,
        SymFormula::Eq(l, r)
        | SymFormula::Neq(l, r)
        | SymFormula::Lt(l, r)
        | SymFormula::Le(l, r)
        | SymFormula::Gt(l, r)
        | SymFormula::Ge(l, r) => term_has_float_ops(l) || term_has_float_ops(r),
        SymFormula::Not(inner) => formula_has_float_ops(inner),
        SymFormula::And(cs) | SymFormula::Or(cs) => cs.iter().any(formula_has_float_ops),
        SymFormula::Implies(p, q) => formula_has_float_ops(p) || formula_has_float_ops(q),
    }
}

fn term_has_array_ops(t: &SymTerm) -> bool {
    match t {
        SymTerm::Var(_, s) if s.is_array_sort() => true,
        SymTerm::Add(l, r)
        | SymTerm::Sub(l, r)
        | SymTerm::Mul(l, r)
        | SymTerm::Div(l, r)
        | SymTerm::Mod(l, r)
        | SymTerm::BitAnd(l, r)
        | SymTerm::BitOr(l, r)
        | SymTerm::BitXor(l, r)
        | SymTerm::Shl(l, r)
        | SymTerm::Shr(l, r) => term_has_array_ops(l) || term_has_array_ops(r),
        SymTerm::Neg(e) | SymTerm::BitNot(e) => term_has_array_ops(e),
        SymTerm::Ite(c, t1, t2) => {
            formula_has_array_ops(c) || term_has_array_ops(t1) || term_has_array_ops(t2)
        }
        SymTerm::FuncApp(name, args, ret_s) => {
            name == "__smt_select"
                || name == "__smt_store"
                || ret_s.is_array_sort()
                || args.iter().any(term_has_array_ops)
        }
        _ => false,
    }
}

fn formula_has_array_ops(f: &SymFormula) -> bool {
    match f {
        SymFormula::True | SymFormula::False => false,
        SymFormula::Eq(l, r)
        | SymFormula::Neq(l, r)
        | SymFormula::Lt(l, r)
        | SymFormula::Le(l, r)
        | SymFormula::Gt(l, r)
        | SymFormula::Ge(l, r) => term_has_array_ops(l) || term_has_array_ops(r),
        SymFormula::Not(inner) => formula_has_array_ops(inner),
        SymFormula::And(cs) | SymFormula::Or(cs) => cs.iter().any(formula_has_array_ops),
        SymFormula::Implies(p, q) => formula_has_array_ops(p) || formula_has_array_ops(q),
    }
}

fn resolve_vc_logic(base_logic: SmtLogic, has_uf: bool, vc_formula: &SymFormula) -> SmtLogic {
    if base_logic == SmtLogic::All || formula_has_float_ops(vc_formula) {
        SmtLogic::All
    } else if base_logic == SmtLogic::QfAufbv || formula_has_array_ops(vc_formula) {
        SmtLogic::QfAufbv
    } else if has_uf {
        if base_logic.is_bv() {
            SmtLogic::QfUfbv
        } else {
            SmtLogic::All
        }
    } else if base_logic == SmtLogic::QfLia && formula_has_nonlinear_int(vc_formula) {
        SmtLogic::QfNia
    } else {
        base_logic
    }
}

fn collect_havoc_vars_in_term(t: &SymTerm, out: &mut BTreeMap<String, SmtSort>) {
    match t {
        SymTerm::Var(name, sort)
            if name.starts_with("__call_arr_")
                || name.starts_with("__call_mem_")
                || name.starts_with("__v70_sym_") =>
        {
            out.entry(name.clone()).or_insert(*sort);
        }
        SymTerm::Add(l, r)
        | SymTerm::Sub(l, r)
        | SymTerm::Mul(l, r)
        | SymTerm::Div(l, r)
        | SymTerm::Mod(l, r)
        | SymTerm::BitAnd(l, r)
        | SymTerm::BitOr(l, r)
        | SymTerm::BitXor(l, r)
        | SymTerm::Shl(l, r)
        | SymTerm::Shr(l, r) => {
            collect_havoc_vars_in_term(l, out);
            collect_havoc_vars_in_term(r, out);
        }
        SymTerm::Neg(e) | SymTerm::BitNot(e) => collect_havoc_vars_in_term(e, out),
        SymTerm::Ite(c, t1, t2) => {
            collect_havoc_vars_in_formula(c, out);
            collect_havoc_vars_in_term(t1, out);
            collect_havoc_vars_in_term(t2, out);
        }
        SymTerm::FuncApp(_, args, _) => {
            for a in args {
                collect_havoc_vars_in_term(a, out);
            }
        }
        _ => {}
    }
}

fn collect_havoc_vars_in_formula(f: &SymFormula, out: &mut BTreeMap<String, SmtSort>) {
    match f {
        SymFormula::True | SymFormula::False => {}
        SymFormula::Eq(l, r)
        | SymFormula::Neq(l, r)
        | SymFormula::Lt(l, r)
        | SymFormula::Le(l, r)
        | SymFormula::Gt(l, r)
        | SymFormula::Ge(l, r) => {
            collect_havoc_vars_in_term(l, out);
            collect_havoc_vars_in_term(r, out);
        }
        SymFormula::Not(inner) => collect_havoc_vars_in_formula(inner, out),
        SymFormula::And(cs) | SymFormula::Or(cs) => {
            for c in cs {
                collect_havoc_vars_in_formula(c, out);
            }
        }
        SymFormula::Implies(p, q) => {
            collect_havoc_vars_in_formula(p, out);
            collect_havoc_vars_in_formula(q, out);
        }
    }
}

fn prune_unused_mem_post(
    decls: &[(String, SmtSort)],
    vc_formula: &SymFormula,
) -> Vec<(String, SmtSort)> {
    let mut out: Vec<(String, SmtSort)> = decls
        .iter()
        .filter(|(n, _)| {
            if n == "__mem_post"
                || n.starts_with("arr__post_")
                || n.starts_with("vec_arr__post_")
                || n.starts_with("vec_len__post_")
                || n.starts_with("vec_cap__post_")
            {
                let mut single = BTreeSet::new();
                single.insert(n.clone());
                DijkstraWpEngine::formula_mentions_any_var(vc_formula, &single)
            } else {
                true
            }
        })
        .cloned()
        .collect();
    let mut havoc_vars = BTreeMap::new();
    collect_havoc_vars_in_formula(vc_formula, &mut havoc_vars);
    for (hname, hsort) in havoc_vars {
        if !out.iter().any(|(n, _)| *n == hname) {
            out.push((hname, hsort));
        }
    }
    out
}

fn formula_has_nonlinear_int(f: &SymFormula) -> bool {
    match f {
        SymFormula::True | SymFormula::False => false,
        SymFormula::Eq(l, r)
        | SymFormula::Neq(l, r)
        | SymFormula::Lt(l, r)
        | SymFormula::Le(l, r)
        | SymFormula::Gt(l, r)
        | SymFormula::Ge(l, r) => term_has_nonlinear_int(l) || term_has_nonlinear_int(r),
        SymFormula::Not(inner) => formula_has_nonlinear_int(inner),
        SymFormula::And(cs) | SymFormula::Or(cs) => cs.iter().any(formula_has_nonlinear_int),
        SymFormula::Implies(p, q) => formula_has_nonlinear_int(p) || formula_has_nonlinear_int(q),
    }
}

fn term_has_nonlinear_int(t: &SymTerm) -> bool {
    match t {
        SymTerm::Mul(l, r) => {
            (!matches!(**l, SymTerm::ConstInt(_) | SymTerm::ConstBv(_, _))
                && !matches!(**r, SymTerm::ConstInt(_) | SymTerm::ConstBv(_, _)))
                || term_has_nonlinear_int(l)
                || term_has_nonlinear_int(r)
        }
        SymTerm::Div(l, r) | SymTerm::Mod(l, r) => {
            !matches!(**r, SymTerm::ConstInt(_) | SymTerm::ConstBv(_, _))
                || term_has_nonlinear_int(l)
                || term_has_nonlinear_int(r)
        }
        SymTerm::Add(l, r)
        | SymTerm::Sub(l, r)
        | SymTerm::BitAnd(l, r)
        | SymTerm::BitOr(l, r)
        | SymTerm::BitXor(l, r)
        | SymTerm::Shl(l, r)
        | SymTerm::Shr(l, r) => term_has_nonlinear_int(l) || term_has_nonlinear_int(r),
        SymTerm::Neg(e) | SymTerm::BitNot(e) => term_has_nonlinear_int(e),
        SymTerm::Ite(c, t1, t2) => {
            formula_has_nonlinear_int(c) || term_has_nonlinear_int(t1) || term_has_nonlinear_int(t2)
        }
        SymTerm::FuncApp(_, args, _) => args.iter().any(term_has_nonlinear_int),
        _ => false,
    }
}

fn is_smt_builtin_func_app(name: &str) -> bool {
    matches!(
        name,
        "__smt_select"
            | "__smt_store"
            | "__bv64_unsigned"
            | "#x0000000000010000"
            | BV_ZEXT_32_TO_64_FN
            | BV_SEXT_32_TO_64_FN
            | BV_TRUNC_64_TO_32_FN
            | BV_REINTERP_64_FN
            | BV_ZEXT_8_TO_64_FN
            | BV_TRUNC_64_TO_8_FN
            | FP_IS_NAN_FN
            | FP_IS_INF_FN
            | SMT_SSA_EQ_FN
    ) || is_fp_const_func_name(name)
        || is_fp_builtin_func_name(name)
}

fn collect_term_uf_decls(
    t: &SymTerm,
    out: &mut BTreeMap<String, (Vec<SmtSort>, SmtSort)>,
    default_sort: SmtSort,
) {
    match t {
        SymTerm::FuncApp(name, args, ret_sort) => {
            for a in args {
                collect_term_uf_decls(a, out, default_sort);
            }
            if !is_smt_builtin_func_app(name) {
                out.entry(name.clone()).or_insert_with(|| {
                    let arg_sorts = args
                        .iter()
                        .map(|a| infer_term_sort(a).unwrap_or(default_sort))
                        .collect();
                    (arg_sorts, *ret_sort)
                });
            }
        }
        SymTerm::Add(l, r)
        | SymTerm::Sub(l, r)
        | SymTerm::Mul(l, r)
        | SymTerm::Div(l, r)
        | SymTerm::Mod(l, r)
        | SymTerm::BitAnd(l, r)
        | SymTerm::BitOr(l, r)
        | SymTerm::BitXor(l, r)
        | SymTerm::Shl(l, r)
        | SymTerm::Shr(l, r) => {
            collect_term_uf_decls(l, out, default_sort);
            collect_term_uf_decls(r, out, default_sort);
        }
        SymTerm::Neg(e) | SymTerm::BitNot(e) => collect_term_uf_decls(e, out, default_sort),
        SymTerm::Ite(c, t1, t2) => {
            collect_formula_uf_decls_into(c, out, default_sort);
            collect_term_uf_decls(t1, out, default_sort);
            collect_term_uf_decls(t2, out, default_sort);
        }
        _ => {}
    }
}

fn collect_formula_uf_decls_into(
    f: &SymFormula,
    out: &mut BTreeMap<String, (Vec<SmtSort>, SmtSort)>,
    default_sort: SmtSort,
) {
    match f {
        SymFormula::True | SymFormula::False => {}
        SymFormula::Eq(l, r)
        | SymFormula::Neq(l, r)
        | SymFormula::Lt(l, r)
        | SymFormula::Le(l, r)
        | SymFormula::Gt(l, r)
        | SymFormula::Ge(l, r) => {
            collect_term_uf_decls(l, out, default_sort);
            collect_term_uf_decls(r, out, default_sort);
        }
        SymFormula::Not(inner) => collect_formula_uf_decls_into(inner, out, default_sort),
        SymFormula::And(cs) | SymFormula::Or(cs) => {
            for c in cs {
                collect_formula_uf_decls_into(c, out, default_sort);
            }
        }
        SymFormula::Implies(p, q) => {
            collect_formula_uf_decls_into(p, out, default_sort);
            collect_formula_uf_decls_into(q, out, default_sort);
        }
    }
}

/// Collects all uninterpreted function declarations (`FuncApp`) referenced inside `f`.
pub fn collect_formula_uf_decls(f: &SymFormula) -> BTreeMap<String, (Vec<SmtSort>, SmtSort)> {
    let mut out = BTreeMap::new();
    collect_formula_uf_decls_into(f, &mut out, SmtSort::SignedBitVec(64));
    out
}

impl DijkstraWpEngine {
    fn has_non_recursive_arm(expr: &WireExpr, target_fn: &str) -> bool {
        match expr {
            WireExpr::Gamma(_, then_b, else_b) => {
                Self::has_non_recursive_arm(then_b, target_fn)
                    || Self::has_non_recursive_arm(else_b, target_fn)
            }
            WireExpr::Call(callee, args) => {
                callee != target_fn
                    && args
                        .iter()
                        .all(|a| Self::has_non_recursive_arm(a, target_fn))
            }
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                Self::has_non_recursive_arm(l, target_fn)
                    && Self::has_non_recursive_arm(r, target_fn)
            }
            WireExpr::Let(v, b) | WireExpr::LetMut(v, b) | WireExpr::AssignMut(_, v, b) => {
                Self::has_non_recursive_arm(v, target_fn)
                    && Self::has_non_recursive_arm(b, target_fn)
            }
            WireExpr::Block(stmts) => {
                for s in stmts {
                    if let WireExpr::Ret(inner) = s {
                        return Self::has_non_recursive_arm(inner, target_fn);
                    }
                    if !Self::has_non_recursive_arm(s, target_fn) {
                        return false;
                    }
                }
                true
            }
            WireExpr::Unary(_, inner)
            | WireExpr::Ret(inner)
            | WireExpr::RegionScope(_, inner)
            | WireExpr::FieldAccess(inner, _) => Self::has_non_recursive_arm(inner, target_fn),
            WireExpr::RegionAlloc(_, _, args)
            | WireExpr::Reuse(_, _, args)
            | WireExpr::DialectOp { args, .. } => args
                .iter()
                .all(|a| Self::has_non_recursive_arm(a, target_fn)),
            _ => true,
        }
    }

    fn well_founded_term_decrease(curr: &SymTerm, next: &SymTerm) -> Option<SymFormula> {
        let sort = infer_term_sort(curr)?;
        let next_c = coerce_term_to_sort(next, sort);
        match sort {
            SmtSort::BitVec(_) => Some(SymFormula::Lt(next_c, curr.clone())),
            SmtSort::SignedBitVec(w) => {
                let zero = SymTerm::ConstBv(0, w);
                Some(
                    SymFormula::Ge(curr.clone(), zero.clone())
                        .and(SymFormula::Ge(next_c.clone(), zero))
                        .and(SymFormula::Lt(next_c, curr.clone())),
                )
            }
            SmtSort::Int => {
                let zero = SymTerm::ConstInt(0);
                Some(
                    SymFormula::Ge(curr.clone(), zero.clone())
                        .and(SymFormula::Ge(next_c.clone(), zero))
                        .and(SymFormula::Lt(next_c, curr.clone())),
                )
            }
            _ => None,
        }
    }

    fn collect_self_call_arg_leaves(
        &self,
        func_name: &str,
        expr: &WireExpr,
        sym_env: &[SymTerm],
        out: &mut Vec<Vec<SymTerm>>,
        depth: usize,
    ) {
        if depth > MAX_VC_DEPTH {
            return;
        }
        match expr {
            WireExpr::Call(callee, args) => {
                for a in args {
                    self.collect_self_call_arg_leaves(func_name, a, sym_env, out, depth + 1);
                }
                if callee == func_name {
                    let mut leaves = Vec::new();
                    for a in args {
                        if let Ok(t) = self.sym_expr_to_term_depth(a, sym_env, None, depth + 1) {
                            Self::flatten_state_leaves(&t, &mut leaves);
                        }
                    }
                    out.push(leaves);
                }
            }
            WireExpr::Gamma(c, t, e) => {
                self.collect_self_call_arg_leaves(func_name, c, sym_env, out, depth + 1);
                self.collect_self_call_arg_leaves(func_name, t, sym_env, out, depth + 1);
                self.collect_self_call_arg_leaves(func_name, e, sym_env, out, depth + 1);
            }
            WireExpr::Let(v, b) | WireExpr::LetMut(v, b) => {
                self.collect_self_call_arg_leaves(func_name, v, sym_env, out, depth + 1);
                if let Ok((vt, mut next)) =
                    self.eval_sym_expr_with_mutations(v, sym_env, None, depth + 1)
                {
                    next.push(vt);
                    self.collect_self_call_arg_leaves(func_name, b, &next, out, depth + 1);
                }
            }
            WireExpr::AssignMut(target, v, b) => {
                self.collect_self_call_arg_leaves(func_name, v, sym_env, out, depth + 1);
                let t_idx = *target as usize;
                if t_idx < sym_env.len() {
                    if let Ok((vt, mut next)) =
                        self.eval_sym_expr_with_mutations(v, sym_env, None, depth + 1)
                    {
                        let pos = next.len() - 1 - t_idx;
                        next[pos] = vt;
                        self.collect_self_call_arg_leaves(func_name, b, &next, out, depth + 1);
                    }
                }
            }
            WireExpr::Block(stmts) => {
                for s in stmts {
                    self.collect_self_call_arg_leaves(func_name, s, sym_env, out, depth + 1);
                }
            }
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                self.collect_self_call_arg_leaves(func_name, l, sym_env, out, depth + 1);
                self.collect_self_call_arg_leaves(func_name, r, sym_env, out, depth + 1);
            }
            WireExpr::Unary(_, inner)
            | WireExpr::Ret(inner)
            | WireExpr::RegionScope(_, inner)
            | WireExpr::FieldAccess(inner, _) => {
                self.collect_self_call_arg_leaves(func_name, inner, sym_env, out, depth + 1);
            }
            WireExpr::RegionAlloc(_, _, args)
            | WireExpr::Reuse(_, _, args)
            | WireExpr::DialectOp { args, .. } => {
                for a in args {
                    self.collect_self_call_arg_leaves(func_name, a, sym_env, out, depth + 1);
                }
            }
            _ => {}
        }
    }

    fn select_self_ranking_leaf(
        &self,
        func_name: &str,
        body: &WireExpr,
        entry_leaves: &[SymTerm],
        sym_env: &[SymTerm],
    ) -> Option<usize> {
        let mut sites = Vec::new();
        self.collect_self_call_arg_leaves(func_name, body, sym_env, &mut sites, 0);
        let mut first_numeric = None;
        for (idx, entry_t) in entry_leaves.iter().enumerate() {
            if matches!(infer_term_sort(entry_t), Some(SmtSort::Bool) | None) {
                continue;
            }
            if first_numeric.is_none() {
                first_numeric = Some(idx);
            }
            let plausible = sites.iter().all(|site_args| {
                site_args.get(idx).is_some_and(|arg_t| {
                    arg_t != entry_t
                        && !matches!(arg_t, SymTerm::Add(l, _) if l.as_ref() == entry_t)
                        && !matches!(arg_t, SymTerm::Add(_, r) if r.as_ref() == entry_t)
                })
            });
            if plausible {
                return Some(idx);
            }
        }
        first_numeric
    }

    fn expr_has_contracted_callee(&self, func_name: &str, expr: &WireExpr) -> bool {
        match expr {
            WireExpr::Call(callee, args) => {
                self.callee_sigs.get(callee).is_some_and(|sig| {
                    if callee == func_name {
                        is_pure_wire_func(sig)
                    } else {
                        !sig.requires.is_empty()
                            || !sig.ensures.is_empty()
                            || sig
                                .params
                                .iter()
                                .any(|p| matches!(strip_axiom_type_suffix(p), "f32" | "f64"))
                            || matches!(strip_axiom_type_suffix(&sig.ret_type), "f32" | "f64")
                    }
                }) || args
                    .iter()
                    .any(|a| self.expr_has_contracted_callee(func_name, a))
            }
            WireExpr::Gamma(c, t, e) => {
                self.expr_has_contracted_callee(func_name, c)
                    || self.expr_has_contracted_callee(func_name, t)
                    || self.expr_has_contracted_callee(func_name, e)
            }
            WireExpr::Let(v, b) | WireExpr::LetMut(v, b) | WireExpr::AssignMut(_, v, b) => {
                self.expr_has_contracted_callee(func_name, v)
                    || self.expr_has_contracted_callee(func_name, b)
            }
            WireExpr::Block(stmts) => stmts
                .iter()
                .any(|s| self.expr_has_contracted_callee(func_name, s)),
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                self.expr_has_contracted_callee(func_name, l)
                    || self.expr_has_contracted_callee(func_name, r)
            }
            WireExpr::Unary(_, inner)
            | WireExpr::Ret(inner)
            | WireExpr::RegionScope(_, inner)
            | WireExpr::FieldAccess(inner, _) => self.expr_has_contracted_callee(func_name, inner),
            WireExpr::RegionAlloc(_, _, args)
            | WireExpr::Reuse(_, _, args)
            | WireExpr::DialectOp { args, .. } => args
                .iter()
                .any(|a| self.expr_has_contracted_callee(func_name, a)),
            _ => false,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_call_contract_obligations(
        &self,
        func_name: &str,
        entry_leaves: &[SymTerm],
        self_rank_leaf: Option<usize>,
        has_self_base_arm: bool,
        expr: &WireExpr,
        path_cond: &SymFormula,
        sym_env: &[SymTerm],
        base_logic: SmtLogic,
        declarations: &[(String, SmtSort)],
        req_vcs: &mut Vec<VerificationCondition>,
        ens_assumptions: &mut SymFormula,
        depth: usize,
    ) -> Result<(), VcError> {
        if depth > MAX_VC_DEPTH {
            return Err(VcError::RecursionDepthExceeded {
                max_depth: MAX_VC_DEPTH,
            });
        }
        match expr {
            WireExpr::Call(callee, args) => {
                let mut cur_env = sym_env.to_vec();
                let mut cur_mem = SymTerm::Var("__mem_0".into(), SmtSort::ArrayBv64);
                let mut dummy_aux = Vec::new();
                let allow_callee = if self.is_builtin_mem_op(callee)
                    || self.is_builtin_v40_pure_op(callee)
                    || self.is_builtin_v50_slice_op(callee)
                {
                    false
                } else if callee == func_name {
                    self.callee_sigs.get(callee).is_some_and(is_pure_wire_func)
                } else {
                    self.callee_sigs.contains_key(callee)
                };
                if allow_callee {
                    if let Some(sig_fn) = self.callee_sigs.get(callee) {
                        if args.len() != sig_fn.params.len() {
                            return Err(VcError::InvalidContract {
                                clause: callee.clone(),
                                reason: format!(
                                    "call to '{}' passed {} argument(s), expected {}",
                                    callee,
                                    args.len(),
                                    sig_fn.params.len()
                                ),
                            });
                        }
                        let mut callee_env = Vec::with_capacity(args.len());
                        let mut flat_arg_terms = Vec::with_capacity(args.len());
                        for (a, p_ty) in args.iter().zip(sig_fn.params.iter()) {
                            self.collect_call_contract_obligations(
                                func_name,
                                entry_leaves,
                                self_rank_leaf,
                                has_self_base_arm,
                                a,
                                path_cond,
                                &cur_env,
                                base_logic,
                                declarations,
                                req_vcs,
                                ens_assumptions,
                                depth + 1,
                            )?;
                            let base_pty = strip_axiom_type_suffix(p_ty);
                            if self.type_defs.contains_key(base_pty)
                                || parse_slice_param_type(base_pty).is_some()
                                || parse_vec_param_type(p_ty).is_some()
                                || is_str_param_type(p_ty)
                            {
                                let (raw_arg, next_e, next_m) = self.eval_sym_expr_stateful(
                                    a,
                                    &cur_env,
                                    &cur_mem,
                                    &SymFormula::True,
                                    None,
                                    false,
                                    &mut dummy_aux,
                                    depth + 1,
                                )?;
                                cur_env = next_e;
                                cur_mem = next_m;
                                Self::flatten_state_leaves(&raw_arg, &mut flat_arg_terms);
                                callee_env.push(raw_arg);
                            } else {
                                let (expected_sort, _) =
                                    parse_axiom_type_sort(base_pty, self.prefer_bitvectors);
                                let (raw_arg, next_e, next_m) = self.eval_sym_expr_stateful(
                                    a,
                                    &cur_env,
                                    &cur_mem,
                                    &SymFormula::True,
                                    Some(expected_sort),
                                    false,
                                    &mut dummy_aux,
                                    depth + 1,
                                )?;
                                cur_env = next_e;
                                cur_mem = next_m;
                                let coerced = coerce_term_to_sort(&raw_arg, expected_sort);
                                flat_arg_terms.push(coerced.clone());
                                callee_env.push(coerced);
                            }
                        }

                        // If self-recursive [pure] call, emit mandatory well-founded ranking decrease VC
                        if callee == func_name {
                            let dec_formula = if !has_self_base_arm {
                                SymFormula::False
                            } else if let Some(r_idx) = self_rank_leaf {
                                match (entry_leaves.get(r_idx), flat_arg_terms.get(r_idx)) {
                                    (Some(curr_t), Some(next_t)) => {
                                        Self::well_founded_term_decrease(curr_t, next_t)
                                            .unwrap_or(SymFormula::False)
                                    }
                                    _ => SymFormula::False,
                                }
                            } else {
                                SymFormula::False
                            };
                            let vc_dec = path_cond.clone().implies(dec_formula);
                            let uf_decls = collect_formula_uf_decls(&vc_dec);
                            let clean_decls = prune_unused_mem_post(declarations, &vc_dec);
                            let logic = resolve_vc_logic(base_logic, !uf_decls.is_empty(), &vc_dec);
                            let smt_script = emit_smtlib2_query(logic, &clean_decls, &vc_dec);
                            let digest = *blake3::hash(smt_script.as_bytes()).as_bytes();
                            let dec_idx = req_vcs.len();
                            req_vcs.push(VerificationCondition {
                                func_name: func_name.to_string(),
                                obligation_name: format!(
                                    "{func_name}_rec_decreases_{dec_idx}"
                                ),
                                clause_index: 0,
                                clause_description: format!(
                                    "well-founded recursion decrease for '{func_name}'"
                                ),
                                logic,
                                declarations: clean_decls,
                                formula: vc_dec,
                                smt_lib2: smt_script,
                                blake3_digest: digest,
                            });
                        }

                        let base_ret = strip_axiom_type_suffix(&sig_fn.ret_type);
                        let (callee_ret_sort, _) =
                            parse_axiom_type_sort(base_ret, self.prefer_bitvectors);
                        for (arg_idx, arg_t) in flat_arg_terms.iter().enumerate() {
                            if infer_term_sort(arg_t).is_some_and(|s| s.is_float()) {
                                let inst_fin = fp_is_finite_formula(arg_t.clone());
                                let vc_formula =
                                    attach_intrinsic_uf_axioms(path_cond.clone().implies(inst_fin));
                                let uf_decls = collect_formula_uf_decls(&vc_formula);
                                let clean_decls = prune_unused_mem_post(declarations, &vc_formula);
                                let logic = resolve_vc_logic(
                                    base_logic,
                                    !uf_decls.is_empty(),
                                    &vc_formula,
                                );
                                let smt_script =
                                    emit_smtlib2_query(logic, &clean_decls, &vc_formula);
                                let digest = *blake3::hash(smt_script.as_bytes()).as_bytes();
                                let ob_idx = req_vcs.len();
                                req_vcs.push(VerificationCondition {
                                    func_name: func_name.to_string(),
                                    obligation_name: format!(
                                        "{func_name}_call_{callee}_{}_arg_{arg_idx}_{ob_idx}",
                                        crate::error::ERR_FLOAT_NAN_OR_INF
                                    ),
                                    clause_index: arg_idx,
                                    clause_description: format!(
                                        "{}: argument #{arg_idx} passed to '{callee}' must be finite",
                                        crate::error::ERR_FLOAT_NAN_OR_INF
                                    ),
                                    logic,
                                    declarations: clean_decls,
                                    formula: vc_formula,
                                    smt_lib2: smt_script,
                                    blake3_digest: digest,
                                });
                            }
                        }

                        let mut callee_post_env = callee_env.clone();
                        let callee_is_pure = is_pure_wire_func(sig_fn);
                        for (j, p_ty) in sig_fn.params.iter().enumerate() {
                            let base_pty = strip_axiom_type_suffix(p_ty);
                            if !callee_is_pure {
                                if let Some((true, _elem_ty, arr_sort)) =
                                    parse_slice_param_type(base_pty)
                                {
                                    callee_post_env[j] = Self::havoc_slice_term_for_call(
                                        callee,
                                        &callee_env[j],
                                        arr_sort,
                                        &flat_arg_terms,
                                    )?;
                                }
                            }
                            if let Some((true, _elem_ty, arr_sort)) = parse_vec_param_type(p_ty) {
                                let may_resize = self.callee_may_resize_vec(sig_fn);
                                callee_post_env[j] = Self::havoc_vec_term_for_call(
                                    callee,
                                    &callee_env[j],
                                    arr_sort,
                                    may_resize,
                                    &flat_arg_terms,
                                )?;
                            }
                        }

                        let is_composite_ret = self.type_defs.contains_key(base_ret)
                            || parse_vec_param_type(&sig_fn.ret_type).is_some()
                            || is_str_param_type(&sig_fn.ret_type);
                        let call_term = if is_composite_ret {
                            self.build_call_struct_return_term(
                                callee,
                                &sig_fn.ret_type,
                                &flat_arg_terms,
                            )
                        } else {
                            SymTerm::FuncApp(callee.clone(), flat_arg_terms, callee_ret_sort)
                        };

                        let mut callee_engine = Self::new(self.prefer_bitvectors);
                        callee_engine.callee_sigs = self.callee_sigs.clone();
                        callee_engine.type_defs = self.type_defs.clone();
                        if is_composite_ret {
                            let mut dummy = Vec::new();
                            callee_engine.ret_struct_term = Some(
                                callee_engine.build_var_term_for_type(
                                    "ret",
                                    &sig_fn.ret_type,
                                    self.prefer_bitvectors,
                                    &mut dummy,
                                    false,
                                ),
                            );
                            callee_engine.ret_struct_type = Some(sig_fn.ret_type.clone());
                        }

                        for (req_idx, req_expr) in sig_fn.requires.iter().enumerate() {
                            let inst_req =
                                callee_engine.sym_expr_to_formula(req_expr, &callee_env, None)?;
                            let vc_formula =
                                attach_intrinsic_uf_axioms(path_cond.clone().implies(inst_req));
                            let uf_decls = collect_formula_uf_decls(&vc_formula);
                            let clean_decls = prune_unused_mem_post(declarations, &vc_formula);
                            let logic =
                                resolve_vc_logic(base_logic, !uf_decls.is_empty(), &vc_formula);
                            let smt_script = emit_smtlib2_query(logic, &clean_decls, &vc_formula);
                            let digest = *blake3::hash(smt_script.as_bytes()).as_bytes();
                            let ob_idx = req_vcs.len();
                            req_vcs.push(VerificationCondition {
                                func_name: func_name.to_string(),
                                obligation_name: format!(
                                    "{func_name}_call_{callee}_req_{req_idx}_{ob_idx}"
                                ),
                                clause_index: req_idx,
                                clause_description: format!(
                                    "imported precondition #{req_idx} of '{callee}'"
                                ),
                                logic,
                                declarations: clean_decls,
                                formula: vc_formula,
                                smt_lib2: smt_script,
                                blake3_digest: digest,
                            });
                        }

                        if has_self_base_arm || callee != func_name {
                            if let Some(fin_post) =
                                callee_engine.build_ret_finite_postcondition(callee_ret_sort)
                            {
                                let inst_fin = callee_engine.substitute_ret_in_post(
                                    &fin_post,
                                    &call_term,
                                    callee_ret_sort,
                                )?;
                                let guarded_fin = path_cond.clone().implies(inst_fin);
                                let prev = std::mem::replace(ens_assumptions, SymFormula::True);
                                *ens_assumptions = prev.and(guarded_fin);
                            }
                            for ens_expr in &sig_fn.ensures {
                                if !callee_is_pure && self.expr_uses_linear_mem_in_ctx(ens_expr) {
                                    continue;
                                }
                                let inst_ens_raw = callee_engine.sym_expr_to_formula(
                                    ens_expr,
                                    &callee_post_env,
                                    Some(callee_ret_sort),
                                )?;
                                let inst_ens = callee_engine.substitute_ret_in_post(
                                    &inst_ens_raw,
                                    &call_term,
                                    callee_ret_sort,
                                )?;
                                let guarded = path_cond.clone().implies(inst_ens);
                                let prev = std::mem::replace(ens_assumptions, SymFormula::True);
                                *ens_assumptions = prev.and(guarded);
                            }
                        }
                    }
                } else {
                    for a in args {
                        self.collect_call_contract_obligations(
                            func_name,
                            entry_leaves,
                            self_rank_leaf,
                            has_self_base_arm,
                            a,
                            path_cond,
                            &cur_env,
                            base_logic,
                            declarations,
                            req_vcs,
                            ens_assumptions,
                            depth + 1,
                        )?;
                        if !Self::expr_contains_theta(a) && !Self::expr_contains_ret(a) {
                            if let Ok((_t, next_e, next_m)) = self.eval_sym_expr_stateful(
                                a,
                                &cur_env,
                                &cur_mem,
                                &SymFormula::True,
                                None,
                                false,
                                &mut dummy_aux,
                                depth + 1,
                            ) {
                                cur_env = next_e;
                                cur_mem = next_m;
                            }
                        }
                    }
                }
                Ok(())
            }
            WireExpr::Gamma(cond, then_b, else_b) => {
                self.collect_call_contract_obligations(
                    func_name,
                    entry_leaves,
                    self_rank_leaf,
                    has_self_base_arm,
                    cond,
                    path_cond,
                    sym_env,
                    base_logic,
                    declarations,
                    req_vcs,
                    ens_assumptions,
                    depth + 1,
                )?;
                let mut dummy_aux = Vec::new();
                let mem_0 = SymTerm::Var("__mem_0".into(), SmtSort::ArrayBv64);
                let (cond_f, env_c, _) = self.eval_sym_formula_stateful(
                    cond,
                    sym_env,
                    &mem_0,
                    &SymFormula::True,
                    None,
                    false,
                    &mut dummy_aux,
                    depth + 1,
                )?;
                let then_path = path_cond.clone().and(cond_f.clone());
                let else_path = path_cond.clone().and(SymFormula::Not(Box::new(cond_f)));
                self.collect_call_contract_obligations(
                    func_name,
                    entry_leaves,
                    self_rank_leaf,
                    has_self_base_arm,
                    then_b,
                    &then_path,
                    &env_c,
                    base_logic,
                    declarations,
                    req_vcs,
                    ens_assumptions,
                    depth + 1,
                )?;
                self.collect_call_contract_obligations(
                    func_name,
                    entry_leaves,
                    self_rank_leaf,
                    has_self_base_arm,
                    else_b,
                    &else_path,
                    &env_c,
                    base_logic,
                    declarations,
                    req_vcs,
                    ens_assumptions,
                    depth + 1,
                )
            }
            WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
                self.collect_call_contract_obligations(
                    func_name,
                    entry_leaves,
                    self_rank_leaf,
                    has_self_base_arm,
                    val,
                    path_cond,
                    sym_env,
                    base_logic,
                    declarations,
                    req_vcs,
                    ens_assumptions,
                    depth + 1,
                )?;
                let mut dummy_aux = Vec::new();
                let mem_0 = SymTerm::Var("__mem_0".into(), SmtSort::ArrayBv64);
                let (vt, mut next_env) = if !Self::expr_contains_theta(val)
                    && !Self::expr_contains_ret(val)
                {
                    match self.eval_sym_expr_stateful(
                        val,
                        sym_env,
                        &mem_0,
                        &SymFormula::True,
                        None,
                        false,
                        &mut dummy_aux,
                        depth + 1,
                    ) {
                        Ok((vt, env_after, _)) => (vt, env_after),
                        Err(_) => (
                            SymTerm::Var(
                                format!("__opaque_let_{depth}"),
                                self.default_scalar_sort(),
                            ),
                            sym_env.to_vec(),
                        ),
                    }
                } else {
                    (
                        SymTerm::Var(format!("__opaque_let_{depth}"), self.default_scalar_sort()),
                        sym_env.to_vec(),
                    )
                };
                next_env.push(vt);
                self.collect_call_contract_obligations(
                    func_name,
                    entry_leaves,
                    self_rank_leaf,
                    has_self_base_arm,
                    body,
                    path_cond,
                    &next_env,
                    base_logic,
                    declarations,
                    req_vcs,
                    ens_assumptions,
                    depth + 1,
                )
            }
            WireExpr::AssignMut(target, val, body) => {
                self.collect_call_contract_obligations(
                    func_name,
                    entry_leaves,
                    self_rank_leaf,
                    has_self_base_arm,
                    val,
                    path_cond,
                    sym_env,
                    base_logic,
                    declarations,
                    req_vcs,
                    ens_assumptions,
                    depth + 1,
                )?;
                let t_idx = *target as usize;
                if t_idx >= sym_env.len() {
                    return Err(VcError::UnboundVariable {
                        name: format!("AssignMut({target})"),
                    });
                }
                let mut dummy_aux = Vec::new();
                let mem_0 = SymTerm::Var("__mem_0".into(), SmtSort::ArrayBv64);
                let (vt, mut next_env) = if !Self::expr_contains_theta(val)
                    && !Self::expr_contains_ret(val)
                {
                    match self.eval_sym_expr_stateful(
                        val,
                        sym_env,
                        &mem_0,
                        &SymFormula::True,
                        None,
                        false,
                        &mut dummy_aux,
                        depth + 1,
                    ) {
                        Ok((vt, env_after, _)) => (vt, env_after),
                        Err(_) => (
                            SymTerm::Var(
                                format!("__opaque_mut_{depth}"),
                                self.default_scalar_sort(),
                            ),
                            sym_env.to_vec(),
                        ),
                    }
                } else {
                    (
                        SymTerm::Var(format!("__opaque_mut_{depth}"), self.default_scalar_sort()),
                        sym_env.to_vec(),
                    )
                };
                let pos = next_env.len() - 1 - t_idx;
                next_env[pos] = vt;
                self.collect_call_contract_obligations(
                    func_name,
                    entry_leaves,
                    self_rank_leaf,
                    has_self_base_arm,
                    body,
                    path_cond,
                    &next_env,
                    base_logic,
                    declarations,
                    req_vcs,
                    ens_assumptions,
                    depth + 1,
                )
            }
            WireExpr::Block(stmts) => {
                let mut cur_env = sym_env.to_vec();
                let mut cur_mem = SymTerm::Var("__mem_0".into(), SmtSort::ArrayBv64);
                let mut dummy_aux = Vec::new();
                for s in stmts {
                    self.collect_call_contract_obligations(
                        func_name,
                        entry_leaves,
                        self_rank_leaf,
                        has_self_base_arm,
                        s,
                        path_cond,
                        &cur_env,
                        base_logic,
                        declarations,
                        req_vcs,
                        ens_assumptions,
                        depth + 1,
                    )?;
                    if matches!(s, WireExpr::Ret(_)) {
                        break;
                    }
                    if !Self::expr_contains_theta(s) && !Self::expr_contains_ret(s) {
                        if let Ok((_t, next_e, next_m)) = self.eval_sym_expr_stateful(
                            s,
                            &cur_env,
                            &cur_mem,
                            &SymFormula::True,
                            None,
                            false,
                            &mut dummy_aux,
                            depth + 1,
                        ) {
                            cur_env = next_e;
                            cur_mem = next_m;
                        }
                    }
                }
                Ok(())
            }
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                self.collect_call_contract_obligations(
                    func_name,
                    entry_leaves,
                    self_rank_leaf,
                    has_self_base_arm,
                    l,
                    path_cond,
                    sym_env,
                    base_logic,
                    declarations,
                    req_vcs,
                    ens_assumptions,
                    depth + 1,
                )?;
                self.collect_call_contract_obligations(
                    func_name,
                    entry_leaves,
                    self_rank_leaf,
                    has_self_base_arm,
                    r,
                    path_cond,
                    sym_env,
                    base_logic,
                    declarations,
                    req_vcs,
                    ens_assumptions,
                    depth + 1,
                )
            }
            WireExpr::Unary(_, inner)
            | WireExpr::Ret(inner)
            | WireExpr::RegionScope(_, inner)
            | WireExpr::FieldAccess(inner, _) => self.collect_call_contract_obligations(
                func_name,
                entry_leaves,
                self_rank_leaf,
                has_self_base_arm,
                inner,
                path_cond,
                sym_env,
                base_logic,
                declarations,
                req_vcs,
                ens_assumptions,
                depth + 1,
            ),
            WireExpr::DialectOp {
                dialect, op, args, ..
            } if dialect == "core" && op == "theta" && args.len() >= 2 => {
                let k = args.len() - 2;
                for a in &args[..k] {
                    self.collect_call_contract_obligations(
                        func_name,
                        entry_leaves,
                        self_rank_leaf,
                        has_self_base_arm,
                        a,
                        path_cond,
                        sym_env,
                        base_logic,
                        declarations,
                        req_vcs,
                        ens_assumptions,
                        depth + 1,
                    )?;
                }
                Ok(())
            }
            WireExpr::RegionAlloc(_, _, args)
            | WireExpr::Reuse(_, _, args)
            | WireExpr::DialectOp { args, .. } => {
                for a in args {
                    self.collect_call_contract_obligations(
                        func_name,
                        entry_leaves,
                        self_rank_leaf,
                        has_self_base_arm,
                        a,
                        path_cond,
                        sym_env,
                        base_logic,
                        declarations,
                        req_vcs,
                        ens_assumptions,
                        depth + 1,
                    )?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
    pub(crate) fn build_ret_finite_postcondition(&self, ret_sort: SmtSort) -> Option<SymFormula> {
        if let Some(ref rst) = self.ret_struct_term {
            let mut leaves = Vec::new();
            Self::flatten_state_leaves(rst, &mut leaves);
            let mut conj = SymFormula::True;
            let mut any_fp = false;
            for lf in leaves {
                if infer_term_sort(&lf).is_some_and(|s| s.is_float()) {
                    conj = conj.and(fp_is_finite_formula(lf));
                    any_fp = true;
                }
            }
            if any_fp { Some(conj) } else { None }
        } else if ret_sort.is_float() {
            Some(fp_is_finite_formula(SymTerm::Var("ret".into(), ret_sort)))
        } else {
            None
        }
    }
}

impl VCGen for DijkstraWpEngine {
    fn generate_vcs(&self, func: &WireFunc) -> Result<Vec<VerificationCondition>, VcError> {
        let (base_logic, declarations, sym_env, ret_sort) = self.build_func_declarations(func);
        let uses_bv = base_logic.is_bv()
            || self.prefer_bitvectors
            || func_uses_machine_integers(func)
            || declarations
                .iter()
                .any(|(_, s)| s.is_bv_sort() || s.is_float())
            || ret_sort.is_bv_sort()
            || ret_sort.is_float();
        let mut effective_engine = Self::new(uses_bv);
        effective_engine.callee_sigs = self.callee_sigs.clone();
        effective_engine.type_defs = self.type_defs.clone();
        for (k, p_ty) in func.params.iter().enumerate() {
            if matches!(parse_slice_param_type(p_ty), Some((true, _, _))) {
                effective_engine
                    .slice_post_slots
                    .push((k, format!("arr__post_{k}")));
                effective_engine.mut_slice_param_indices.insert(k);
            }
            if matches!(parse_vec_param_type(p_ty), Some((true, _, _))) {
                effective_engine.vec_post_slots.push((
                    k,
                    format!("vec_arr__post_{k}"),
                    format!("vec_len__post_{k}"),
                    format!("vec_cap__post_{k}"),
                ));
                effective_engine.mut_vec_param_indices.insert(k);
            }
        }
        if is_pure_wire_func(func) {
            effective_engine
                .callee_sigs
                .entry(func.name.clone())
                .or_insert_with(|| func.clone());
        }
        let base_ret = strip_axiom_type_suffix(&func.ret_type);
        if effective_engine.type_defs.contains_key(base_ret)
            || parse_vec_param_type(&func.ret_type).is_some()
            || is_str_param_type(&func.ret_type)
        {
            let mut dummy = Vec::new();
            effective_engine.ret_struct_term = Some(effective_engine.build_var_term_for_type(
                "ret",
                &func.ret_type,
                uses_bv,
                &mut dummy,
                false,
            ));
            effective_engine.ret_struct_type = Some(func.ret_type.clone());
        }

        let mut pre_formula = Self::slice_length_bounds_formula(&declarations);
        for (param_name, param_sort) in &declarations {
            if param_sort.is_float() {
                pre_formula = pre_formula.and(fp_is_finite_formula(SymTerm::Var(
                    param_name.clone(),
                    *param_sort,
                )));
            }
        }
        for req in &func.requires {
            let f = effective_engine.sym_expr_to_formula(req, &sym_env, None)?;
            pre_formula = pre_formula.and(f);
        }

        let post_sym_env = effective_engine.build_post_sym_env(func, &sym_env);

        // External contract stubs (`{ extern_import() }`): validate contract syntax above, skip proving stub body.
        if crate::is_extern_import_func(func) {
            for ens in &func.ensures {
                let _ = effective_engine.sym_expr_to_formula(ens, &post_sym_env, Some(ret_sort))?;
            }
            return Ok(Vec::new());
        }

        let mut vcs = Vec::new();
        let mut call_ens_assumptions = SymFormula::True;
        if effective_engine.expr_has_contracted_callee(&func.name, &func.body) {
            let mut entry_leaves = Vec::new();
            for s in &sym_env {
                Self::flatten_state_leaves(s, &mut entry_leaves);
            }
            let self_rank_leaf = effective_engine.select_self_ranking_leaf(
                &func.name,
                &func.body,
                &entry_leaves,
                &sym_env,
            );
            let has_self_base_arm = Self::has_non_recursive_arm(&func.body, &func.name);
            effective_engine.collect_call_contract_obligations(
                &func.name,
                &entry_leaves,
                self_rank_leaf,
                has_self_base_arm,
                &func.body,
                &pre_formula,
                &sym_env,
                base_logic,
                &declarations,
                &mut vcs,
                &mut call_ens_assumptions,
                0,
            )?;
        }

        let effective_pre = pre_formula.and(call_ens_assumptions);
        let mem_0 = SymTerm::Var("__mem_0".into(), SmtSort::ArrayBv64);

        let mut collected_body_bounds = false;
        if let Some(ret_finite_post) = effective_engine.build_ret_finite_postcondition(ret_sort) {
            let mut ssa_counter = sym_env.len() + 1;
            let mut extra_decls = Vec::new();
            let mut aux_vcs = Vec::new();
            let collect_here = func.ensures.is_empty();
            let wp_finite = effective_engine.compute_wp_typed(
                &func.body,
                &ret_finite_post,
                &ret_finite_post,
                true,
                &sym_env,
                &mem_0,
                &SymFormula::True,
                ret_sort,
                collect_here,
                &mut ssa_counter,
                &mut extra_decls,
                &mut aux_vcs,
                0,
            )?;
            collected_body_bounds = collect_here;
            let mut all_decls = declarations.clone();
            all_decls.extend(extra_decls);
            for (aux_idx, (aux_desc, aux_f)) in aux_vcs.into_iter().enumerate() {
                let aux_vc_formula =
                    attach_intrinsic_uf_axioms(effective_pre.clone().implies(aux_f));
                let aux_uf = collect_formula_uf_decls(&aux_vc_formula);
                let clean_aux_decls = prune_unused_mem_post(&all_decls, &aux_vc_formula);
                let aux_logic = resolve_vc_logic(base_logic, !aux_uf.is_empty(), &aux_vc_formula);
                let aux_script = emit_smtlib2_query(aux_logic, &clean_aux_decls, &aux_vc_formula);
                let aux_digest = *blake3::hash(aux_script.as_bytes()).as_bytes();
                vcs.push(VerificationCondition {
                    func_name: func.name.clone(),
                    obligation_name: format!("{}_{aux_desc}_ret_finite_{aux_idx}", func.name),
                    clause_index: 0,
                    clause_description: aux_desc,
                    logic: aux_logic,
                    declarations: clean_aux_decls,
                    formula: aux_vc_formula,
                    smt_lib2: aux_script,
                    blake3_digest: aux_digest,
                });
            }

            let finite_vc_formula =
                attach_intrinsic_uf_axioms(effective_pre.clone().implies(wp_finite));
            let finite_uf = collect_formula_uf_decls(&finite_vc_formula);
            let clean_finite_decls = prune_unused_mem_post(&all_decls, &finite_vc_formula);
            let finite_logic =
                resolve_vc_logic(base_logic, !finite_uf.is_empty(), &finite_vc_formula);
            let finite_script =
                emit_smtlib2_query(finite_logic, &clean_finite_decls, &finite_vc_formula);
            let finite_digest = *blake3::hash(finite_script.as_bytes()).as_bytes();
            vcs.push(VerificationCondition {
                func_name: func.name.clone(),
                obligation_name: format!(
                    "{}_{}_ret_finite",
                    func.name,
                    crate::error::ERR_FLOAT_NAN_OR_INF
                ),
                clause_index: 0,
                clause_description: format!(
                    "{}: return value must be finite (not NaN or Infinite)",
                    crate::error::ERR_FLOAT_NAN_OR_INF
                ),
                logic: finite_logic,
                declarations: clean_finite_decls,
                formula: finite_vc_formula,
                smt_lib2: finite_script,
                blake3_digest: finite_digest,
            });
        }

        if func.ensures.is_empty() {
            let needs_aux_body_pass = !collected_body_bounds
                && (effective_engine.func_uses_linear_mem_in_ctx(func)
                    || effective_engine.expr_has_body_aux_obligations_in_ctx(&func.body));
            if needs_aux_body_pass {
                let mut ssa_counter = sym_env.len() + 1;
                let mut extra_decls = Vec::new();
                let mut aux_vcs = Vec::new();
                let _ = effective_engine.compute_wp_typed(
                    &func.body,
                    &SymFormula::True,
                    &SymFormula::True,
                    true,
                    &sym_env,
                    &mem_0,
                    &SymFormula::True,
                    ret_sort,
                    true,
                    &mut ssa_counter,
                    &mut extra_decls,
                    &mut aux_vcs,
                    0,
                )?;
                let mut all_decls = declarations.clone();
                all_decls.extend(extra_decls);
                for (aux_idx, (aux_desc, aux_f)) in aux_vcs.into_iter().enumerate() {
                    let aux_vc_formula =
                        attach_intrinsic_uf_axioms(effective_pre.clone().implies(aux_f));
                    let aux_uf = collect_formula_uf_decls(&aux_vc_formula);
                    let clean_decls = prune_unused_mem_post(&all_decls, &aux_vc_formula);
                    let aux_logic =
                        resolve_vc_logic(base_logic, !aux_uf.is_empty(), &aux_vc_formula);
                    let aux_script = emit_smtlib2_query(aux_logic, &clean_decls, &aux_vc_formula);
                    let aux_digest = *blake3::hash(aux_script.as_bytes()).as_bytes();
                    vcs.push(VerificationCondition {
                        func_name: func.name.clone(),
                        obligation_name: format!("{}_{aux_desc}_0_{aux_idx}", func.name),
                        clause_index: 0,
                        clause_description: aux_desc,
                        logic: aux_logic,
                        declarations: clean_decls,
                        formula: aux_vc_formula,
                        smt_lib2: aux_script,
                        blake3_digest: aux_digest,
                    });
                }
            }
            return Ok(vcs);
        }

        for (idx, ens) in func.ensures.iter().enumerate() {
            let post_clause =
                effective_engine.sym_expr_to_formula(ens, &post_sym_env, Some(ret_sort))?;
            let mut ssa_counter = sym_env.len() + 1;
            let mut extra_decls = Vec::new();
            let mut aux_vcs = Vec::new();
            let wp = effective_engine.compute_wp_typed(
                &func.body,
                &post_clause,
                &post_clause,
                true,
                &sym_env,
                &mem_0,
                &SymFormula::True,
                ret_sort,
                idx == 0,
                &mut ssa_counter,
                &mut extra_decls,
                &mut aux_vcs,
                0,
            )?;

            let mut all_decls = declarations.clone();
            all_decls.extend(extra_decls);

            for (aux_idx, (aux_desc, aux_f)) in aux_vcs.into_iter().enumerate() {
                let aux_vc_formula =
                    attach_intrinsic_uf_axioms(effective_pre.clone().implies(aux_f));
                let aux_uf = collect_formula_uf_decls(&aux_vc_formula);
                let clean_aux_decls = prune_unused_mem_post(&all_decls, &aux_vc_formula);
                let aux_logic = resolve_vc_logic(base_logic, !aux_uf.is_empty(), &aux_vc_formula);
                let aux_script = emit_smtlib2_query(aux_logic, &clean_aux_decls, &aux_vc_formula);
                let aux_digest = *blake3::hash(aux_script.as_bytes()).as_bytes();
                vcs.push(VerificationCondition {
                    func_name: func.name.clone(),
                    obligation_name: format!("{}_{aux_desc}_{idx}_{aux_idx}", func.name),
                    clause_index: idx,
                    clause_description: aux_desc,
                    logic: aux_logic,
                    declarations: clean_aux_decls,
                    formula: aux_vc_formula,
                    smt_lib2: aux_script,
                    blake3_digest: aux_digest,
                });
            }

            let vc_formula = attach_intrinsic_uf_axioms(effective_pre.clone().implies(wp));
            let uf_decls = collect_formula_uf_decls(&vc_formula);
            let clean_decls = prune_unused_mem_post(&all_decls, &vc_formula);
            let logic = resolve_vc_logic(base_logic, !uf_decls.is_empty(), &vc_formula);
            let smt_script = emit_smtlib2_query(logic, &clean_decls, &vc_formula);
            let digest = *blake3::hash(smt_script.as_bytes()).as_bytes();

            vcs.push(VerificationCondition {
                func_name: func.name.clone(),
                obligation_name: format!("{}_ensures_{idx}", func.name),
                clause_index: idx,
                clause_description: format!("ensures clause #{idx}"),
                logic,
                declarations: clean_decls,
                formula: vc_formula,
                smt_lib2: smt_script,
                blake3_digest: digest,
            });
        }

        Ok(vcs)
    }
}

/// Computes a single combined verification condition for all `ensures` clauses using exact machine sorts.
pub fn compute_wp(func: &WireFunc) -> Result<VerificationCondition, VcError> {
    let mut engine = DijkstraWpEngine::for_func(func);
    for (k, p_ty) in func.params.iter().enumerate() {
        if matches!(parse_slice_param_type(p_ty), Some((true, _, _))) {
            engine.slice_post_slots.push((k, format!("arr__post_{k}")));
        }
        if matches!(parse_vec_param_type(p_ty), Some((true, _, _))) {
            engine.vec_post_slots.push((
                k,
                format!("vec_arr__post_{k}"),
                format!("vec_len__post_{k}"),
                format!("vec_cap__post_{k}"),
            ));
        }
    }
    let (base_logic, mut declarations, sym_env, ret_sort) = engine.build_func_declarations(func);
    if parse_vec_param_type(&func.ret_type).is_some() || is_str_param_type(&func.ret_type) {
        let mut dummy = Vec::new();
        engine.ret_struct_term = Some(engine.build_var_term_for_type(
            "ret",
            &func.ret_type,
            true,
            &mut dummy,
            false,
        ));
        engine.ret_struct_type = Some(func.ret_type.clone());
    }

    let mut pre_formula = DijkstraWpEngine::slice_length_bounds_formula(&declarations);
    for (param_name, param_sort) in &declarations {
        if param_sort.is_float() {
            pre_formula = pre_formula.and(fp_is_finite_formula(SymTerm::Var(
                param_name.clone(),
                *param_sort,
            )));
        }
    }
    for req in &func.requires {
        let f = engine.sym_expr_to_formula(req, &sym_env, None)?;
        pre_formula = pre_formula.and(f);
    }

    let post_sym_env = engine.build_post_sym_env(func, &sym_env);
    let mut combined_ensures = SymFormula::True;
    if !crate::is_extern_import_func(func) {
        if let Some(fin_post) = engine.build_ret_finite_postcondition(ret_sort) {
            combined_ensures = combined_ensures.and(fin_post);
        }
    }
    for ens in &func.ensures {
        let f = engine.sym_expr_to_formula(ens, &post_sym_env, Some(ret_sort))?;
        combined_ensures = combined_ensures.and(f);
    }

    let mut call_req_vcs = Vec::new();
    let mut call_ens_assumptions = SymFormula::True;
    if !crate::is_extern_import_func(func)
        && engine.expr_has_contracted_callee(&func.name, &func.body)
    {
        let mut entry_leaves = Vec::new();
        for s in &sym_env {
            DijkstraWpEngine::flatten_state_leaves(s, &mut entry_leaves);
        }
        let self_rank_leaf =
            engine.select_self_ranking_leaf(&func.name, &func.body, &entry_leaves, &sym_env);
        let has_self_base_arm = DijkstraWpEngine::has_non_recursive_arm(&func.body, &func.name);
        engine.collect_call_contract_obligations(
            &func.name,
            &entry_leaves,
            self_rank_leaf,
            has_self_base_arm,
            &func.body,
            &SymFormula::True,
            &sym_env,
            base_logic,
            &declarations,
            &mut call_req_vcs,
            &mut call_ens_assumptions,
            0,
        )?;
    }
    let effective_pre = pre_formula.and(call_ens_assumptions);

    let mem_0 = SymTerm::Var("__mem_0".into(), SmtSort::ArrayBv64);
    let mut ssa_counter = sym_env.len() + 1;
    let mut extra_decls = Vec::new();
    let mut aux_vcs = Vec::new();
    let mut wp = engine.compute_wp_typed(
        &func.body,
        &combined_ensures,
        &combined_ensures,
        true,
        &sym_env,
        &mem_0,
        &SymFormula::True,
        ret_sort,
        true,
        &mut ssa_counter,
        &mut extra_decls,
        &mut aux_vcs,
        0,
    )?;
    for req_vc in call_req_vcs {
        wp = wp.and(req_vc.formula);
    }
    for (_, aux_f) in aux_vcs {
        wp = wp.and(aux_f);
    }
    declarations.extend(extra_decls);
    let vc_formula = attach_intrinsic_uf_axioms(effective_pre.implies(wp));
    let clean_decls = prune_unused_mem_post(&declarations, &vc_formula);
    let uf_decls = collect_formula_uf_decls(&vc_formula);
    let logic = resolve_vc_logic(base_logic, !uf_decls.is_empty(), &vc_formula);
    let smt_script = emit_smtlib2_query(logic, &clean_decls, &vc_formula);
    let digest = *blake3::hash(smt_script.as_bytes()).as_bytes();

    Ok(VerificationCondition {
        func_name: func.name.clone(),
        obligation_name: format!("{}_all_ensures", func.name),
        clause_index: 0,
        clause_description: "all ensures clauses combined".into(),
        logic,
        declarations: clean_decls,
        formula: vc_formula,
        smt_lib2: smt_script,
        blake3_digest: digest,
    })
}

pub(crate) fn attach_intrinsic_uf_axioms(vc: SymFormula) -> SymFormula {
    let mut seen_apps: Vec<(String, Vec<SymTerm>)> = Vec::new();
    let mut fp64_encoded: Vec<SymTerm> = Vec::new();
    let mut fp32_encoded: Vec<SymTerm> = Vec::new();
    let mut has_bits_to_f64 = false;
    let mut has_bits_to_f32 = false;
    let mut hyp = SymFormula::True;

    #[allow(clippy::too_many_arguments)]
    fn visit_term(
        t: &SymTerm,
        seen_apps: &mut Vec<(String, Vec<SymTerm>)>,
        fp64_encoded: &mut Vec<SymTerm>,
        fp32_encoded: &mut Vec<SymTerm>,
        has_bits_to_f64: &mut bool,
        has_bits_to_f32: &mut bool,
        hyp: &mut SymFormula,
    ) {
        match t {
            SymTerm::FuncApp(name, args, ret_sort) => {
                for a in args {
                    visit_term(
                        a,
                        seen_apps,
                        fp64_encoded,
                        fp32_encoded,
                        has_bits_to_f64,
                        has_bits_to_f32,
                        hyp,
                    );
                }
                if name == "__axiom_bits_to_f64" {
                    *has_bits_to_f64 = true;
                } else if name == "__axiom_bits_to_f32" {
                    *has_bits_to_f32 = true;
                }
                let key = (name.clone(), args.clone());
                if seen_apps.contains(&key) {
                    return;
                }
                seen_apps.push(key);
                let app = t.clone();
                let mut add_hyp = |clause: SymFormula| {
                    let prev = std::mem::replace(hyp, SymFormula::True);
                    *hyp = prev.and(clause);
                };
                match name.as_str() {
                    "__axiom_u64_dec_len" if args.len() == 1 => {
                        add_hyp(
                            SymFormula::Ge(
                                SymTerm::FuncApp(
                                    "__bv64_unsigned".into(),
                                    vec![app.clone()],
                                    SmtSort::BitVec(64),
                                ),
                                SymTerm::ConstBv(1, 64),
                            )
                            .and(SymFormula::Le(
                                SymTerm::FuncApp(
                                    "__bv64_unsigned".into(),
                                    vec![app],
                                    SmtSort::BitVec(64),
                                ),
                                SymTerm::ConstBv(20, 64),
                            )),
                        );
                    }
                    n if n.ends_with("__str_len") && *ret_sort == SmtSort::BitVec(64) => {
                        add_hyp(SymFormula::Le(
                            SymTerm::FuncApp(
                                "__bv64_unsigned".into(),
                                vec![app],
                                SmtSort::BitVec(64),
                            ),
                            SymTerm::ConstBv(MAX_STR_BYTES, 64),
                        ));
                    }
                    n if n.ends_with("__str_valid") && *ret_sort == SmtSort::Bool => {
                        add_hyp(SymFormula::Eq(app, SymTerm::ConstBool(true)));
                    }
                    n if (n.ends_with("__vec_len") || n.ends_with("__vec_cap"))
                        && *ret_sort == SmtSort::BitVec(64) =>
                    {
                        add_hyp(SymFormula::Le(
                            SymTerm::FuncApp(
                                "__bv64_unsigned".into(),
                                vec![app],
                                SmtSort::BitVec(64),
                            ),
                            SymTerm::ConstBv(MAX_VEC_ELEMENTS, 64),
                        ));
                    }
                    "__axiom_sin_f64" | "__axiom_sin_f32" | "__axiom_cos_f64" | "__axiom_cos_f32"
                        if args.len() == 1 =>
                    {
                        let fp_s = *ret_sort;
                        let arg = coerce_term_to_sort(&args[0], fp_s);
                        let neg1 = fp_const_from_f64(-1.0, fp_s);
                        let pos1 = fp_const_from_f64(1.0, fp_s);
                        let zero = fp_const_from_f64(0.0, fp_s);
                        let at_zero = if name.starts_with("__axiom_sin") {
                            zero.clone()
                        } else {
                            pos1.clone()
                        };
                        add_hyp(
                            fp_is_finite_formula(app.clone())
                                .and(SymFormula::Ge(app.clone(), neg1))
                                .and(SymFormula::Le(app.clone(), pos1))
                                .and(
                                    SymFormula::Eq(arg, zero).implies(SymFormula::Eq(app, at_zero)),
                                ),
                        );
                    }
                    "__axiom_exp_f64" | "__axiom_exp_f32" if args.len() == 1 => {
                        let fp_s = *ret_sort;
                        let arg = coerce_term_to_sort(&args[0], fp_s);
                        let zero = fp_const_from_f64(0.0, fp_s);
                        let pos1 = fp_const_from_f64(1.0, fp_s);
                        let mut c = fp_is_finite_formula(app.clone())
                            .and(SymFormula::Ge(app.clone(), zero.clone()))
                            .and(
                                SymFormula::Le(arg.clone(), zero.clone())
                                    .implies(SymFormula::Le(app.clone(), pos1.clone())),
                            )
                            .and(
                                SymFormula::Ge(arg.clone(), zero.clone())
                                    .implies(SymFormula::Ge(app.clone(), pos1.clone())),
                            )
                            .and(
                                SymFormula::Eq(arg.clone(), zero)
                                    .implies(SymFormula::Eq(app.clone(), pos1)),
                            );
                        for (ub_in, ub_out) in [
                            (1.0, 3.0),
                            (2.0, 8.0),
                            (4.0, 64.0),
                            (8.0, 4096.0),
                            (16.0, 16_777_216.0),
                        ] {
                            c = c.and(
                                SymFormula::Le(arg.clone(), fp_const_from_f64(ub_in, fp_s)).implies(
                                    SymFormula::Le(app.clone(), fp_const_from_f64(ub_out, fp_s)),
                                ),
                            );
                        }
                        add_hyp(c);
                    }
                    "__axiom_rsqrt_f64" | "__axiom_rsqrt_f32" if args.len() == 1 => {
                        let fp_s = *ret_sort;
                        let arg = coerce_term_to_sort(&args[0], fp_s);
                        let zero = fp_const_from_f64(0.0, fp_s);
                        let pos1 = fp_const_from_f64(1.0, fp_s);
                        let four = fp_const_from_f64(4.0, fp_s);
                        let half = fp_const_from_f64(0.5, fp_s);
                        let (min_pos, max_res) = if fp_s == SmtSort::Float32 {
                            (
                                fp32_const_term(1.0e-36_f32.to_bits()),
                                fp32_const_term(1.0e18_f32.to_bits()),
                            )
                        } else {
                            (
                                fp64_const_term(1.0e-300_f64.to_bits()),
                                fp64_const_term(1.0e150_f64.to_bits()),
                            )
                        };
                        add_hyp(
                            fp_is_finite_formula(app.clone())
                                .and(
                                    SymFormula::Ge(arg.clone(), min_pos.clone()).implies(
                                        SymFormula::Gt(app.clone(), zero)
                                            .and(SymFormula::Le(app.clone(), max_res)),
                                    ),
                                )
                                .and(
                                    SymFormula::Ge(arg.clone(), pos1.clone())
                                        .implies(SymFormula::Le(app.clone(), pos1.clone())),
                                )
                                .and(
                                    SymFormula::Ge(arg.clone(), min_pos)
                                        .and(SymFormula::Le(arg.clone(), pos1.clone()))
                                        .implies(SymFormula::Ge(app.clone(), pos1.clone())),
                                )
                                .and(
                                    SymFormula::Eq(arg.clone(), pos1.clone())
                                        .implies(SymFormula::Eq(app.clone(), pos1)),
                                )
                                .and(SymFormula::Eq(arg, four).implies(SymFormula::Eq(app, half))),
                        );
                    }
                    "__axiom_slice_load_f32"
                    | "__axiom_slice_load_f64"
                    | "__axiom_bits_to_f64"
                    | "__axiom_bits_to_f32" => {
                        add_hyp(fp_is_finite_formula(app));
                    }
                    "__smt_select" if ret_sort.is_float() => {
                        add_hyp(fp_is_finite_formula(app));
                    }
                    "__axiom_f64_to_bits" if args.len() == 1 => {
                        let v = coerce_term_to_sort(&args[0], SmtSort::Float64);
                        if !fp64_encoded.contains(&v) {
                            fp64_encoded.push(v);
                        }
                    }
                    "__axiom_f32_to_bits" if args.len() == 1 => {
                        let v = coerce_term_to_sort(&args[0], SmtSort::Float32);
                        if !fp32_encoded.contains(&v) {
                            fp32_encoded.push(v);
                        }
                    }
                    "__axiom_pack_bgra8_f32" if args.len() == 4 => {
                        let r = coerce_term_to_sort(&args[0], SmtSort::Float32);
                        let g = coerce_term_to_sort(&args[1], SmtSort::Float32);
                        let b = coerce_term_to_sort(&args[2], SmtSort::Float32);
                        let a = coerce_term_to_sort(&args[3], SmtSort::Float32);
                        let zero = fp32_const_term(0.0_f32.to_bits());
                        let one = fp32_const_term(1.0_f32.to_bits());
                        add_hyp(
                            SymFormula::Ge(a.clone(), one.clone())
                                .implies(SymFormula::Ge(
                                    app.clone(),
                                    SymTerm::ConstBv(0xff00_0000, 32),
                                ))
                                .and(SymFormula::Le(a.clone(), zero.clone()).implies(
                                    SymFormula::Le(app.clone(), SymTerm::ConstBv(0x00ff_ffff, 32)),
                                ))
                                .and(
                                    SymFormula::Le(r, zero.clone())
                                        .and(SymFormula::Le(g, zero.clone()))
                                        .and(SymFormula::Le(b, zero))
                                        .and(SymFormula::Ge(a, one))
                                        .implies(SymFormula::Eq(
                                            app,
                                            SymTerm::ConstBv(0xff00_0000, 32),
                                        )),
                                ),
                        );
                    }
                    _ => {}
                }
            }
            SymTerm::Add(l, r)
            | SymTerm::Sub(l, r)
            | SymTerm::Mul(l, r)
            | SymTerm::Div(l, r)
            | SymTerm::Mod(l, r)
            | SymTerm::BitAnd(l, r)
            | SymTerm::BitOr(l, r)
            | SymTerm::BitXor(l, r)
            | SymTerm::Shl(l, r)
            | SymTerm::Shr(l, r) => {
                visit_term(
                    l,
                    seen_apps,
                    fp64_encoded,
                    fp32_encoded,
                    has_bits_to_f64,
                    has_bits_to_f32,
                    hyp,
                );
                visit_term(
                    r,
                    seen_apps,
                    fp64_encoded,
                    fp32_encoded,
                    has_bits_to_f64,
                    has_bits_to_f32,
                    hyp,
                );
            }
            SymTerm::Neg(e) | SymTerm::BitNot(e) => {
                visit_term(
                    e,
                    seen_apps,
                    fp64_encoded,
                    fp32_encoded,
                    has_bits_to_f64,
                    has_bits_to_f32,
                    hyp,
                );
            }
            SymTerm::Ite(c, t1, t2) => {
                visit_formula(
                    c,
                    seen_apps,
                    fp64_encoded,
                    fp32_encoded,
                    has_bits_to_f64,
                    has_bits_to_f32,
                    hyp,
                );
                visit_term(
                    t1,
                    seen_apps,
                    fp64_encoded,
                    fp32_encoded,
                    has_bits_to_f64,
                    has_bits_to_f32,
                    hyp,
                );
                visit_term(
                    t2,
                    seen_apps,
                    fp64_encoded,
                    fp32_encoded,
                    has_bits_to_f64,
                    has_bits_to_f32,
                    hyp,
                );
            }
            _ => {}
        }
    }

    fn visit_formula(
        f: &SymFormula,
        seen_apps: &mut Vec<(String, Vec<SymTerm>)>,
        fp64_encoded: &mut Vec<SymTerm>,
        fp32_encoded: &mut Vec<SymTerm>,
        has_bits_to_f64: &mut bool,
        has_bits_to_f32: &mut bool,
        hyp: &mut SymFormula,
    ) {
        match f {
            SymFormula::True | SymFormula::False => {}
            SymFormula::Eq(l, r)
            | SymFormula::Neq(l, r)
            | SymFormula::Lt(l, r)
            | SymFormula::Le(l, r)
            | SymFormula::Gt(l, r)
            | SymFormula::Ge(l, r) => {
                visit_term(
                    l,
                    seen_apps,
                    fp64_encoded,
                    fp32_encoded,
                    has_bits_to_f64,
                    has_bits_to_f32,
                    hyp,
                );
                visit_term(
                    r,
                    seen_apps,
                    fp64_encoded,
                    fp32_encoded,
                    has_bits_to_f64,
                    has_bits_to_f32,
                    hyp,
                );
            }
            SymFormula::Not(inner) => visit_formula(
                inner,
                seen_apps,
                fp64_encoded,
                fp32_encoded,
                has_bits_to_f64,
                has_bits_to_f32,
                hyp,
            ),
            SymFormula::And(cs) | SymFormula::Or(cs) => {
                for c in cs {
                    visit_formula(
                        c,
                        seen_apps,
                        fp64_encoded,
                        fp32_encoded,
                        has_bits_to_f64,
                        has_bits_to_f32,
                        hyp,
                    );
                }
            }
            SymFormula::Implies(p, q) => {
                visit_formula(
                    p,
                    seen_apps,
                    fp64_encoded,
                    fp32_encoded,
                    has_bits_to_f64,
                    has_bits_to_f32,
                    hyp,
                );
                visit_formula(
                    q,
                    seen_apps,
                    fp64_encoded,
                    fp32_encoded,
                    has_bits_to_f64,
                    has_bits_to_f32,
                    hyp,
                );
            }
        }
    }

    visit_formula(
        &vc,
        &mut seen_apps,
        &mut fp64_encoded,
        &mut fp32_encoded,
        &mut has_bits_to_f64,
        &mut has_bits_to_f32,
        &mut hyp,
    );
    if has_bits_to_f64 {
        for v in fp64_encoded {
            let bits = SymTerm::FuncApp(
                "__axiom_f64_to_bits".into(),
                vec![v.clone()],
                SmtSort::BitVec(64),
            );
            let rt = SymTerm::FuncApp("__axiom_bits_to_f64".into(), vec![bits], SmtSort::Float64);
            hyp = hyp
                .and(fp_is_finite_formula(rt.clone()))
                .and(smt_ssa_eq_formula(rt.clone(), v.clone()))
                .and(SymFormula::Eq(rt, v));
        }
    }
    if has_bits_to_f32 {
        for v in fp32_encoded {
            let bits = SymTerm::FuncApp(
                "__axiom_f32_to_bits".into(),
                vec![v.clone()],
                SmtSort::BitVec(64),
            );
            let rt = SymTerm::FuncApp("__axiom_bits_to_f32".into(), vec![bits], SmtSort::Float32);
            hyp = hyp
                .and(fp_is_finite_formula(rt.clone()))
                .and(smt_ssa_eq_formula(rt.clone(), v.clone()))
                .and(SymFormula::Eq(rt, v));
        }
    }
    if hyp == SymFormula::True {
        return vc;
    }
    match vc {
        SymFormula::Implies(pre, post) => SymFormula::Implies(Box::new(pre.and(hyp)), post),
        other => hyp.implies(other),
    }
}

pub fn emit_smtlib2_query(
    logic: SmtLogic,
    declarations: &[(String, SmtSort)],
    vc: &SymFormula,
) -> String {
    let has_bv_decl = declarations.iter().any(|(_, s)| s.is_bv_sort());
    let default_sort = if logic.is_bv() || has_bv_decl {
        SmtSort::SignedBitVec(64)
    } else {
        SmtSort::Int
    };
    let mut uf_decls = BTreeMap::new();
    collect_formula_uf_decls_into(vc, &mut uf_decls, default_sort);
    let has_float_decl = declarations
        .iter()
        .any(|(_, s)| s.is_float() || s.is_float_array())
        || uf_decls
            .values()
            .any(|(args, r)| r.is_float() || args.iter().any(SmtSort::is_float));
    let has_array_decl = declarations.iter().any(|(_, s)| s.is_array_sort());
    let effective_logic = if logic == SmtLogic::All || has_float_decl || formula_has_float_ops(vc) {
        SmtLogic::All
    } else if logic == SmtLogic::QfAufbv || has_array_decl || formula_has_array_ops(vc) {
        SmtLogic::QfAufbv
    } else if !uf_decls.is_empty() && logic == SmtLogic::QfBv {
        SmtLogic::QfUfbv
    } else if !uf_decls.is_empty() && matches!(logic, SmtLogic::QfLia | SmtLogic::QfNia) {
        SmtLogic::All
    } else {
        logic
    };

    let mut out = String::with_capacity(512);
    out.push_str(&format!("(set-logic {})\n", effective_logic.smt_name()));

    for (name, sort) in declarations {
        out.push_str(&format!("(declare-const {name} {})\n", sort.smt_name()));
    }
    for (fn_name, (arg_sorts, ret_sort)) in &uf_decls {
        let params_str = arg_sorts
            .iter()
            .map(SmtSort::smt_name)
            .collect::<Vec<_>>()
            .join(" ");
        out.push_str(&format!(
            "(declare-fun {fn_name} ({params_str}) {})\n",
            ret_sort.smt_name()
        ));
    }

    out.push_str("(assert (not ");
    serialize_formula(vc, effective_logic, &mut out);
    out.push_str("))\n");
    out.push_str("(check-sat)\n");
    out.push_str("(get-model)\n");

    out
}

pub(crate) fn emit_intrinsic_uf_ground_axioms(
    vc: &SymFormula,
    logic: SmtLogic,
    uf_decls: &BTreeMap<String, (Vec<SmtSort>, SmtSort)>,
    out: &mut String,
) {
    let mut seen_apps = BTreeSet::new();
    let mut fp64_encoded = Vec::new();
    let mut fp32_encoded = Vec::new();

    fn visit_term(
        t: &SymTerm,
        logic: SmtLogic,
        seen_apps: &mut BTreeSet<String>,
        fp64_encoded: &mut Vec<String>,
        fp32_encoded: &mut Vec<String>,
        out: &mut String,
    ) {
        match t {
            SymTerm::FuncApp(name, args, ret_sort) => {
                for a in args {
                    visit_term(a, logic, seen_apps, fp64_encoded, fp32_encoded, out);
                }
                let mut app_s = String::new();
                serialize_term_ctx(t, logic, Some(*ret_sort), &mut app_s);
                if !seen_apps.insert(app_s.clone()) {
                    return;
                }
                match name.as_str() {
                    "__axiom_u64_dec_len" if args.len() == 1 => {
                        out.push_str(&format!(
                            "(assert (and (bvuge {app_s} #x0000000000000001) (bvule {app_s} #x0000000000000014)))\n"
                        ));
                    }
                    n if n.ends_with("__str_len") && *ret_sort == SmtSort::BitVec(64) => {
                        out.push_str(&format!(
                            "(assert (bvule {app_s} #x{MAX_STR_BYTES:016x}))\n"
                        ));
                    }
                    n if n.ends_with("__str_valid") && *ret_sort == SmtSort::Bool => {
                        out.push_str(&format!("(assert (= {app_s} true))\n"));
                    }
                    n if (n.ends_with("__vec_len") || n.ends_with("__vec_cap"))
                        && *ret_sort == SmtSort::BitVec(64) =>
                    {
                        out.push_str(&format!(
                            "(assert (bvule {app_s} #x{MAX_VEC_ELEMENTS:016x}))\n"
                        ));
                    }
                    "__axiom_sin_f64" | "__axiom_sin_f32" | "__axiom_cos_f64" | "__axiom_cos_f32"
                        if args.len() == 1 =>
                    {
                        let fp_s = *ret_sort;
                        let mut arg_s = String::new();
                        serialize_term_ctx(&args[0], logic, Some(fp_s), &mut arg_s);
                        let (neg1, pos1, zero) = if fp_s == SmtSort::Float32 {
                            (
                                "((_ to_fp 8 24) #xbf800000)",
                                "((_ to_fp 8 24) #x3f800000)",
                                "((_ to_fp 8 24) #x00000000)",
                            )
                        } else {
                            (
                                "((_ to_fp 11 53) #xbff0000000000000)",
                                "((_ to_fp 11 53) #x3ff0000000000000)",
                                "((_ to_fp 11 53) #x0000000000000000)",
                            )
                        };
                        let at_zero = if name.starts_with("__axiom_sin") {
                            zero
                        } else {
                            pos1
                        };
                        out.push_str(&format!(
                            "(assert (and (not (fp.isNaN {app_s})) (not (fp.isInfinite {app_s})) (fp.geq {app_s} {neg1}) (fp.leq {app_s} {pos1}) (=> (fp.eq {arg_s} {zero}) (fp.eq {app_s} {at_zero}))))\n"
                        ));
                    }
                    "__axiom_exp_f64" | "__axiom_exp_f32" if args.len() == 1 => {
                        let fp_s = *ret_sort;
                        let mut arg_s = String::new();
                        serialize_term_ctx(&args[0], logic, Some(fp_s), &mut arg_s);
                        let (pos1, zero) = if fp_s == SmtSort::Float32 {
                            ("((_ to_fp 8 24) #x3f800000)", "((_ to_fp 8 24) #x00000000)")
                        } else {
                            (
                                "((_ to_fp 11 53) #x3ff0000000000000)",
                                "((_ to_fp 11 53) #x0000000000000000)",
                            )
                        };
                        out.push_str(&format!(
                            "(assert (and (not (fp.isNaN {app_s})) (not (fp.isInfinite {app_s})) (fp.geq {app_s} {zero}) (=> (fp.leq {arg_s} {zero}) (fp.leq {app_s} {pos1})) (=> (fp.geq {arg_s} {zero}) (fp.geq {app_s} {pos1})) (=> (fp.eq {arg_s} {zero}) (fp.eq {app_s} {pos1}))))\n"
                        ));
                    }
                    "__axiom_rsqrt_f64" | "__axiom_rsqrt_f32" if args.len() == 1 => {
                        let fp_s = *ret_sort;
                        let mut arg_s = String::new();
                        serialize_term_ctx(&args[0], logic, Some(fp_s), &mut arg_s);
                        let (zero, pos1, four, half, min_pos, max_res) = if fp_s == SmtSort::Float32 {
                            (
                                "((_ to_fp 8 24) #x00000000)",
                                "((_ to_fp 8 24) #x3f800000)",
                                "((_ to_fp 8 24) #x40800000)",
                                "((_ to_fp 8 24) #x3f000000)",
                                format!("((_ to_fp 8 24) #x{:08x})", 1.0e-36_f32.to_bits()),
                                format!("((_ to_fp 8 24) #x{:08x})", 1.0e18_f32.to_bits()),
                            )
                        } else {
                            (
                                "((_ to_fp 11 53) #x0000000000000000)",
                                "((_ to_fp 11 53) #x3ff0000000000000)",
                                "((_ to_fp 11 53) #x4010000000000000)",
                                "((_ to_fp 11 53) #x3fe0000000000000)",
                                format!("((_ to_fp 11 53) #x{:016x})", 1.0e-300_f64.to_bits()),
                                format!("((_ to_fp 11 53) #x{:016x})", 1.0e150_f64.to_bits()),
                            )
                        };
                        out.push_str(&format!(
                            "(assert (and (not (fp.isNaN {app_s})) (not (fp.isInfinite {app_s})) (=> (fp.geq {arg_s} {min_pos}) (and (fp.gt {app_s} {zero}) (fp.leq {app_s} {max_res}))) (=> (fp.geq {arg_s} {pos1}) (fp.leq {app_s} {pos1})) (=> (and (fp.geq {arg_s} {min_pos}) (fp.leq {arg_s} {pos1})) (fp.geq {app_s} {pos1})) (=> (fp.eq {arg_s} {pos1}) (fp.eq {app_s} {pos1})) (=> (fp.eq {arg_s} {four}) (fp.eq {app_s} {half}))))\n"
                        ));
                    }
                    "__axiom_slice_load_f32"
                    | "__axiom_slice_load_f64"
                    | "__axiom_bits_to_f64"
                    | "__axiom_bits_to_f32" => {
                        out.push_str(&format!(
                            "(assert (and (not (fp.isNaN {app_s})) (not (fp.isInfinite {app_s}))))\n"
                        ));
                    }
                    "__smt_select" if ret_sort.is_float() => {
                        out.push_str(&format!(
                            "(assert (and (not (fp.isNaN {app_s})) (not (fp.isInfinite {app_s}))))\n"
                        ));
                    }
                    "__axiom_f64_to_bits" if args.len() == 1 => {
                        let mut v_s = String::new();
                        serialize_term_ctx(&args[0], logic, Some(SmtSort::Float64), &mut v_s);
                        fp64_encoded.push(v_s);
                    }
                    "__axiom_f32_to_bits" if args.len() == 1 => {
                        let mut v_s = String::new();
                        serialize_term_ctx(&args[0], logic, Some(SmtSort::Float32), &mut v_s);
                        fp32_encoded.push(v_s);
                    }
                    "__axiom_pack_bgra8_f32" if args.len() == 4 => {
                        let mut a_strs = [String::new(), String::new(), String::new(), String::new()];
                        for i in 0..4 {
                            serialize_term_ctx(&args[i], logic, Some(SmtSort::Float32), &mut a_strs[i]);
                        }
                        let zero_f32 = "((_ to_fp 8 24) #x00000000)";
                        let one_f32 = "((_ to_fp 8 24) #x3f800000)";
                        out.push_str(&format!(
                            "(assert (and (=> (fp.geq {} {one_f32}) (= ((_ extract 31 24) {app_s}) #xff)) (=> (fp.leq {} {zero_f32}) (= ((_ extract 31 24) {app_s}) #x00)) (=> (and (fp.leq {} {zero_f32}) (fp.leq {} {zero_f32}) (fp.leq {} {zero_f32}) (fp.geq {} {one_f32})) (= {app_s} #xff000000))))\n",
                            a_strs[3], a_strs[3], a_strs[0], a_strs[1], a_strs[2], a_strs[3]
                        ));
                    }
                    _ => {}
                }
            }
            SymTerm::Add(l, r)
            | SymTerm::Sub(l, r)
            | SymTerm::Mul(l, r)
            | SymTerm::Div(l, r)
            | SymTerm::Mod(l, r)
            | SymTerm::BitAnd(l, r)
            | SymTerm::BitOr(l, r)
            | SymTerm::BitXor(l, r)
            | SymTerm::Shl(l, r)
            | SymTerm::Shr(l, r) => {
                visit_term(l, logic, seen_apps, fp64_encoded, fp32_encoded, out);
                visit_term(r, logic, seen_apps, fp64_encoded, fp32_encoded, out);
            }
            SymTerm::Neg(e) | SymTerm::BitNot(e) => {
                visit_term(e, logic, seen_apps, fp64_encoded, fp32_encoded, out);
            }
            SymTerm::Ite(c, t1, t2) => {
                visit_formula(c, logic, seen_apps, fp64_encoded, fp32_encoded, out);
                visit_term(t1, logic, seen_apps, fp64_encoded, fp32_encoded, out);
                visit_term(t2, logic, seen_apps, fp64_encoded, fp32_encoded, out);
            }
            _ => {}
        }
    }

    fn visit_formula(
        f: &SymFormula,
        logic: SmtLogic,
        seen_apps: &mut BTreeSet<String>,
        fp64_encoded: &mut Vec<String>,
        fp32_encoded: &mut Vec<String>,
        out: &mut String,
    ) {
        match f {
            SymFormula::True | SymFormula::False => {}
            SymFormula::Eq(l, r)
            | SymFormula::Neq(l, r)
            | SymFormula::Lt(l, r)
            | SymFormula::Le(l, r)
            | SymFormula::Gt(l, r)
            | SymFormula::Ge(l, r) => {
                visit_term(l, logic, seen_apps, fp64_encoded, fp32_encoded, out);
                visit_term(r, logic, seen_apps, fp64_encoded, fp32_encoded, out);
            }
            SymFormula::Not(inner) => {
                visit_formula(inner, logic, seen_apps, fp64_encoded, fp32_encoded, out);
            }
            SymFormula::And(cs) | SymFormula::Or(cs) => {
                for c in cs {
                    visit_formula(c, logic, seen_apps, fp64_encoded, fp32_encoded, out);
                }
            }
            SymFormula::Implies(p, q) => {
                visit_formula(p, logic, seen_apps, fp64_encoded, fp32_encoded, out);
                visit_formula(q, logic, seen_apps, fp64_encoded, fp32_encoded, out);
            }
        }
    }

    visit_formula(
        vc,
        logic,
        &mut seen_apps,
        &mut fp64_encoded,
        &mut fp32_encoded,
        out,
    );
    if uf_decls.contains_key("__axiom_bits_to_f64") {
        for v_s in fp64_encoded {
            out.push_str(&format!(
                "(assert (= (__axiom_bits_to_f64 (__axiom_f64_to_bits {v_s})) {v_s}))\n"
            ));
        }
    }
    if uf_decls.contains_key("__axiom_bits_to_f32") {
        for v_s in fp32_encoded {
            out.push_str(&format!(
                "(assert (= (__axiom_bits_to_f32 (__axiom_f32_to_bits {v_s})) {v_s}))\n"
            ));
        }
    }
}

/// Infers the concrete `SmtSort` from symbolic variables inside `t`, preferring explicit variable sorts over literals.
pub(crate) fn infer_term_sort(t: &SymTerm) -> Option<SmtSort> {
    match t {
        SymTerm::Var(_, s) | SymTerm::FuncApp(_, _, s) => Some(*s),
        SymTerm::ConstBool(_) => Some(SmtSort::Bool),
        SymTerm::Add(l, r) | SymTerm::Sub(l, r) | SymTerm::Mul(l, r) | SymTerm::Div(l, r) => {
            combine_numeric_sorts(l, r)
        }
        SymTerm::Mod(l, r)
        | SymTerm::BitAnd(l, r)
        | SymTerm::BitOr(l, r)
        | SymTerm::BitXor(l, r)
        | SymTerm::Shl(l, r)
        | SymTerm::Shr(l, r) => infer_var_sort(l)
            .or_else(|| infer_var_sort(r))
            .or_else(|| infer_term_sort(l))
            .or_else(|| infer_term_sort(r)),
        SymTerm::Neg(e) | SymTerm::BitNot(e) => infer_term_sort(e),
        SymTerm::Ite(_, t1, t2) => combine_numeric_sorts(t1, t2),
        SymTerm::ConstBv(_, w) => Some(SmtSort::BitVec(*w)),
        SymTerm::SignedConstBv(_, w) => Some(SmtSort::SignedBitVec(*w)),
        SymTerm::ConstInt(_) => None,
    }
}

fn combine_numeric_sorts(l: &SymTerm, r: &SymTerm) -> Option<SmtSort> {
    let vl = infer_var_sort(l);
    let vr = infer_var_sort(r);
    if vl == Some(SmtSort::Float64) || vr == Some(SmtSort::Float64) {
        return Some(SmtSort::Float64);
    }
    if vl == Some(SmtSort::Float32) || vr == Some(SmtSort::Float32) {
        return Some(SmtSort::Float32);
    }
    let tl = infer_term_sort(l);
    let tr = infer_term_sort(r);
    if tl == Some(SmtSort::Float64) || tr == Some(SmtSort::Float64) {
        return Some(SmtSort::Float64);
    }
    if tl == Some(SmtSort::Float32) || tr == Some(SmtSort::Float32) {
        return Some(SmtSort::Float32);
    }
    vl.or(vr).or(tl).or(tr)
}

fn align_rel_pair(l: SymTerm, r: SymTerm) -> (SymTerm, SymTerm) {
    if let Some(fp_sort) = combine_numeric_sorts(&l, &r).filter(SmtSort::is_float) {
        return (
            coerce_term_to_sort(&l, fp_sort),
            coerce_term_to_sort(&r, fp_sort),
        );
    }
    match (infer_var_sort(&l), infer_var_sort(&r)) {
        (Some(vs), None) => (l, coerce_term_to_sort(&r, vs)),
        (None, Some(vs)) => (coerce_term_to_sort(&l, vs), r),
        _ => (l, r),
    }
}

fn coerce_term_to_sort(t: &SymTerm, target: SmtSort) -> SymTerm {
    if target.is_float() {
        if infer_var_sort(t).is_some() {
            return t.clone();
        }
        return match (t, target) {
            (SymTerm::ConstInt(n), SmtSort::Float64) => fp64_const_term((*n as f64).to_bits()),
            (SymTerm::ConstInt(n), SmtSort::Float32) => fp32_const_term((*n as f32).to_bits()),
            (SymTerm::ConstBv(u, _), SmtSort::Float64) => fp64_const_term((*u as f64).to_bits()),
            (SymTerm::ConstBv(u, _), SmtSort::Float32) => fp32_const_term((*u as f32).to_bits()),
            (SymTerm::SignedConstBv(raw, w), SmtSort::Float64) => {
                let shift = 64u32.saturating_sub(*w);
                let signed = if *w == 0 {
                    0
                } else {
                    ((*raw << shift) as i64) >> shift
                };
                fp64_const_term((signed as f64).to_bits())
            }
            (SymTerm::SignedConstBv(raw, w), SmtSort::Float32) => {
                let shift = 64u32.saturating_sub(*w);
                let signed = if *w == 0 {
                    0
                } else {
                    ((*raw << shift) as i64) >> shift
                };
                fp32_const_term((signed as f32).to_bits())
            }
            (SymTerm::FuncApp(name, args, _), SmtSort::Float32) if args.is_empty() => {
                if let Some(hex) = name.strip_prefix(FP64_CONST_PREFIX) {
                    if let Ok(bits64) = u64::from_str_radix(hex, 16) {
                        let bits32 = (f64::from_bits(bits64) as f32).to_bits();
                        return fp32_const_term(bits32);
                    }
                }
                t.clone()
            }
            (SymTerm::FuncApp(name, args, _), SmtSort::Float64) if args.is_empty() => {
                if let Some(hex) = name.strip_prefix(FP32_CONST_PREFIX) {
                    if let Ok(bits32) = u32::from_str_radix(hex, 16) {
                        let bits64 = (f32::from_bits(bits32) as f64).to_bits();
                        return fp64_const_term(bits64);
                    }
                }
                t.clone()
            }
            (SymTerm::Add(l, r), _) => SymTerm::Add(
                Box::new(coerce_term_to_sort(l, target)),
                Box::new(coerce_term_to_sort(r, target)),
            ),
            (SymTerm::Sub(l, r), _) => SymTerm::Sub(
                Box::new(coerce_term_to_sort(l, target)),
                Box::new(coerce_term_to_sort(r, target)),
            ),
            (SymTerm::Mul(l, r), _) => SymTerm::Mul(
                Box::new(coerce_term_to_sort(l, target)),
                Box::new(coerce_term_to_sort(r, target)),
            ),
            (SymTerm::Div(l, r), _) => SymTerm::Div(
                Box::new(coerce_term_to_sort(l, target)),
                Box::new(coerce_term_to_sort(r, target)),
            ),
            (SymTerm::Neg(e), _) => SymTerm::Neg(Box::new(coerce_term_to_sort(e, target))),
            (SymTerm::Ite(c, t1, t2), _) => SymTerm::Ite(
                c.clone(),
                Box::new(coerce_term_to_sort(t1, target)),
                Box::new(coerce_term_to_sort(t2, target)),
            ),
            _ => t.clone(),
        };
    }

    if infer_var_sort(t).is_some() {
        return t.clone();
    }
    match (t, target) {
        (SymTerm::ConstInt(n), SmtSort::SignedBitVec(w)) => {
            SymTerm::SignedConstBv(mask_to_width(*n as u64, w), w)
        }
        (SymTerm::ConstInt(n), SmtSort::BitVec(w)) => {
            SymTerm::ConstBv(mask_to_width(*n as u64, w), w)
        }
        (SymTerm::ConstBv(v, _) | SymTerm::SignedConstBv(v, _), SmtSort::SignedBitVec(w)) => {
            SymTerm::SignedConstBv(mask_to_width(*v, w), w)
        }
        (SymTerm::ConstBv(v, _) | SymTerm::SignedConstBv(v, _), SmtSort::BitVec(w)) => {
            SymTerm::ConstBv(mask_to_width(*v, w), w)
        }
        (SymTerm::Add(l, r), _) => SymTerm::Add(
            Box::new(coerce_term_to_sort(l, target)),
            Box::new(coerce_term_to_sort(r, target)),
        ),
        (SymTerm::Sub(l, r), _) => SymTerm::Sub(
            Box::new(coerce_term_to_sort(l, target)),
            Box::new(coerce_term_to_sort(r, target)),
        ),
        (SymTerm::Mul(l, r), _) => SymTerm::Mul(
            Box::new(coerce_term_to_sort(l, target)),
            Box::new(coerce_term_to_sort(r, target)),
        ),
        (SymTerm::Div(l, r), _) => SymTerm::Div(
            Box::new(coerce_term_to_sort(l, target)),
            Box::new(coerce_term_to_sort(r, target)),
        ),
        (SymTerm::Mod(l, r), _) => SymTerm::Mod(
            Box::new(coerce_term_to_sort(l, target)),
            Box::new(coerce_term_to_sort(r, target)),
        ),
        (SymTerm::BitAnd(l, r), _) => SymTerm::BitAnd(
            Box::new(coerce_term_to_sort(l, target)),
            Box::new(coerce_term_to_sort(r, target)),
        ),
        (SymTerm::BitOr(l, r), _) => SymTerm::BitOr(
            Box::new(coerce_term_to_sort(l, target)),
            Box::new(coerce_term_to_sort(r, target)),
        ),
        (SymTerm::BitXor(l, r), _) => SymTerm::BitXor(
            Box::new(coerce_term_to_sort(l, target)),
            Box::new(coerce_term_to_sort(r, target)),
        ),
        (SymTerm::Shl(l, r), _) => SymTerm::Shl(
            Box::new(coerce_term_to_sort(l, target)),
            Box::new(coerce_term_to_sort(r, target)),
        ),
        (SymTerm::Shr(l, r), _) => SymTerm::Shr(
            Box::new(coerce_term_to_sort(l, target)),
            Box::new(coerce_term_to_sort(r, target)),
        ),
        (SymTerm::Neg(e), _) => SymTerm::Neg(Box::new(coerce_term_to_sort(e, target))),
        (SymTerm::BitNot(e), _) => SymTerm::BitNot(Box::new(coerce_term_to_sort(e, target))),
        (SymTerm::Ite(c, t1, t2), _) => SymTerm::Ite(
            c.clone(),
            Box::new(coerce_term_to_sort(t1, target)),
            Box::new(coerce_term_to_sort(t2, target)),
        ),
        _ => t.clone(),
    }
}

fn infer_var_sort(t: &SymTerm) -> Option<SmtSort> {
    match t {
        SymTerm::FuncApp(name, _, _) if is_fp_const_func_name(name) => None,
        SymTerm::Var(_, s) | SymTerm::FuncApp(_, _, s) => Some(*s),
        SymTerm::Add(l, r)
        | SymTerm::Sub(l, r)
        | SymTerm::Mul(l, r)
        | SymTerm::Div(l, r)
        | SymTerm::Mod(l, r)
        | SymTerm::BitAnd(l, r)
        | SymTerm::BitOr(l, r)
        | SymTerm::BitXor(l, r)
        | SymTerm::Shl(l, r)
        | SymTerm::Shr(l, r) => {
            let vl = infer_var_sort(l);
            let vr = infer_var_sort(r);
            if vl == Some(SmtSort::Float64) || vr == Some(SmtSort::Float64) {
                Some(SmtSort::Float64)
            } else if vl == Some(SmtSort::Float32) || vr == Some(SmtSort::Float32) {
                Some(SmtSort::Float32)
            } else {
                vl.or(vr)
            }
        }
        SymTerm::Neg(e) | SymTerm::BitNot(e) => infer_var_sort(e),
        SymTerm::Ite(_, t1, t2) => {
            let v1 = infer_var_sort(t1);
            let v2 = infer_var_sort(t2);
            if v1 == Some(SmtSort::Float64) || v2 == Some(SmtSort::Float64) {
                Some(SmtSort::Float64)
            } else if v1 == Some(SmtSort::Float32) || v2 == Some(SmtSort::Float32) {
                Some(SmtSort::Float32)
            } else {
                v1.or(v2)
            }
        }
        _ => None,
    }
}

fn pair_sort(l: &SymTerm, r: &SymTerm, logic: SmtLogic) -> Option<SmtSort> {
    if let Some(s) = combine_numeric_sorts(l, r) {
        return Some(s);
    }
    if logic.is_bv() {
        Some(SmtSort::SignedBitVec(64))
    } else {
        Some(SmtSort::Int)
    }
}

fn is_signed_pair(l: &SymTerm, r: &SymTerm, logic: SmtLogic) -> bool {
    match pair_sort(l, r, logic) {
        Some(SmtSort::SignedBitVec(_)) => true,
        Some(SmtSort::BitVec(_)) => false,
        Some(SmtSort::Int) => true,
        _ => !logic.is_bv(),
    }
}

pub fn serialize_formula(f: &SymFormula, logic: SmtLogic, out: &mut String) {
    match f {
        SymFormula::True => out.push_str("true"),
        SymFormula::False => out.push_str("false"),
        SymFormula::Eq(l, r) => {
            if let (SymTerm::FuncApp(name, args, _), SymTerm::ConstBool(true)) = (l, r) {
                if name == FP_IS_NAN_FN && args.len() == 1 {
                    let s = infer_term_sort(&args[0])
                        .filter(SmtSort::is_float)
                        .unwrap_or(SmtSort::Float64);
                    out.push_str("(fp.isNaN ");
                    serialize_term_ctx(&args[0], logic, Some(s), out);
                    out.push(')');
                    return;
                }
                if name == FP_IS_INF_FN && args.len() == 1 {
                    let s = infer_term_sort(&args[0])
                        .filter(SmtSort::is_float)
                        .unwrap_or(SmtSort::Float64);
                    out.push_str("(fp.isInfinite ");
                    serialize_term_ctx(&args[0], logic, Some(s), out);
                    out.push(')');
                    return;
                }
                if name == SMT_SSA_EQ_FN && args.len() == 2 {
                    let sub_ctx = pair_sort(&args[0], &args[1], logic);
                    out.push_str("(= ");
                    serialize_term_ctx(&args[0], logic, sub_ctx, out);
                    out.push(' ');
                    serialize_term_ctx(&args[1], logic, sub_ctx, out);
                    out.push(')');
                    return;
                }
            }
            let ctx = pair_sort(l, r, logic);
            if ctx.is_some_and(|s| s.is_float()) {
                out.push_str("(fp.eq ");
            } else {
                out.push_str("(= ");
            }
            serialize_term_ctx(l, logic, ctx, out);
            out.push(' ');
            serialize_term_ctx(r, logic, ctx, out);
            out.push(')');
        }
        SymFormula::Neq(l, r) => {
            let ctx = pair_sort(l, r, logic);
            if ctx.is_some_and(|s| s.is_float()) {
                out.push_str("(not (fp.eq ");
            } else {
                out.push_str("(not (= ");
            }
            serialize_term_ctx(l, logic, ctx, out);
            out.push(' ');
            serialize_term_ctx(r, logic, ctx, out);
            out.push_str("))");
        }
        SymFormula::Lt(l, r) => {
            let ctx = pair_sort(l, r, logic);
            let op = match ctx {
                Some(SmtSort::Float32 | SmtSort::Float64) => "fp.lt",
                Some(SmtSort::SignedBitVec(_)) => "bvslt",
                Some(SmtSort::BitVec(_)) => "bvult",
                Some(SmtSort::Int) => "<",
                _ if !logic.is_bv() => "<",
                _ if is_signed_pair(l, r, logic) => "bvslt",
                _ => "bvult",
            };
            out.push_str(&format!("({op} "));
            serialize_term_ctx(l, logic, ctx, out);
            out.push(' ');
            serialize_term_ctx(r, logic, ctx, out);
            out.push(')');
        }
        SymFormula::Le(l, r) => {
            let ctx = pair_sort(l, r, logic);
            let op = match ctx {
                Some(SmtSort::Float32 | SmtSort::Float64) => "fp.leq",
                Some(SmtSort::SignedBitVec(_)) => "bvsle",
                Some(SmtSort::BitVec(_)) => "bvule",
                Some(SmtSort::Int) => "<=",
                _ if !logic.is_bv() => "<=",
                _ if is_signed_pair(l, r, logic) => "bvsle",
                _ => "bvule",
            };
            out.push_str(&format!("({op} "));
            serialize_term_ctx(l, logic, ctx, out);
            out.push(' ');
            serialize_term_ctx(r, logic, ctx, out);
            out.push(')');
        }
        SymFormula::Gt(l, r) => {
            let ctx = pair_sort(l, r, logic);
            let op = match ctx {
                Some(SmtSort::Float32 | SmtSort::Float64) => "fp.gt",
                Some(SmtSort::SignedBitVec(_)) => "bvsgt",
                Some(SmtSort::BitVec(_)) => "bvugt",
                Some(SmtSort::Int) => ">",
                _ if !logic.is_bv() => ">",
                _ if is_signed_pair(l, r, logic) => "bvsgt",
                _ => "bvugt",
            };
            out.push_str(&format!("({op} "));
            serialize_term_ctx(l, logic, ctx, out);
            out.push(' ');
            serialize_term_ctx(r, logic, ctx, out);
            out.push(')');
        }
        SymFormula::Ge(l, r) => {
            let ctx = pair_sort(l, r, logic);
            let op = match ctx {
                Some(SmtSort::Float32 | SmtSort::Float64) => "fp.geq",
                Some(SmtSort::SignedBitVec(_)) => "bvsge",
                Some(SmtSort::BitVec(_)) => "bvuge",
                Some(SmtSort::Int) => ">=",
                _ if !logic.is_bv() => ">=",
                _ if is_signed_pair(l, r, logic) => "bvsge",
                _ => "bvuge",
            };
            out.push_str(&format!("({op} "));
            serialize_term_ctx(l, logic, ctx, out);
            out.push(' ');
            serialize_term_ctx(r, logic, ctx, out);
            out.push(')');
        }
        SymFormula::Not(inner) => {
            out.push_str("(not ");
            serialize_formula(inner, logic, out);
            out.push(')');
        }
        SymFormula::And(clauses) => {
            if clauses.is_empty() {
                out.push_str("true");
            } else if clauses.len() == 1 {
                serialize_formula(&clauses[0], logic, out);
            } else {
                out.push_str("(and");
                for c in clauses {
                    out.push(' ');
                    serialize_formula(c, logic, out);
                }
                out.push(')');
            }
        }
        SymFormula::Or(clauses) => {
            if clauses.is_empty() {
                out.push_str("false");
            } else if clauses.len() == 1 {
                serialize_formula(&clauses[0], logic, out);
            } else {
                out.push_str("(or");
                for c in clauses {
                    out.push(' ');
                    serialize_formula(c, logic, out);
                }
                out.push(')');
            }
        }
        SymFormula::Implies(p, q) => {
            out.push_str("(=> ");
            serialize_formula(p, logic, out);
            out.push(' ');
            serialize_formula(q, logic, out);
            out.push(')');
        }
    }
}

#[inline]
fn mask_to_width(val: u64, width: u32) -> u64 {
    if width >= 64 {
        val
    } else if width == 0 {
        0
    } else {
        val & ((1u64 << width) - 1)
    }
}

pub fn serialize_term(t: &SymTerm, logic: SmtLogic, out: &mut String) {
    let ctx = infer_term_sort(t);
    serialize_term_ctx(t, logic, ctx, out);
}

fn emit_fp_bits(f64_bits: u64, fp_sort: SmtSort, out: &mut String) {
    if fp_sort == SmtSort::Float32 {
        let b32 = (f64::from_bits(f64_bits) as f32).to_bits();
        out.push_str(&format!("((_ to_fp 8 24) #x{b32:08x})"));
    } else {
        out.push_str(&format!("((_ to_fp 11 53) #x{f64_bits:016x})"));
    }
}

fn emit_coerced_non_fp_term(
    t: &SymTerm,
    native_sort: SmtSort,
    logic: SmtLogic,
    eb: u32,
    sb: u32,
    out: &mut String,
) {
    match native_sort {
        SmtSort::Float32 | SmtSort::Float64 | SmtSort::SignedBitVec(_) => {
            out.push_str(&format!("((_ to_fp {eb} {sb}) RNE "));
            serialize_term_non_float(t, logic, Some(native_sort), out);
            out.push(')');
        }
        SmtSort::BitVec(_) => {
            out.push_str(&format!("((_ to_fp_unsigned {eb} {sb}) RNE "));
            serialize_term_non_float(t, logic, Some(native_sort), out);
            out.push(')');
        }
        SmtSort::Int => {
            out.push_str(&format!("((_ to_fp {eb} {sb}) RNE (to_real "));
            serialize_term_non_float(t, logic, Some(SmtSort::Int), out);
            out.push_str("))");
        }
        _ => serialize_term_non_float(t, logic, Some(native_sort), out),
    }
}

fn serialize_term_as_float(t: &SymTerm, logic: SmtLogic, fp_sort: SmtSort, out: &mut String) {
    let (eb, sb): (u32, u32) = if fp_sort == SmtSort::Float32 {
        (8, 24)
    } else {
        (11, 53)
    };
    match t {
        SymTerm::Var(name, s) => {
            if *s == fp_sort {
                out.push_str(name);
            } else if s.is_float() {
                out.push_str(&format!("((_ to_fp {eb} {sb}) RNE {name})"));
            } else {
                emit_coerced_non_fp_term(t, *s, logic, eb, sb, out);
            }
        }
        SymTerm::ConstInt(n) => {
            if fp_sort == SmtSort::Float32 {
                let b32 = (*n as f32).to_bits();
                out.push_str(&format!("((_ to_fp 8 24) #x{b32:08x})"));
            } else {
                let b64 = (*n as f64).to_bits();
                out.push_str(&format!("((_ to_fp 11 53) #x{b64:016x})"));
            }
        }
        SymTerm::ConstBv(u, _) => {
            if fp_sort == SmtSort::Float32 {
                let b32 = (*u as f32).to_bits();
                out.push_str(&format!("((_ to_fp 8 24) #x{b32:08x})"));
            } else {
                let b64 = (*u as f64).to_bits();
                out.push_str(&format!("((_ to_fp 11 53) #x{b64:016x})"));
            }
        }
        SymTerm::SignedConstBv(raw, w) => {
            let shift = 64u32.saturating_sub(*w);
            let signed = if *w == 0 {
                0
            } else {
                ((*raw << shift) as i64) >> shift
            };
            if fp_sort == SmtSort::Float32 {
                let b32 = (signed as f32).to_bits();
                out.push_str(&format!("((_ to_fp 8 24) #x{b32:08x})"));
            } else {
                let b64 = (signed as f64).to_bits();
                out.push_str(&format!("((_ to_fp 11 53) #x{b64:016x})"));
            }
        }
        SymTerm::Add(l, r) | SymTerm::Sub(l, r) | SymTerm::Mul(l, r) | SymTerm::Div(l, r) => {
            let nat = combine_numeric_sorts(l, r);
            if let Some(ns) = nat {
                if !ns.is_float() && infer_var_sort(t).is_some() {
                    emit_coerced_non_fp_term(t, ns, logic, eb, sb, out);
                    return;
                }
            }
            let op = match t {
                SymTerm::Add(..) => "fp.add",
                SymTerm::Sub(..) => "fp.sub",
                SymTerm::Mul(..) => "fp.mul",
                _ => "fp.div",
            };
            out.push_str(&format!("({op} RNE "));
            serialize_term_as_float(l, logic, fp_sort, out);
            out.push(' ');
            serialize_term_as_float(r, logic, fp_sort, out);
            out.push(')');
        }
        SymTerm::Neg(e) => {
            out.push_str("(fp.neg ");
            serialize_term_as_float(e, logic, fp_sort, out);
            out.push(')');
        }
        SymTerm::Ite(c, t1, t2) => {
            out.push_str("(ite ");
            serialize_formula(c, logic, out);
            out.push(' ');
            serialize_term_as_float(t1, logic, fp_sort, out);
            out.push(' ');
            serialize_term_as_float(t2, logic, fp_sort, out);
            out.push(')');
        }
        SymTerm::FuncApp(name, args, ret_s) => {
            if args.is_empty() {
                if let Some(hex) = name.strip_prefix(FP64_CONST_PREFIX) {
                    let bits = u64::from_str_radix(hex, 16).unwrap_or(0);
                    emit_fp_bits(bits, fp_sort, out);
                    return;
                }
                if let Some(hex) = name.strip_prefix(FP32_CONST_PREFIX) {
                    let b32 = u32::from_str_radix(hex, 16).unwrap_or(0);
                    if fp_sort == SmtSort::Float32 {
                        out.push_str(&format!("((_ to_fp 8 24) #x{b32:08x})"));
                    } else {
                        let b64 = (f32::from_bits(b32) as f64).to_bits();
                        out.push_str(&format!("((_ to_fp 11 53) #x{b64:016x})"));
                    }
                    return;
                }
            }
            if *ret_s == fp_sort {
                serialize_term_non_float(t, logic, Some(*ret_s), out);
            } else if ret_s.is_float() {
                out.push_str(&format!("((_ to_fp {eb} {sb}) RNE "));
                serialize_term_non_float(t, logic, Some(*ret_s), out);
                out.push(')');
            } else {
                emit_coerced_non_fp_term(t, *ret_s, logic, eb, sb, out);
            }
        }
        _ => {
            let ns = infer_term_sort(t).unwrap_or(SmtSort::SignedBitVec(64));
            emit_coerced_non_fp_term(t, ns, logic, eb, sb, out);
        }
    }
}

fn serialize_term_ctx(t: &SymTerm, logic: SmtLogic, ctx_sort: Option<SmtSort>, out: &mut String) {
    if let Some(fp_sort) = ctx_sort.filter(SmtSort::is_float) {
        serialize_term_as_float(t, logic, fp_sort, out);
        return;
    }
    serialize_term_non_float(t, logic, ctx_sort, out);
}

fn serialize_term_non_float(
    t: &SymTerm,
    logic: SmtLogic,
    ctx_sort: Option<SmtSort>,
    out: &mut String,
) {
    let use_bv =
        ctx_sort.is_some_and(|s| s.is_bv_sort()) || (ctx_sort != Some(SmtSort::Int) && logic.is_bv());
    match t {
        SymTerm::Var(name, _) => out.push_str(name),
        SymTerm::ConstInt(n) => {
            if use_bv {
                let w = ctx_sort.and_then(|s| s.bit_width()).unwrap_or(64);
                let masked = mask_to_width(*n as u64, w);
                out.push_str(&format!("(_ bv{masked} {w})"));
            } else if *n < 0 {
                out.push_str(&format!("(- {})", n.unsigned_abs()));
            } else {
                out.push_str(&n.to_string());
            }
        }
        SymTerm::ConstBv(val, width) | SymTerm::SignedConstBv(val, width) => {
            let target_w = ctx_sort.and_then(|s| s.bit_width()).unwrap_or(*width);
            let masked = mask_to_width(*val, target_w);
            out.push_str(&format!("(_ bv{masked} {target_w})"));
        }
        SymTerm::ConstBool(b) => out.push_str(if *b { "true" } else { "false" }),
        SymTerm::Add(l, r) => {
            let sub_ctx = pair_sort(l, r, logic).or(ctx_sort);
            if let Some(fp_s) = sub_ctx.filter(SmtSort::is_float) {
                serialize_term_as_float(t, logic, fp_s, out);
                return;
            }
            let sub_bv = sub_ctx.is_some_and(|s| s.is_bv_sort()) || use_bv;
            let op = if sub_bv { "bvadd" } else { "+" };
            out.push_str(&format!("({op} "));
            serialize_term_ctx(l, logic, sub_ctx, out);
            out.push(' ');
            serialize_term_ctx(r, logic, sub_ctx, out);
            out.push(')');
        }
        SymTerm::Sub(l, r) => {
            let sub_ctx = pair_sort(l, r, logic).or(ctx_sort);
            if let Some(fp_s) = sub_ctx.filter(SmtSort::is_float) {
                serialize_term_as_float(t, logic, fp_s, out);
                return;
            }
            let sub_bv = sub_ctx.is_some_and(|s| s.is_bv_sort()) || use_bv;
            let op = if sub_bv { "bvsub" } else { "-" };
            out.push_str(&format!("({op} "));
            serialize_term_ctx(l, logic, sub_ctx, out);
            out.push(' ');
            serialize_term_ctx(r, logic, sub_ctx, out);
            out.push(')');
        }
        SymTerm::Mul(l, r) => {
            let sub_ctx = pair_sort(l, r, logic).or(ctx_sort);
            if let Some(fp_s) = sub_ctx.filter(SmtSort::is_float) {
                serialize_term_as_float(t, logic, fp_s, out);
                return;
            }
            let sub_bv = sub_ctx.is_some_and(|s| s.is_bv_sort()) || use_bv;
            let op = if sub_bv { "bvmul" } else { "*" };
            out.push_str(&format!("({op} "));
            serialize_term_ctx(l, logic, sub_ctx, out);
            out.push(' ');
            serialize_term_ctx(r, logic, sub_ctx, out);
            out.push(')');
        }
        SymTerm::Div(l, r) => {
            let sub_ctx = pair_sort(l, r, logic).or(ctx_sort);
            if let Some(fp_s) = sub_ctx.filter(SmtSort::is_float) {
                serialize_term_as_float(t, logic, fp_s, out);
                return;
            }
            let sub_bv = sub_ctx.is_some_and(|s| s.is_bv_sort()) || use_bv;
            let op = if !sub_bv {
                "div"
            } else if sub_ctx.map(|s| s.is_signed_bv()).unwrap_or(false) {
                "bvsdiv"
            } else {
                "bvudiv"
            };
            out.push_str(&format!("({op} "));
            serialize_term_ctx(l, logic, sub_ctx, out);
            out.push(' ');
            serialize_term_ctx(r, logic, sub_ctx, out);
            out.push(')');
        }
        SymTerm::Mod(l, r) => {
            let sub_ctx = pair_sort(l, r, logic).or(ctx_sort);
            let sub_bv = sub_ctx.is_some_and(|s| s.is_bv_sort()) || use_bv;
            let op = if !sub_bv {
                "mod"
            } else if sub_ctx.map(|s| s.is_signed_bv()).unwrap_or(false) {
                "bvsrem"
            } else {
                "bvurem"
            };
            out.push_str(&format!("({op} "));
            serialize_term_ctx(l, logic, sub_ctx, out);
            out.push(' ');
            serialize_term_ctx(r, logic, sub_ctx, out);
            out.push(')');
        }
        SymTerm::Neg(e) => {
            let sub_ctx = infer_term_sort(e).or(ctx_sort);
            if let Some(fp_s) = sub_ctx.filter(SmtSort::is_float) {
                serialize_term_as_float(t, logic, fp_s, out);
                return;
            }
            let sub_bv = sub_ctx.is_some_and(|s| s.is_bv_sort()) || use_bv;
            let op = if sub_bv { "bvneg" } else { "-" };
            out.push_str(&format!("({op} "));
            serialize_term_ctx(e, logic, sub_ctx, out);
            out.push(')');
        }
        SymTerm::BitAnd(l, r) => {
            let sub_ctx = pair_sort(l, r, logic).or(ctx_sort);
            out.push_str("(bvand ");
            serialize_term_ctx(l, logic, sub_ctx, out);
            out.push(' ');
            serialize_term_ctx(r, logic, sub_ctx, out);
            out.push(')');
        }
        SymTerm::BitOr(l, r) => {
            let sub_ctx = pair_sort(l, r, logic).or(ctx_sort);
            out.push_str("(bvor ");
            serialize_term_ctx(l, logic, sub_ctx, out);
            out.push(' ');
            serialize_term_ctx(r, logic, sub_ctx, out);
            out.push(')');
        }
        SymTerm::BitXor(l, r) => {
            let sub_ctx = pair_sort(l, r, logic).or(ctx_sort);
            out.push_str("(bvxor ");
            serialize_term_ctx(l, logic, sub_ctx, out);
            out.push(' ');
            serialize_term_ctx(r, logic, sub_ctx, out);
            out.push(')');
        }
        SymTerm::BitNot(e) => {
            let sub_ctx = infer_term_sort(e).or(ctx_sort);
            out.push_str("(bvnot ");
            serialize_term_ctx(e, logic, sub_ctx, out);
            out.push(')');
        }
        SymTerm::Shl(l, r) => {
            let sub_ctx = pair_sort(l, r, logic).or(ctx_sort);
            out.push_str("(bvshl ");
            serialize_term_ctx(l, logic, sub_ctx, out);
            out.push(' ');
            serialize_term_ctx(r, logic, sub_ctx, out);
            out.push(')');
        }
        SymTerm::Shr(l, r) => {
            let sub_ctx = pair_sort(l, r, logic).or(ctx_sort);
            let op = if sub_ctx.map(|s| s.is_signed_bv()).unwrap_or(false) {
                "bvashr"
            } else {
                "bvlshr"
            };
            out.push_str(&format!("({op} "));
            serialize_term_ctx(l, logic, sub_ctx, out);
            out.push(' ');
            serialize_term_ctx(r, logic, sub_ctx, out);
            out.push(')');
        }
        SymTerm::Ite(c, t1, t2) => {
            let sub_ctx = pair_sort(t1, t2, logic).or(ctx_sort);
            if let Some(fp_s) = sub_ctx.filter(SmtSort::is_float) {
                serialize_term_as_float(t, logic, fp_s, out);
                return;
            }
            out.push_str("(ite ");
            serialize_formula(c, logic, out);
            out.push(' ');
            serialize_term_ctx(t1, logic, sub_ctx, out);
            out.push(' ');
            serialize_term_ctx(t2, logic, sub_ctx, out);
            out.push(')');
        }
        SymTerm::FuncApp(name, args, _) => {
            if args.is_empty() {
                if let Some(hex) = name.strip_prefix(FP64_CONST_PREFIX) {
                    let bits = u64::from_str_radix(hex, 16).unwrap_or(0);
                    emit_fp_bits(bits, SmtSort::Float64, out);
                    return;
                }
                if let Some(hex) = name.strip_prefix(FP32_CONST_PREFIX) {
                    let b32 = u32::from_str_radix(hex, 16).unwrap_or(0);
                    out.push_str(&format!("((_ to_fp 8 24) #x{b32:08x})"));
                    return;
                }
            }
            if name == FP_IS_NAN_FN && args.len() == 1 {
                let s = infer_term_sort(&args[0])
                    .filter(SmtSort::is_float)
                    .unwrap_or(SmtSort::Float64);
                out.push_str("(fp.isNaN ");
                serialize_term_ctx(&args[0], logic, Some(s), out);
                out.push(')');
            } else if name == FP_IS_INF_FN && args.len() == 1 {
                let s = infer_term_sort(&args[0])
                    .filter(SmtSort::is_float)
                    .unwrap_or(SmtSort::Float64);
                out.push_str("(fp.isInfinite ");
                serialize_term_ctx(&args[0], logic, Some(s), out);
                out.push(')');
            } else if name == SMT_SSA_EQ_FN && args.len() == 2 {
                let sub = pair_sort(&args[0], &args[1], logic);
                out.push_str("(= ");
                serialize_term_ctx(&args[0], logic, sub, out);
                out.push(' ');
                serialize_term_ctx(&args[1], logic, sub, out);
                out.push(')');
            } else if name == "__smt_select" && args.len() == 2 {
                let arr_s = infer_term_sort(&args[0]).unwrap_or(SmtSort::ArrayBv64);
                out.push_str("(select ");
                serialize_term_ctx(&args[0], logic, Some(arr_s), out);
                out.push(' ');
                serialize_term_ctx(&args[1], logic, Some(SmtSort::BitVec(64)), out);
                out.push(')');
            } else if name == "__smt_store" && args.len() == 3 {
                let arr_s = infer_term_sort(&args[0]).unwrap_or(SmtSort::ArrayBv64);
                let elem_s = arr_s
                    .array_elem_sort()
                    .or_else(|| infer_term_sort(&args[2]))
                    .unwrap_or(SmtSort::BitVec(64));
                out.push_str("(store ");
                serialize_term_ctx(&args[0], logic, Some(arr_s), out);
                out.push(' ');
                serialize_term_ctx(&args[1], logic, Some(SmtSort::BitVec(64)), out);
                out.push(' ');
                serialize_term_ctx(&args[2], logic, Some(elem_s), out);
                out.push(')');
            } else if name == BV_ZEXT_8_TO_64_FN && args.len() == 1 {
                if use_bv {
                    out.push_str("((_ zero_extend 56) ");
                    serialize_term_non_float(&args[0], logic, Some(SmtSort::BitVec(8)), out);
                    out.push(')');
                } else {
                    serialize_term_non_float(&args[0], logic, Some(SmtSort::Int), out);
                }
            } else if name == BV_TRUNC_64_TO_8_FN && args.len() == 1 {
                if use_bv {
                    out.push_str("((_ extract 7 0) ");
                    serialize_term_non_float(&args[0], logic, Some(SmtSort::BitVec(64)), out);
                    out.push(')');
                } else {
                    out.push_str("(mod ");
                    serialize_term_non_float(&args[0], logic, Some(SmtSort::Int), out);
                    out.push_str(" 256)");
                }
            } else if name == "__bv64_unsigned" && args.len() == 1 {
                serialize_term_ctx(&args[0], logic, Some(SmtSort::BitVec(64)), out);
            } else if name == FP_ABS_FN && args.len() == 1 {
                let s = infer_term_sort(&args[0])
                    .filter(SmtSort::is_float)
                    .or_else(|| ctx_sort.filter(SmtSort::is_float))
                    .unwrap_or(SmtSort::Float64);
                out.push_str("(fp.abs ");
                serialize_term_ctx(&args[0], logic, Some(s), out);
                out.push(')');
            } else if (name == FP_MIN_FN || name == FP_MAX_FN) && args.len() == 2 {
                let s = combine_numeric_sorts(&args[0], &args[1])
                    .filter(SmtSort::is_float)
                    .or_else(|| ctx_sort.filter(SmtSort::is_float))
                    .unwrap_or(SmtSort::Float64);
                let op = if name == FP_MIN_FN { "fp.min" } else { "fp.max" };
                out.push_str(&format!("({op} "));
                serialize_term_ctx(&args[0], logic, Some(s), out);
                out.push(' ');
                serialize_term_ctx(&args[1], logic, Some(s), out);
                out.push(')');
            } else if name == FP_FLOOR_FN && args.len() == 1 {
                let s = infer_term_sort(&args[0])
                    .filter(SmtSort::is_float)
                    .or_else(|| ctx_sort.filter(SmtSort::is_float))
                    .unwrap_or(SmtSort::Float64);
                out.push_str("(fp.roundToIntegral RTN ");
                serialize_term_ctx(&args[0], logic, Some(s), out);
                out.push(')');
            } else if name == FP_SQRT_FN && args.len() == 1 {
                let s = infer_term_sort(&args[0])
                    .filter(SmtSort::is_float)
                    .or_else(|| ctx_sort.filter(SmtSort::is_float))
                    .unwrap_or(SmtSort::Float64);
                out.push_str("(fp.sqrt RNE ");
                serialize_term_ctx(&args[0], logic, Some(s), out);
                out.push(')');
            } else if name == FP_FMA_FN && args.len() == 3 {
                let s = infer_term_sort(&args[0])
                    .filter(SmtSort::is_float)
                    .or_else(|| ctx_sort.filter(SmtSort::is_float))
                    .unwrap_or(SmtSort::Float64);
                out.push_str("(fp.fma RNE ");
                serialize_term_ctx(&args[0], logic, Some(s), out);
                out.push(' ');
                serialize_term_ctx(&args[1], logic, Some(s), out);
                out.push(' ');
                serialize_term_ctx(&args[2], logic, Some(s), out);
                out.push(')');
            } else if name == FP_F64_TO_F32_FN && args.len() == 1 {
                out.push_str("((_ to_fp 8 24) RNE ");
                serialize_term_ctx(&args[0], logic, Some(SmtSort::Float64), out);
                out.push(')');
            } else if name == FP_F32_TO_F64_FN && args.len() == 1 {
                out.push_str("((_ to_fp 11 53) RNE ");
                serialize_term_ctx(&args[0], logic, Some(SmtSort::Float32), out);
                out.push(')');
            } else if name == FP_I64_TO_F64_FN && args.len() == 1 {
                let s = infer_term_sort(&args[0]).unwrap_or(SmtSort::SignedBitVec(64));
                emit_coerced_non_fp_term(&args[0], s, logic, 11, 53, out);
            } else if name == FP_I32_TO_F64_FN && args.len() == 1 {
                let s = infer_term_sort(&args[0]).unwrap_or(SmtSort::SignedBitVec(32));
                emit_coerced_non_fp_term(&args[0], s, logic, 11, 53, out);
            } else if name == FP_U32_TO_F64_FN && args.len() == 1 {
                out.push_str("((_ to_fp_unsigned 11 53) RNE ");
                serialize_term_non_float(&args[0], logic, Some(SmtSort::BitVec(32)), out);
                out.push(')');
            } else if name == FP_U64_TO_F64_FN && args.len() == 1 {
                out.push_str("((_ to_fp_unsigned 11 53) RNE ");
                serialize_term_non_float(&args[0], logic, Some(SmtSort::BitVec(64)), out);
                out.push(')');
            } else if name == FP_I64_TO_F32_FN && args.len() == 1 {
                let s = infer_term_sort(&args[0]).unwrap_or(SmtSort::SignedBitVec(64));
                emit_coerced_non_fp_term(&args[0], s, logic, 8, 24, out);
            } else if name == FP_I32_TO_F32_FN && args.len() == 1 {
                let s = infer_term_sort(&args[0]).unwrap_or(SmtSort::SignedBitVec(32));
                emit_coerced_non_fp_term(&args[0], s, logic, 8, 24, out);
            } else if name == FP_U32_TO_F32_FN && args.len() == 1 {
                out.push_str("((_ to_fp_unsigned 8 24) RNE ");
                serialize_term_non_float(&args[0], logic, Some(SmtSort::BitVec(32)), out);
                out.push(')');
            } else if name == FP_U64_TO_F32_FN && args.len() == 1 {
                out.push_str("((_ to_fp_unsigned 8 24) RNE ");
                serialize_term_non_float(&args[0], logic, Some(SmtSort::BitVec(64)), out);
                out.push(')');
            } else if name == BV_ZEXT_32_TO_64_FN && args.len() == 1 {
                if use_bv {
                    out.push_str("((_ zero_extend 32) ");
                    serialize_term_non_float(&args[0], logic, Some(SmtSort::BitVec(32)), out);
                    out.push(')');
                } else {
                    serialize_term_non_float(&args[0], logic, Some(SmtSort::Int), out);
                }
            } else if name == BV_SEXT_32_TO_64_FN && args.len() == 1 {
                if use_bv {
                    out.push_str("((_ sign_extend 32) ");
                    serialize_term_non_float(&args[0], logic, Some(SmtSort::SignedBitVec(32)), out);
                    out.push(')');
                } else {
                    serialize_term_non_float(&args[0], logic, Some(SmtSort::Int), out);
                }
            } else if name == BV_TRUNC_64_TO_32_FN && args.len() == 1 {
                if use_bv {
                    out.push_str("((_ extract 31 0) ");
                    serialize_term_non_float(&args[0], logic, Some(SmtSort::BitVec(64)), out);
                    out.push(')');
                } else {
                    out.push_str("(mod ");
                    serialize_term_non_float(&args[0], logic, Some(SmtSort::Int), out);
                    out.push_str(" 4294967296)");
                }
            } else if name == BV_REINTERP_64_FN && args.len() == 1 {
                let target_ctx = ctx_sort.unwrap_or(SmtSort::BitVec(64));
                serialize_term_non_float(&args[0], logic, Some(target_ctx), out);
            } else if name == FP_F32_TO_U32_SAT_FN && args.len() == 1 {
                let mut x_s = String::new();
                serialize_term_ctx(&args[0], logic, Some(SmtSort::Float32), &mut x_s);
                out.push_str(&format!(
                    "(let ((__sat_x {x_s})) (ite (or (fp.isNaN __sat_x) (fp.leq __sat_x (_ +zero 8 24))) #x00000000 (ite (fp.geq __sat_x ((_ to_fp 8 24) #x4f800000)) #xffffffff ((_ fp.to_ubv 32) RTZ __sat_x))))"
                ));
            } else if name == FP_F32_TO_U64_SAT_FN && args.len() == 1 {
                let mut x_s = String::new();
                serialize_term_ctx(&args[0], logic, Some(SmtSort::Float32), &mut x_s);
                out.push_str(&format!(
                    "(let ((__sat_x {x_s})) (ite (or (fp.isNaN __sat_x) (fp.leq __sat_x (_ +zero 8 24))) #x0000000000000000 (ite (fp.geq __sat_x ((_ to_fp 8 24) #x5f800000)) #xffffffffffffffff ((_ fp.to_ubv 64) RTZ __sat_x))))"
                ));
            } else if name == FP_F32_TO_I64_SAT_FN && args.len() == 1 {
                let mut x_s = String::new();
                serialize_term_ctx(&args[0], logic, Some(SmtSort::Float32), &mut x_s);
                out.push_str(&format!(
                    "(let ((__sat_x {x_s})) (ite (fp.isNaN __sat_x) #x0000000000000000 (ite (fp.leq __sat_x ((_ to_fp 8 24) #xdf000000)) #x8000000000000000 (ite (fp.geq __sat_x ((_ to_fp 8 24) #x5f000000)) #x7fffffffffffffff ((_ fp.to_sbv 64) RTZ __sat_x)))))"
                ));
            } else if name == FP_F64_TO_U32_SAT_FN && args.len() == 1 {
                let mut x_s = String::new();
                serialize_term_ctx(&args[0], logic, Some(SmtSort::Float64), &mut x_s);
                out.push_str(&format!(
                    "(let ((__sat_x {x_s})) (ite (or (fp.isNaN __sat_x) (fp.leq __sat_x (_ +zero 11 53))) #x00000000 (ite (fp.geq __sat_x ((_ to_fp 11 53) #x41f0000000000000)) #xffffffff ((_ fp.to_ubv 32) RTZ __sat_x))))"
                ));
            } else if name == FP_F64_TO_U64_SAT_FN && args.len() == 1 {
                let mut x_s = String::new();
                serialize_term_ctx(&args[0], logic, Some(SmtSort::Float64), &mut x_s);
                out.push_str(&format!(
                    "(let ((__sat_x {x_s})) (ite (or (fp.isNaN __sat_x) (fp.leq __sat_x (_ +zero 11 53))) #x0000000000000000 (ite (fp.geq __sat_x ((_ to_fp 11 53) #x43f0000000000000)) #xffffffffffffffff ((_ fp.to_ubv 64) RTZ __sat_x))))"
                ));
            } else if name == FP_F64_TO_I64_SAT_FN && args.len() == 1 {
                let mut x_s = String::new();
                serialize_term_ctx(&args[0], logic, Some(SmtSort::Float64), &mut x_s);
                out.push_str(&format!(
                    "(let ((__sat_x {x_s})) (ite (fp.isNaN __sat_x) #x0000000000000000 (ite (fp.leq __sat_x ((_ to_fp 11 53) #xc3e0000000000000)) #x8000000000000000 (ite (fp.geq __sat_x ((_ to_fp 11 53) #x43e0000000000000)) #x7fffffffffffffff ((_ fp.to_sbv 64) RTZ __sat_x)))))"
                ));
            } else if name == FP64_STEP_ENV_FN && args.len() == 2 {
                let base_u = match &args[0] {
                    SymTerm::ConstBv(v, _) => *v,
                    _ => 0x42d0_0000_0000_0000,
                };
                out.push_str(&format!("((_ to_fp 11 53) (bvadd #x{base_u:016x} (bvshl "));
                serialize_term_non_float(&args[1], logic, Some(SmtSort::BitVec(64)), out);
                out.push_str(" #x000000000000001a)))");
            } else if name == FP32_STEP_ENV_FN && args.len() == 2 {
                let base_u = match &args[0] {
                    SymTerm::ConstBv(v, _) => *v as u32,
                    _ => 0x4f00_0000,
                };
                out.push_str(&format!("((_ to_fp 8 24) (bvadd #x{base_u:08x} ((_ extract 31 0) "));
                serialize_term_non_float(&args[1], logic, Some(SmtSort::BitVec(64)), out);
                out.push_str(")))");
            } else if name == "#x0000000000010000" && args.is_empty() {
                if use_bv {
                    out.push_str("#x0000000000010000");
                } else {
                    out.push_str(&LINEAR_MEM_MAX_WORDS.to_string());
                }
            } else if args.is_empty() {
                out.push_str(name);
            } else {
                out.push('(');
                out.push_str(name);
                for arg in args {
                    out.push(' ');
                    let arg_ctx = infer_term_sort(arg).or(ctx_sort);
                    serialize_term_ctx(arg, logic, arg_ctx, out);
                }
                out.push(')');
            }
        }
    }
}

fn fp_const_from_f64(val: f64, fp_sort: SmtSort) -> SymTerm {
    if fp_sort == SmtSort::Float32 {
        fp32_const_term((val as f32).to_bits())
    } else {
        fp64_const_term(val.to_bits())
    }
}

fn extract_const_f64_term(t: &SymTerm) -> Option<f64> {
    if infer_var_sort(t).is_some() {
        return None;
    }
    match t {
        SymTerm::FuncApp(name, args, _) if args.is_empty() => {
            if let Some(hex) = name.strip_prefix(FP64_CONST_PREFIX) {
                let v = f64::from_bits(u64::from_str_radix(hex, 16).ok()?);
                return v.is_finite().then_some(v);
            }
            if let Some(hex) = name.strip_prefix(FP32_CONST_PREFIX) {
                let v = f32::from_bits(u32::from_str_radix(hex, 16).ok()?) as f64;
                return v.is_finite().then_some(v);
            }
            None
        }
        SymTerm::Neg(inner) => extract_const_f64_term(inner).map(|v| -v),
        SymTerm::ConstInt(n) => Some(*n as f64),
        SymTerm::ConstBv(u, _) => Some(*u as f64),
        SymTerm::SignedConstBv(raw, w) => {
            let shift = 64u32.saturating_sub(*w);
            let signed = if *w == 0 {
                0
            } else {
                ((*raw << shift) as i64) >> shift
            };
            Some(signed as f64)
        }
        _ => None,
    }
}

fn count_float_nonlinear_ops_term(t: &SymTerm, mul_cnt: &mut usize, div_cnt: &mut usize) {
    match t {
        SymTerm::Mul(l, r) => {
            if combine_numeric_sorts(l, r).is_some_and(|s| s.is_float()) {
                *mul_cnt += 1;
            }
            count_float_nonlinear_ops_term(l, mul_cnt, div_cnt);
            count_float_nonlinear_ops_term(r, mul_cnt, div_cnt);
        }
        SymTerm::Div(l, r) => {
            if combine_numeric_sorts(l, r).is_some_and(|s| s.is_float()) {
                *div_cnt += 1;
            }
            count_float_nonlinear_ops_term(l, mul_cnt, div_cnt);
            count_float_nonlinear_ops_term(r, mul_cnt, div_cnt);
        }
        SymTerm::Add(l, r)
        | SymTerm::Sub(l, r)
        | SymTerm::Mod(l, r)
        | SymTerm::BitAnd(l, r)
        | SymTerm::BitOr(l, r)
        | SymTerm::BitXor(l, r)
        | SymTerm::Shl(l, r)
        | SymTerm::Shr(l, r) => {
            count_float_nonlinear_ops_term(l, mul_cnt, div_cnt);
            count_float_nonlinear_ops_term(r, mul_cnt, div_cnt);
        }
        SymTerm::Neg(e) | SymTerm::BitNot(e) => count_float_nonlinear_ops_term(e, mul_cnt, div_cnt),
        SymTerm::Ite(c, t1, t2) => {
            count_float_nonlinear_ops_formula(c, mul_cnt, div_cnt);
            count_float_nonlinear_ops_term(t1, mul_cnt, div_cnt);
            count_float_nonlinear_ops_term(t2, mul_cnt, div_cnt);
        }
        SymTerm::FuncApp(name, args, ret_s) => {
            if matches!(
                name.as_str(),
                FP_FMA_FN
                    | FP_SQRT_FN
                    | FP_FLOOR_FN
                    | FP_F64_TO_F32_FN
                    | FP_F32_TO_F64_FN
                    | FP_I64_TO_F64_FN
                    | FP_U32_TO_F32_FN
                    | FP_U64_TO_F32_FN
                    | FP_U64_TO_F64_FN
                    | "__axiom_sin_f64"
                    | "__axiom_sin_f32"
                    | "__axiom_cos_f64"
                    | "__axiom_cos_f32"
                    | "__axiom_exp_f64"
                    | "__axiom_exp_f32"
                    | "__axiom_rsqrt_f64"
                    | "__axiom_rsqrt_f32"
                    | "__axiom_slice_load_f32"
                    | "__axiom_slice_load_f64"
            ) || (name == "__smt_select" && ret_s.is_float())
            {
                *mul_cnt += 1;
            }
            for a in args {
                count_float_nonlinear_ops_term(a, mul_cnt, div_cnt);
            }
        }
        _ => {}
    }
}

fn count_float_nonlinear_ops_formula(f: &SymFormula, mul_cnt: &mut usize, div_cnt: &mut usize) {
    match f {
        SymFormula::True | SymFormula::False => {}
        SymFormula::Eq(l, r)
        | SymFormula::Neq(l, r)
        | SymFormula::Lt(l, r)
        | SymFormula::Le(l, r)
        | SymFormula::Gt(l, r)
        | SymFormula::Ge(l, r) => {
            count_float_nonlinear_ops_term(l, mul_cnt, div_cnt);
            count_float_nonlinear_ops_term(r, mul_cnt, div_cnt);
        }
        SymFormula::Not(inner) => count_float_nonlinear_ops_formula(inner, mul_cnt, div_cnt),
        SymFormula::And(cs) | SymFormula::Or(cs) => {
            for c in cs {
                count_float_nonlinear_ops_formula(c, mul_cnt, div_cnt);
            }
        }
        SymFormula::Implies(p, q) => {
            count_float_nonlinear_ops_formula(p, mul_cnt, div_cnt);
            count_float_nonlinear_ops_formula(q, mul_cnt, div_cnt);
        }
    }
}

fn collect_pre_var_bounds(
    f: &SymFormula,
    raw_lo: &mut BTreeMap<String, (SmtSort, f64)>,
    raw_hi: &mut BTreeMap<String, (SmtSort, f64)>,
) {
    let mut upd_lo = |name: &str, sort: SmtSort, val: f64| {
        raw_lo
            .entry(name.to_string())
            .and_modify(|(_, cur)| {
                if val > *cur {
                    *cur = val;
                }
            })
            .or_insert((sort, val));
    };
    let mut upd_hi = |name: &str, sort: SmtSort, val: f64| {
        raw_hi
            .entry(name.to_string())
            .and_modify(|(_, cur)| {
                if val < *cur {
                    *cur = val;
                }
            })
            .or_insert((sort, val));
    };

    match f {
        SymFormula::And(cs) => {
            for c in cs {
                collect_pre_var_bounds(c, raw_lo, raw_hi);
            }
        }
        SymFormula::Ge(l, r) | SymFormula::Gt(l, r) => {
            if let SymTerm::Var(v, s) = l {
                if s.is_float() || matches!(s, SmtSort::SignedBitVec(_)) {
                    if let Some(c) = extract_const_f64_term(r) {
                        upd_lo(v, *s, c);
                    }
                }
            } else if let SymTerm::Var(v, s) = r {
                if s.is_float() || matches!(s, SmtSort::SignedBitVec(_)) {
                    if let Some(c) = extract_const_f64_term(l) {
                        upd_hi(v, *s, c);
                    }
                }
            }
        }
        SymFormula::Le(l, r) | SymFormula::Lt(l, r) => {
            if let SymTerm::Var(v, s) = l {
                if s.is_float() || matches!(s, SmtSort::SignedBitVec(_)) {
                    if let Some(c) = extract_const_f64_term(r) {
                        upd_hi(v, *s, c);
                    }
                } else if matches!(s, SmtSort::BitVec(_)) {
                    if let SymTerm::ConstBv(u, _) = r {
                        upd_lo(v, *s, 0.0);
                        upd_hi(v, *s, *u as f64);
                    }
                }
            } else if let SymTerm::Var(v, s) = r {
                if s.is_float() || matches!(s, SmtSort::SignedBitVec(_)) {
                    if let Some(c) = extract_const_f64_term(l) {
                        upd_lo(v, *s, c);
                    }
                }
            }
        }
        SymFormula::Eq(l, r) => {
            if let SymTerm::Var(v, s) = l {
                if s.is_float() || s.is_bv_sort() {
                    if let Some(c) = extract_const_f64_term(r) {
                        upd_lo(v, *s, c);
                        upd_hi(v, *s, c);
                    }
                }
            } else if let SymTerm::Var(v, s) = r {
                if s.is_float() || s.is_bv_sort() {
                    if let Some(c) = extract_const_f64_term(l) {
                        upd_lo(v, *s, c);
                        upd_hi(v, *s, c);
                    }
                }
            }
        }
        _ => {}
    }
}

fn eval_fp_corner_op(op: char, a: f64, b: f64, fp_sort: SmtSort) -> f64 {
    if fp_sort == SmtSort::Float32 {
        let af = a as f32;
        let bf = b as f32;
        let rf = match op {
            '+' => af + bf,
            '-' => af - bf,
            '*' => af * bf,
            '/' => af / bf,
            _ => f32::NAN,
        };
        rf as f64
    } else {
        match op {
            '+' => a + b,
            '-' => a - b,
            '*' => a * b,
            '/' => a / b,
            _ => f64::NAN,
        }
    }
}

fn floor_pow2_pos_fp(x: f64, fp_sort: SmtSort) -> f64 {
    if fp_sort == SmtSort::Float32 {
        let xf = x as f32;
        if !xf.is_finite() || xf < f32::MIN_POSITIVE {
            return x;
        }
        f32::from_bits(xf.to_bits() & 0x7f80_0000) as f64
    } else {
        if !x.is_finite() || x < f64::MIN_POSITIVE {
            return x;
        }
        f64::from_bits(x.to_bits() & 0x7ff0_0000_0000_0000)
    }
}

fn ceil_pow2_pos_fp(x: f64, fp_sort: SmtSort) -> f64 {
    if fp_sort == SmtSort::Float32 {
        let xf = x as f32;
        if !xf.is_finite() || xf <= 0.0 {
            return x;
        }
        if xf < f32::MIN_POSITIVE {
            return f32::MIN_POSITIVE as f64;
        }
        let bits = xf.to_bits();
        let exp = (bits >> 23) & 0xff;
        let mant = bits & 0x007f_ffff;
        if mant == 0 {
            xf as f64
        } else if exp < 0xfe {
            f32::from_bits((exp + 1) << 23) as f64
        } else {
            xf as f64
        }
    } else {
        if !x.is_finite() || x <= 0.0 {
            return x;
        }
        if x < f64::MIN_POSITIVE {
            return f64::MIN_POSITIVE;
        }
        let bits = x.to_bits();
        let exp = (bits >> 52) & 0x7ff;
        let mant = bits & 0x000f_ffff_ffff_ffff;
        if mant == 0 {
            x
        } else if exp < 0x7fe {
            f64::from_bits((exp + 1) << 52)
        } else {
            x
        }
    }
}

fn widen_fp_interval_pow2(lo: f64, hi: f64, fp_sort: SmtSort) -> (f64, f64) {
    let w_lo = if lo == 0.0 {
        0.0
    } else if lo > 0.0 {
        floor_pow2_pos_fp(lo, fp_sort)
    } else {
        -ceil_pow2_pos_fp(-lo, fp_sort)
    };
    let w_hi = if hi == 0.0 {
        0.0
    } else if hi > 0.0 {
        ceil_pow2_pos_fp(hi, fp_sort)
    } else {
        -floor_pow2_pos_fp(-hi, fp_sort)
    };
    (w_lo, w_hi)
}

fn post_only_checks_finiteness_or_reflexivity(f: &SymFormula) -> bool {
    match f {
        SymFormula::True | SymFormula::False => true,
        SymFormula::Eq(SymTerm::FuncApp(name, args, _), SymTerm::ConstBool(true))
            if (name == FP_IS_NAN_FN || name == FP_IS_INF_FN) && args.len() == 1 =>
        {
            true
        }
        SymFormula::Eq(l, r) if l == r => true,
        SymFormula::Not(inner) => post_only_checks_finiteness_or_reflexivity(inner),
        SymFormula::And(cs) | SymFormula::Or(cs) => {
            cs.iter().all(post_only_checks_finiteness_or_reflexivity)
        }
        SymFormula::Implies(_, q) => post_only_checks_finiteness_or_reflexivity(q),
        _ => false,
    }
}

fn build_step_vc(decls: Vec<(String, SmtSort)>, pre: SymFormula, post: SymFormula) -> VerificationCondition {
    let formula = attach_intrinsic_uf_axioms(pre.implies(post));
    let smt_script = emit_smtlib2_query(SmtLogic::All, &decls, &formula);
    let digest = *blake3::hash(smt_script.as_bytes()).as_bytes();
    VerificationCondition {
        func_name: "__fp_interval_lemma".into(),
        obligation_name: "__fp_interval_lemma".into(),
        clause_index: 0,
        clause_description: "Z3-certified 1-step IEEE-754 interval lemma".into(),
        logic: SmtLogic::All,
        declarations: decls,
        formula,
        smt_lib2: smt_script,
        blake3_digest: digest,
    }
}

fn certify_fp_term_interval(
    t: &SymTerm,
    fp_sort: SmtSort,
    var_bounds: &BTreeMap<String, (SmtSort, f64, f64)>,
    widen_pow2: bool,
    seen_digests: &mut BTreeSet<[u8; 32]>,
    lemma_vcs: &mut Vec<VerificationCondition>,
) -> Option<(f64, f64)> {
    if let Some(c) = extract_const_f64_term(t) {
        let rounded = if fp_sort == SmtSort::Float32 {
            (c as f32) as f64
        } else {
            c
        };
        return rounded.is_finite().then_some((rounded, rounded));
    }
    match t {
        SymTerm::Var(name, s) => {
            let (vs, lo, hi) = *var_bounds.get(name)?;
            if vs == fp_sort {
                if widen_pow2 {
                    let (w_lo, w_hi) = widen_fp_interval_pow2(lo, hi, fp_sort);
                    if (w_lo.to_bits(), w_hi.to_bits()) != (lo.to_bits(), hi.to_bits()) {
                        let va = SymTerm::Var("__iv_w".into(), fp_sort);
                        let pre = fp_is_finite_formula(va.clone())
                            .and(SymFormula::Ge(va.clone(), fp_const_from_f64(lo, fp_sort)))
                            .and(SymFormula::Le(va.clone(), fp_const_from_f64(hi, fp_sort)));
                        let post = fp_is_finite_formula(va.clone())
                            .and(SymFormula::Ge(va.clone(), fp_const_from_f64(w_lo, fp_sort)))
                            .and(SymFormula::Le(va, fp_const_from_f64(w_hi, fp_sort)));
                        let step = build_step_vc(vec![("__iv_w".into(), fp_sort)], pre, post);
                        if seen_digests.insert(step.blake3_digest) {
                            lemma_vcs.push(step);
                        }
                    }
                    Some((w_lo, w_hi))
                } else {
                    Some((lo, hi))
                }
            } else if matches!(vs, SmtSort::BitVec(w) if w == 64) && *s == vs {
                let (_, eff_hi) = if widen_pow2 {
                    widen_fp_interval_pow2(0.0, hi, fp_sort)
                } else {
                    (0.0, hi)
                };
                let u_var = SymTerm::Var("__iv_u".into(), vs);
                let hi_u = hi as u64;
                let pre = SymFormula::Le(u_var.clone(), SymTerm::ConstBv(hi_u, 64));
                let lo_t = fp_const_from_f64(0.0, fp_sort);
                let hi_t = fp_const_from_f64(eff_hi, fp_sort);
                let post = fp_is_finite_formula(u_var.clone())
                    .and(SymFormula::Ge(u_var.clone(), lo_t))
                    .and(SymFormula::Le(u_var, hi_t));
                let step = build_step_vc(vec![("__iv_u".into(), vs)], pre, post);
                if seen_digests.insert(step.blake3_digest) {
                    lemma_vcs.push(step);
                }
                Some((0.0, eff_hi))
            } else {
                None
            }
        }
        SymTerm::Neg(inner) => {
            let (lo, hi) = certify_fp_term_interval(
                inner,
                fp_sort,
                var_bounds,
                widen_pow2,
                seen_digests,
                lemma_vcs,
            )?;
            Some((-hi, -lo))
        }
        SymTerm::Ite(_cond, t1, t2) => {
            let (l1, u1) = certify_fp_term_interval(
                t1,
                fp_sort,
                var_bounds,
                widen_pow2,
                seen_digests,
                lemma_vcs,
            )?;
            let (l2, u2) = certify_fp_term_interval(
                t2,
                fp_sort,
                var_bounds,
                widen_pow2,
                seen_digests,
                lemma_vcs,
            )?;
            let lo = l1.min(l2);
            let hi = u1.max(u2);
            let b_var = SymTerm::Var("__iv_b".into(), SmtSort::Bool);
            let a_var = SymTerm::Var("__iv_x".into(), fp_sort);
            let c_var = SymTerm::Var("__iv_y".into(), fp_sort);
            let pre = fp_is_finite_formula(a_var.clone())
                .and(SymFormula::Ge(a_var.clone(), fp_const_from_f64(l1, fp_sort)))
                .and(SymFormula::Le(a_var.clone(), fp_const_from_f64(u1, fp_sort)))
                .and(fp_is_finite_formula(c_var.clone()))
                .and(SymFormula::Ge(c_var.clone(), fp_const_from_f64(l2, fp_sort)))
                .and(SymFormula::Le(c_var.clone(), fp_const_from_f64(u2, fp_sort)));
            let ite_t = SymTerm::Ite(
                Box::new(SymFormula::Eq(b_var, SymTerm::ConstBool(true))),
                Box::new(a_var),
                Box::new(c_var),
            );
            let post = fp_is_finite_formula(ite_t.clone())
                .and(SymFormula::Ge(ite_t.clone(), fp_const_from_f64(lo, fp_sort)))
                .and(SymFormula::Le(ite_t, fp_const_from_f64(hi, fp_sort)));
            let step = build_step_vc(
                vec![
                    ("__iv_b".into(), SmtSort::Bool),
                    ("__iv_x".into(), fp_sort),
                    ("__iv_y".into(), fp_sort),
                ],
                pre,
                post,
            );
            if seen_digests.insert(step.blake3_digest) {
                lemma_vcs.push(step);
            }
            Some((lo, hi))
        }
        SymTerm::Add(l, r) | SymTerm::Sub(l, r) | SymTerm::Mul(l, r) | SymTerm::Div(l, r) => {
            let op_ch = match t {
                SymTerm::Add(..) => '+',
                SymTerm::Sub(..) => '-',
                SymTerm::Mul(..) => '*',
                _ => '/',
            };
            let (l_lo, l_hi) = certify_fp_term_interval(
                l,
                fp_sort,
                var_bounds,
                widen_pow2,
                seen_digests,
                lemma_vcs,
            )?;
            let (r_lo, r_hi) = certify_fp_term_interval(
                r,
                fp_sort,
                var_bounds,
                widen_pow2,
                seen_digests,
                lemma_vcs,
            )?;
            if op_ch == '/' && r_lo <= 0.0 && r_hi >= 0.0 {
                return None;
            }
            let corners = [
                eval_fp_corner_op(op_ch, l_lo, r_lo, fp_sort),
                eval_fp_corner_op(op_ch, l_lo, r_hi, fp_sort),
                eval_fp_corner_op(op_ch, l_hi, r_lo, fp_sort),
                eval_fp_corner_op(op_ch, l_hi, r_hi, fp_sort),
            ];
            if corners.iter().any(|v| !v.is_finite()) {
                return None;
            }
            let mut c_lo = corners.iter().copied().fold(f64::INFINITY, f64::min);
            let mut c_hi = corners.iter().copied().fold(f64::NEG_INFINITY, f64::max);
            if op_ch == '*' && l == r && l_lo <= 0.0 && l_hi >= 0.0 {
                c_lo = 0.0;
            }
            if widen_pow2 {
                let (w_lo, w_hi) = widen_fp_interval_pow2(c_lo, c_hi, fp_sort);
                if w_lo.is_finite() && w_hi.is_finite() {
                    c_lo = w_lo;
                    c_hi = w_hi;
                }
            }

            let l_is_const = extract_const_f64_term(l).is_some();
            let r_is_const = extract_const_f64_term(r).is_some();
            let mut decls = Vec::new();
            let mut pre = SymFormula::True;
            let lhs_op = if l_is_const {
                fp_const_from_f64(l_lo, fp_sort)
            } else {
                let va = SymTerm::Var("__iv_a".into(), fp_sort);
                decls.push(("__iv_a".into(), fp_sort));
                pre = pre
                    .and(fp_is_finite_formula(va.clone()))
                    .and(SymFormula::Ge(va.clone(), fp_const_from_f64(l_lo, fp_sort)))
                    .and(SymFormula::Le(va.clone(), fp_const_from_f64(l_hi, fp_sort)));
                va
            };
            let rhs_op = if r_is_const {
                fp_const_from_f64(r_lo, fp_sort)
            } else if l == r && !l_is_const {
                SymTerm::Var("__iv_a".into(), fp_sort)
            } else {
                let vb = SymTerm::Var("__iv_b".into(), fp_sort);
                decls.push(("__iv_b".into(), fp_sort));
                pre = pre
                    .and(fp_is_finite_formula(vb.clone()))
                    .and(SymFormula::Ge(vb.clone(), fp_const_from_f64(r_lo, fp_sort)))
                    .and(SymFormula::Le(vb.clone(), fp_const_from_f64(r_hi, fp_sort)));
                vb
            };
            let op_term = match op_ch {
                '+' => SymTerm::Add(Box::new(lhs_op), Box::new(rhs_op)),
                '-' => SymTerm::Sub(Box::new(lhs_op), Box::new(rhs_op)),
                '*' => SymTerm::Mul(Box::new(lhs_op), Box::new(rhs_op)),
                _ => SymTerm::Div(Box::new(lhs_op), Box::new(rhs_op)),
            };
            let post = fp_is_finite_formula(op_term.clone())
                .and(SymFormula::Ge(
                    op_term.clone(),
                    fp_const_from_f64(c_lo, fp_sort),
                ))
                .and(SymFormula::Le(op_term, fp_const_from_f64(c_hi, fp_sort)));
            let step = build_step_vc(decls, pre, post);
            if seen_digests.insert(step.blake3_digest) {
                lemma_vcs.push(step);
            }
            Some((c_lo, c_hi))
        }
        SymTerm::FuncApp(name, args, ret_s) => match name.as_str() {
            FP_ABS_FN if args.len() == 1 => {
                let (l1, u1) = certify_fp_term_interval(
                    &args[0],
                    fp_sort,
                    var_bounds,
                    widen_pow2,
                    seen_digests,
                    lemma_vcs,
                )?;
                let (lo, hi) = if l1 >= 0.0 {
                    (l1, u1)
                } else if u1 <= 0.0 {
                    (-u1, -l1)
                } else {
                    (0.0, (-l1).max(u1))
                };
                let va = SymTerm::Var("__iv_a".into(), fp_sort);
                let pre = fp_is_finite_formula(va.clone())
                    .and(SymFormula::Ge(va.clone(), fp_const_from_f64(l1, fp_sort)))
                    .and(SymFormula::Le(va.clone(), fp_const_from_f64(u1, fp_sort)));
                let op_t = SymTerm::FuncApp(FP_ABS_FN.into(), vec![va], fp_sort);
                let post = fp_is_finite_formula(op_t.clone())
                    .and(SymFormula::Ge(op_t.clone(), fp_const_from_f64(lo, fp_sort)))
                    .and(SymFormula::Le(op_t, fp_const_from_f64(hi, fp_sort)));
                let step = build_step_vc(vec![("__iv_a".into(), fp_sort)], pre, post);
                if seen_digests.insert(step.blake3_digest) {
                    lemma_vcs.push(step);
                }
                Some((lo, hi))
            }
            FP_MIN_FN | FP_MAX_FN if args.len() == 2 => {
                if let Some((lo, hi, c_inner, c_outer)) = extract_constant_clamp_info(t) {
                    let inner_fn = if name == FP_MIN_FN {
                        FP_MAX_FN
                    } else {
                        FP_MIN_FN
                    };
                    let vx = SymTerm::Var("__iv_x".into(), fp_sort);
                    let inner_t = SymTerm::FuncApp(
                        inner_fn.into(),
                        vec![vx, fp_const_from_f64(c_inner, fp_sort)],
                        fp_sort,
                    );
                    let op_t = SymTerm::FuncApp(
                        name.clone(),
                        vec![inner_t, fp_const_from_f64(c_outer, fp_sort)],
                        fp_sort,
                    );
                    let post = fp_is_finite_formula_raw(op_t.clone())
                        .and(SymFormula::Ge(op_t.clone(), fp_const_from_f64(lo, fp_sort)))
                        .and(SymFormula::Le(op_t, fp_const_from_f64(hi, fp_sort)));
                    let step = build_step_vc(
                        vec![("__iv_x".into(), fp_sort)],
                        SymFormula::True,
                        post,
                    );
                    if seen_digests.insert(step.blake3_digest) {
                        lemma_vcs.push(step);
                    }
                    return Some((lo, hi));
                }

                let (l1, u1) = certify_fp_term_interval(
                    &args[0],
                    fp_sort,
                    var_bounds,
                    widen_pow2,
                    seen_digests,
                    lemma_vcs,
                )?;
                let (l2, u2) = certify_fp_term_interval(
                    &args[1],
                    fp_sort,
                    var_bounds,
                    widen_pow2,
                    seen_digests,
                    lemma_vcs,
                )?;
                let (lo, hi) = if name == FP_MIN_FN {
                    (l1.min(l2), u1.min(u2))
                } else {
                    (l1.max(l2), u1.max(u2))
                };
                let va = SymTerm::Var("__iv_a".into(), fp_sort);
                let vb = SymTerm::Var("__iv_b".into(), fp_sort);
                let pre = fp_is_finite_formula(va.clone())
                    .and(SymFormula::Ge(va.clone(), fp_const_from_f64(l1, fp_sort)))
                    .and(SymFormula::Le(va.clone(), fp_const_from_f64(u1, fp_sort)))
                    .and(fp_is_finite_formula(vb.clone()))
                    .and(SymFormula::Ge(vb.clone(), fp_const_from_f64(l2, fp_sort)))
                    .and(SymFormula::Le(vb.clone(), fp_const_from_f64(u2, fp_sort)));
                let op_t = SymTerm::FuncApp(name.clone(), vec![va, vb], fp_sort);
                let post = fp_is_finite_formula(op_t.clone())
                    .and(SymFormula::Ge(op_t.clone(), fp_const_from_f64(lo, fp_sort)))
                    .and(SymFormula::Le(op_t, fp_const_from_f64(hi, fp_sort)));
                let step = build_step_vc(
                    vec![("__iv_a".into(), fp_sort), ("__iv_b".into(), fp_sort)],
                    pre,
                    post,
                );
                if seen_digests.insert(step.blake3_digest) {
                    lemma_vcs.push(step);
                }
                Some((lo, hi))
            }
            FP_FLOOR_FN if args.len() == 1 => {
                let (l1, u1) = certify_fp_term_interval(
                    &args[0],
                    fp_sort,
                    var_bounds,
                    widen_pow2,
                    seen_digests,
                    lemma_vcs,
                )?;
                let lo = l1.floor();
                let hi = u1.floor();
                if !lo.is_finite() || !hi.is_finite() {
                    return None;
                }
                let va = SymTerm::Var("__iv_a".into(), fp_sort);
                let pre = fp_is_finite_formula(va.clone())
                    .and(SymFormula::Ge(va.clone(), fp_const_from_f64(l1, fp_sort)))
                    .and(SymFormula::Le(va.clone(), fp_const_from_f64(u1, fp_sort)));
                let op_t = SymTerm::FuncApp(FP_FLOOR_FN.into(), vec![va], fp_sort);
                let post = fp_is_finite_formula(op_t.clone())
                    .and(SymFormula::Ge(op_t.clone(), fp_const_from_f64(lo, fp_sort)))
                    .and(SymFormula::Le(op_t, fp_const_from_f64(hi, fp_sort)));
                let step = build_step_vc(vec![("__iv_a".into(), fp_sort)], pre, post);
                if seen_digests.insert(step.blake3_digest) {
                    lemma_vcs.push(step);
                }
                Some((lo, hi))
            }
            FP_SQRT_FN if args.len() == 1 => {
                let (l1, u1) = certify_fp_term_interval(
                    &args[0],
                    fp_sort,
                    var_bounds,
                    widen_pow2,
                    seen_digests,
                    lemma_vcs,
                )?;
                if l1 < 0.0 {
                    return None;
                }
                let (mut lo, mut hi) = if fp_sort == SmtSort::Float32 {
                    (((l1 as f32).sqrt()) as f64, ((u1 as f32).sqrt()) as f64)
                } else {
                    (l1.sqrt(), u1.sqrt())
                };
                if widen_pow2 {
                    let (w_lo, w_hi) = widen_fp_interval_pow2(lo, hi, fp_sort);
                    if w_lo.is_finite() && w_hi.is_finite() {
                        lo = w_lo;
                        hi = w_hi;
                    }
                }
                let va = SymTerm::Var("__iv_a".into(), fp_sort);
                let pre = fp_is_finite_formula(va.clone())
                    .and(SymFormula::Ge(va.clone(), fp_const_from_f64(l1, fp_sort)))
                    .and(SymFormula::Le(va.clone(), fp_const_from_f64(u1, fp_sort)));
                let op_t = SymTerm::FuncApp(FP_SQRT_FN.into(), vec![va], fp_sort);
                let post = fp_is_finite_formula(op_t.clone())
                    .and(SymFormula::Ge(op_t.clone(), fp_const_from_f64(lo, fp_sort)))
                    .and(SymFormula::Le(op_t, fp_const_from_f64(hi, fp_sort)));
                let step = build_step_vc(vec![("__iv_a".into(), fp_sort)], pre, post);
                if seen_digests.insert(step.blake3_digest) {
                    lemma_vcs.push(step);
                }
                Some((lo, hi))
            }
            FP_FMA_FN if args.len() == 3 => {
                let (l1, u1) = certify_fp_term_interval(
                    &args[0],
                    fp_sort,
                    var_bounds,
                    widen_pow2,
                    seen_digests,
                    lemma_vcs,
                )?;
                let (l2, u2) = certify_fp_term_interval(
                    &args[1],
                    fp_sort,
                    var_bounds,
                    widen_pow2,
                    seen_digests,
                    lemma_vcs,
                )?;
                let (l3, u3) = certify_fp_term_interval(
                    &args[2],
                    fp_sort,
                    var_bounds,
                    widen_pow2,
                    seen_digests,
                    lemma_vcs,
                )?;
                let eval_fma = |a: f64, b: f64, c: f64| -> f64 {
                    if fp_sort == SmtSort::Float32 {
                        (a as f32).mul_add(b as f32, c as f32) as f64
                    } else {
                        a.mul_add(b, c)
                    }
                };
                let mut corners = Vec::with_capacity(8);
                for &ca in &[l1, u1] {
                    for &cb in &[l2, u2] {
                        for &cc in &[l3, u3] {
                            let v = eval_fma(ca, cb, cc);
                            if !v.is_finite() {
                                return None;
                            }
                            corners.push(v);
                        }
                    }
                }
                let mut lo = corners.iter().copied().fold(f64::INFINITY, f64::min);
                let mut hi = corners.iter().copied().fold(f64::NEG_INFINITY, f64::max);
                if args[0] == args[1] && l1 <= 0.0 && u1 >= 0.0 {
                    lo = eval_fma(0.0, 0.0, l3).min(lo);
                }
                if widen_pow2 {
                    let (w_lo, w_hi) = widen_fp_interval_pow2(lo, hi, fp_sort);
                    if w_lo.is_finite() && w_hi.is_finite() {
                        lo = w_lo;
                        hi = w_hi;
                    }
                }
                let va = SymTerm::Var("__iv_a".into(), fp_sort);
                let vb = if args[0] == args[1] {
                    va.clone()
                } else {
                    SymTerm::Var("__iv_b".into(), fp_sort)
                };
                let vc_v = SymTerm::Var("__iv_c".into(), fp_sort);
                let mut decls = vec![("__iv_a".into(), fp_sort)];
                let mut pre = fp_is_finite_formula(va.clone())
                    .and(SymFormula::Ge(va.clone(), fp_const_from_f64(l1, fp_sort)))
                    .and(SymFormula::Le(va.clone(), fp_const_from_f64(u1, fp_sort)));
                if args[0] != args[1] {
                    decls.push(("__iv_b".into(), fp_sort));
                    pre = pre
                        .and(fp_is_finite_formula(vb.clone()))
                        .and(SymFormula::Ge(vb.clone(), fp_const_from_f64(l2, fp_sort)))
                        .and(SymFormula::Le(vb.clone(), fp_const_from_f64(u2, fp_sort)));
                }
                decls.push(("__iv_c".into(), fp_sort));
                pre = pre
                    .and(fp_is_finite_formula(vc_v.clone()))
                    .and(SymFormula::Ge(vc_v.clone(), fp_const_from_f64(l3, fp_sort)))
                    .and(SymFormula::Le(vc_v.clone(), fp_const_from_f64(u3, fp_sort)));
                let op_t = SymTerm::FuncApp(FP_FMA_FN.into(), vec![va, vb, vc_v], fp_sort);
                let post = fp_is_finite_formula(op_t.clone())
                    .and(SymFormula::Ge(op_t.clone(), fp_const_from_f64(lo, fp_sort)))
                    .and(SymFormula::Le(op_t, fp_const_from_f64(hi, fp_sort)));
                let step = build_step_vc(decls, pre, post);
                if seen_digests.insert(step.blake3_digest) {
                    lemma_vcs.push(step);
                }
                Some((lo, hi))
            }
            FP_F64_TO_F32_FN if args.len() == 1 && fp_sort == SmtSort::Float32 => {
                let (l1, u1) = certify_fp_term_interval(
                    &args[0],
                    SmtSort::Float64,
                    var_bounds,
                    widen_pow2,
                    seen_digests,
                    lemma_vcs,
                )?;
                let lf = l1 as f32;
                let uf = u1 as f32;
                if !lf.is_finite() || !uf.is_finite() {
                    return None;
                }
                let lo = lf as f64;
                let hi = uf as f64;
                let vd = SymTerm::Var("__iv_d".into(), SmtSort::Float64);
                let pre = fp_is_finite_formula(vd.clone())
                    .and(SymFormula::Ge(
                        vd.clone(),
                        fp_const_from_f64(l1, SmtSort::Float64),
                    ))
                    .and(SymFormula::Le(
                        vd.clone(),
                        fp_const_from_f64(u1, SmtSort::Float64),
                    ));
                let op_t = SymTerm::FuncApp(FP_F64_TO_F32_FN.into(), vec![vd], SmtSort::Float32);
                let post = fp_is_finite_formula(op_t.clone())
                    .and(SymFormula::Ge(
                        op_t.clone(),
                        fp_const_from_f64(lo, SmtSort::Float32),
                    ))
                    .and(SymFormula::Le(op_t, fp_const_from_f64(hi, SmtSort::Float32)));
                let step = build_step_vc(vec![("__iv_d".into(), SmtSort::Float64)], pre, post);
                if seen_digests.insert(step.blake3_digest) {
                    lemma_vcs.push(step);
                }
                Some((lo, hi))
            }
            FP_F32_TO_F64_FN if args.len() == 1 && fp_sort == SmtSort::Float64 => {
                let (l1, u1) = certify_fp_term_interval(
                    &args[0],
                    SmtSort::Float32,
                    var_bounds,
                    widen_pow2,
                    seen_digests,
                    lemma_vcs,
                )?;
                let lo = (l1 as f32) as f64;
                let hi = (u1 as f32) as f64;
                if !lo.is_finite() || !hi.is_finite() {
                    return None;
                }
                let vf = SymTerm::Var("__iv_f".into(), SmtSort::Float32);
                let pre = fp_is_finite_formula(vf.clone())
                    .and(SymFormula::Ge(
                        vf.clone(),
                        fp_const_from_f64(lo, SmtSort::Float32),
                    ))
                    .and(SymFormula::Le(
                        vf.clone(),
                        fp_const_from_f64(hi, SmtSort::Float32),
                    ));
                let op_t = SymTerm::FuncApp(FP_F32_TO_F64_FN.into(), vec![vf], SmtSort::Float64);
                let post = fp_is_finite_formula(op_t.clone())
                    .and(SymFormula::Ge(
                        op_t.clone(),
                        fp_const_from_f64(lo, SmtSort::Float64),
                    ))
                    .and(SymFormula::Le(op_t, fp_const_from_f64(hi, SmtSort::Float64)));
                let step = build_step_vc(vec![("__iv_f".into(), SmtSort::Float32)], pre, post);
                if seen_digests.insert(step.blake3_digest) {
                    lemma_vcs.push(step);
                }
                Some((lo, hi))
            }
            FP_I64_TO_F64_FN if args.len() == 1 && fp_sort == SmtSort::Float64 => {
                let vi = SymTerm::Var("__iv_i64".into(), SmtSort::SignedBitVec(64));
                let (pre, lo, hi) = if let SymTerm::Var(vn, _) = &args[0] {
                    if let Some(&(SmtSort::SignedBitVec(64), blo, bhi)) = var_bounds.get(vn) {
                        let ilo = blo as i64;
                        let ihi = bhi as i64;
                        let p = SymFormula::Ge(
                            vi.clone(),
                            SymTerm::SignedConstBv(ilo as u64, 64),
                        )
                        .and(SymFormula::Le(
                            vi.clone(),
                            SymTerm::SignedConstBv(ihi as u64, 64),
                        ));
                        (p, ilo as f64, (ihi as f64).max(ilo as f64))
                    } else {
                        (SymFormula::True, -9_223_372_036_854_775_808.0, 9_223_372_036_854_775_808.0)
                    }
                } else {
                    (SymFormula::True, -9_223_372_036_854_775_808.0, 9_223_372_036_854_775_808.0)
                };
                let op_t = SymTerm::FuncApp(FP_I64_TO_F64_FN.into(), vec![vi], SmtSort::Float64);
                let post = fp_is_finite_formula(op_t.clone())
                    .and(SymFormula::Ge(
                        op_t.clone(),
                        fp_const_from_f64(lo, SmtSort::Float64),
                    ))
                    .and(SymFormula::Le(op_t, fp_const_from_f64(hi, SmtSort::Float64)));
                let step = build_step_vc(vec![("__iv_i64".into(), SmtSort::SignedBitVec(64))], pre, post);
                if seen_digests.insert(step.blake3_digest) {
                    lemma_vcs.push(step);
                }
                Some((lo, hi))
            }
            FP_U32_TO_F32_FN if args.len() == 1 && fp_sort == SmtSort::Float32 => {
                let vu = SymTerm::Var("__iv_u32".into(), SmtSort::BitVec(32));
                let (pre, hi) = match &args[0] {
                    SymTerm::Var(vn, _)
                        if var_bounds.get(vn).is_some_and(|&(s, _, _)| s == SmtSort::BitVec(32)) =>
                    {
                        let (_, _, bhi) = var_bounds[vn];
                        let uhi = (bhi as u64).min(u32::MAX as u64);
                        (
                            SymFormula::Le(vu.clone(), SymTerm::ConstBv(uhi, 32)),
                            (uhi as f32) as f64,
                        )
                    }
                    SymTerm::BitAnd(_, r) => {
                        if let SymTerm::ConstBv(mask, _) = r.as_ref() {
                            let uhi = (*mask).min(u32::MAX as u64);
                            (
                                SymFormula::Le(vu.clone(), SymTerm::ConstBv(uhi, 32)),
                                (uhi as f32) as f64,
                            )
                        } else {
                            (SymFormula::True, 4_294_967_296.0)
                        }
                    }
                    _ => (SymFormula::True, 4_294_967_296.0),
                };
                let op_t = SymTerm::FuncApp(FP_U32_TO_F32_FN.into(), vec![vu], SmtSort::Float32);
                let post = fp_is_finite_formula(op_t.clone())
                    .and(SymFormula::Ge(
                        op_t.clone(),
                        fp_const_from_f64(0.0, SmtSort::Float32),
                    ))
                    .and(SymFormula::Le(op_t, fp_const_from_f64(hi, SmtSort::Float32)));
                let step = build_step_vc(vec![("__iv_u32".into(), SmtSort::BitVec(32))], pre, post);
                if seen_digests.insert(step.blake3_digest) {
                    lemma_vcs.push(step);
                }
                Some((0.0, hi))
            }
            FP_U64_TO_F32_FN if args.len() == 1 && fp_sort == SmtSort::Float32 => {
                let vu = SymTerm::Var("__iv_u64".into(), SmtSort::BitVec(64));
                let (pre, hi) = match &args[0] {
                    SymTerm::Var(vn, _)
                        if var_bounds.get(vn).is_some_and(|&(s, _, _)| s == SmtSort::BitVec(64)) =>
                    {
                        let (_, _, bhi) = var_bounds[vn];
                        let uhi = bhi as u64;
                        (
                            SymFormula::Le(vu.clone(), SymTerm::ConstBv(uhi, 64)),
                            (uhi as f32) as f64,
                        )
                    }
                    SymTerm::BitAnd(_, r) => {
                        if let SymTerm::ConstBv(mask, _) = r.as_ref() {
                            (
                                SymFormula::Le(vu.clone(), SymTerm::ConstBv(*mask, 64)),
                                (*mask as f32) as f64,
                            )
                        } else {
                            (SymFormula::True, 18_446_744_073_709_551_616.0)
                        }
                    }
                    _ => (SymFormula::True, 18_446_744_073_709_551_616.0),
                };
                let op_t = SymTerm::FuncApp(FP_U64_TO_F32_FN.into(), vec![vu], SmtSort::Float32);
                let post = fp_is_finite_formula(op_t.clone())
                    .and(SymFormula::Ge(
                        op_t.clone(),
                        fp_const_from_f64(0.0, SmtSort::Float32),
                    ))
                    .and(SymFormula::Le(op_t, fp_const_from_f64(hi, SmtSort::Float32)));
                let step = build_step_vc(vec![("__iv_u64".into(), SmtSort::BitVec(64))], pre, post);
                if seen_digests.insert(step.blake3_digest) {
                    lemma_vcs.push(step);
                }
                Some((0.0, hi))
            }
            "__axiom_sin_f64" | "__axiom_sin_f32" | "__axiom_cos_f64" | "__axiom_cos_f32"
                if args.len() == 1 && *ret_s == fp_sort =>
            {
                let va = SymTerm::Var("__iv_a".into(), fp_sort);
                let pre = fp_is_finite_formula(va.clone());
                let op_t = SymTerm::FuncApp(name.clone(), vec![va], fp_sort);
                let post = fp_is_finite_formula(op_t.clone())
                    .and(SymFormula::Ge(op_t.clone(), fp_const_from_f64(-1.0, fp_sort)))
                    .and(SymFormula::Le(op_t, fp_const_from_f64(1.0, fp_sort)));
                let step = build_step_vc(vec![("__iv_a".into(), fp_sort)], pre, post);
                if seen_digests.insert(step.blake3_digest) {
                    lemma_vcs.push(step);
                }
                Some((-1.0, 1.0))
            }
            "__axiom_exp_f64" | "__axiom_exp_f32" if args.len() == 1 && *ret_s == fp_sort => {
                let (l1, u1) = certify_fp_term_interval(
                    &args[0],
                    fp_sort,
                    var_bounds,
                    widen_pow2,
                    seen_digests,
                    lemma_vcs,
                )?;
                let hi = if u1 <= 0.0 {
                    1.0
                } else if u1 <= 1.0 {
                    3.0
                } else if u1 <= 2.0 {
                    8.0
                } else if u1 <= 4.0 {
                    64.0
                } else if u1 <= 8.0 {
                    4096.0
                } else if u1 <= 16.0 {
                    16_777_216.0
                } else {
                    return None;
                };
                let va = SymTerm::Var("__iv_a".into(), fp_sort);
                let pre = fp_is_finite_formula(va.clone())
                    .and(SymFormula::Ge(va.clone(), fp_const_from_f64(l1, fp_sort)))
                    .and(SymFormula::Le(va.clone(), fp_const_from_f64(u1, fp_sort)));
                let op_t = SymTerm::FuncApp(name.clone(), vec![va], fp_sort);
                let post = fp_is_finite_formula(op_t.clone())
                    .and(SymFormula::Ge(op_t.clone(), fp_const_from_f64(0.0, fp_sort)))
                    .and(SymFormula::Le(op_t, fp_const_from_f64(hi, fp_sort)));
                let step = build_step_vc(vec![("__iv_a".into(), fp_sort)], pre, post);
                if seen_digests.insert(step.blake3_digest) {
                    lemma_vcs.push(step);
                }
                Some((0.0, hi))
            }
            "__axiom_rsqrt_f64" | "__axiom_rsqrt_f32" if args.len() == 1 && *ret_s == fp_sort => {
                let (l1, u1) = certify_fp_term_interval(
                    &args[0],
                    fp_sort,
                    var_bounds,
                    widen_pow2,
                    seen_digests,
                    lemma_vcs,
                )?;
                let min_pos = if fp_sort == SmtSort::Float32 {
                    (1.0e-36_f32) as f64
                } else {
                    1.0e-300_f64
                };
                let hi = if l1 >= 1.0 {
                    1.0
                } else if l1 >= min_pos {
                    if fp_sort == SmtSort::Float32 {
                        (1.0e18_f32) as f64
                    } else {
                        1.0e150_f64
                    }
                } else {
                    return None;
                };
                let va = SymTerm::Var("__iv_a".into(), fp_sort);
                let pre = fp_is_finite_formula(va.clone())
                    .and(SymFormula::Ge(va.clone(), fp_const_from_f64(l1, fp_sort)))
                    .and(SymFormula::Le(va.clone(), fp_const_from_f64(u1, fp_sort)));
                let op_t = SymTerm::FuncApp(name.clone(), vec![va], fp_sort);
                let post = fp_is_finite_formula(op_t.clone())
                    .and(SymFormula::Ge(op_t.clone(), fp_const_from_f64(0.0, fp_sort)))
                    .and(SymFormula::Le(op_t, fp_const_from_f64(hi, fp_sort)));
                let step = build_step_vc(vec![("__iv_a".into(), fp_sort)], pre, post);
                if seen_digests.insert(step.blake3_digest) {
                    lemma_vcs.push(step);
                }
                Some((0.0, hi))
            }
            "__smt_select" if args.len() == 2 && *ret_s == fp_sort => {
                let max_finite = if fp_sort == SmtSort::Float32 {
                    f32::MAX as f64
                } else {
                    f64::MAX
                };
                let arr_s = infer_term_sort(&args[0]).unwrap_or(if fp_sort == SmtSort::Float32 {
                    SmtSort::ArrayFloat32
                } else {
                    SmtSort::ArrayFloat64
                });
                let va = SymTerm::Var("__iv_arr".into(), arr_s);
                let vi = SymTerm::Var("__iv_idx".into(), SmtSort::BitVec(64));
                let op_t = SymTerm::FuncApp("__smt_select".into(), vec![va, vi], fp_sort);
                let post = fp_is_finite_formula(op_t.clone())
                    .and(SymFormula::Ge(
                        op_t.clone(),
                        fp_const_from_f64(-max_finite, fp_sort),
                    ))
                    .and(SymFormula::Le(op_t, fp_const_from_f64(max_finite, fp_sort)));
                let step = build_step_vc(
                    vec![
                        ("__iv_arr".into(), arr_s),
                        ("__iv_idx".into(), SmtSort::BitVec(64)),
                    ],
                    SymFormula::True,
                    post,
                );
                if seen_digests.insert(step.blake3_digest) {
                    lemma_vcs.push(step);
                }
                Some((-max_finite, max_finite))
            }
            "__axiom_slice_load_f32" | "__axiom_slice_load_f64"
                if args.len() == 2 && *ret_s == fp_sort =>
            {
                let max_finite = if fp_sort == SmtSort::Float32 {
                    f32::MAX as f64
                } else {
                    f64::MAX
                };
                let vi = SymTerm::Var("__iv_idx".into(), SmtSort::BitVec(64));
                let vl = SymTerm::Var("__iv_len".into(), SmtSort::BitVec(64));
                let op_t = SymTerm::FuncApp(name.clone(), vec![vi, vl], fp_sort);
                let post = fp_is_finite_formula(op_t.clone())
                    .and(SymFormula::Ge(
                        op_t.clone(),
                        fp_const_from_f64(-max_finite, fp_sort),
                    ))
                    .and(SymFormula::Le(op_t, fp_const_from_f64(max_finite, fp_sort)));
                let step = build_step_vc(
                    vec![
                        ("__iv_idx".into(), SmtSort::BitVec(64)),
                        ("__iv_len".into(), SmtSort::BitVec(64)),
                    ],
                    SymFormula::True,
                    post,
                );
                if seen_digests.insert(step.blake3_digest) {
                    lemma_vcs.push(step);
                }
                Some((-max_finite, max_finite))
            }
            _ => None,
        },
        _ => None,
    }
}

fn is_compound_fp_expr(t: &SymTerm) -> bool {
    match t {
        SymTerm::Add(..)
        | SymTerm::Sub(..)
        | SymTerm::Mul(..)
        | SymTerm::Div(..)
        | SymTerm::Neg(..)
        | SymTerm::Ite(..) => infer_var_sort(t).is_some(),
        SymTerm::FuncApp(name, args, ret_s) => {
            !args.is_empty() && ret_s.is_float() && !is_fp_const_func_name(name)
        }
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn try_abstract_fp_term_rec(
    term: &SymTerm,
    fp_s: SmtSort,
    var_bounds: &BTreeMap<String, (SmtSort, f64, f64)>,
    widen_pow2: bool,
    seen_digests: &mut BTreeSet<[u8; 32]>,
    lemma_vcs: &mut Vec<VerificationCondition>,
    term_map: &mut Vec<(SymTerm, SymTerm)>,
    abs_decls: &mut Vec<(String, SmtSort)>,
    abs_bounds: &mut SymFormula,
    any_abstracted: &mut bool,
) -> SymTerm {
    if !is_compound_fp_expr(term) {
        return term.clone();
    }
    if let Some((_, existing)) = term_map.iter().find(|(k, _)| k == term) {
        *any_abstracted = true;
        return existing.clone();
    }
    if let Some((lo, hi)) = certify_fp_term_interval(
        term,
        fp_s,
        var_bounds,
        widen_pow2,
        seen_digests,
        lemma_vcs,
    ) {
        let fresh_name = format!("__fp_iv_cut_{}", abs_decls.len());
        abs_decls.push((fresh_name.clone(), fp_s));
        let w = SymTerm::Var(fresh_name, fp_s);
        let prev = std::mem::replace(abs_bounds, SymFormula::True);
        *abs_bounds = prev
            .and(fp_is_finite_formula(w.clone()))
            .and(SymFormula::Ge(w.clone(), fp_const_from_f64(lo, fp_s)))
            .and(SymFormula::Le(w.clone(), fp_const_from_f64(hi, fp_s)));
        term_map.push((term.clone(), w.clone()));
        *any_abstracted = true;
        return w;
    }
    // Recurse into compound float children (e.g. `acc + clamp(a[i] * b[i])` where `acc` has symbolic bounds!)
    match term {
        SymTerm::Add(l, r) => SymTerm::Add(
            Box::new(try_abstract_fp_term_rec(
                l,
                fp_s,
                var_bounds,
                widen_pow2,
                seen_digests,
                lemma_vcs,
                term_map,
                abs_decls,
                abs_bounds,
                any_abstracted,
            )),
            Box::new(try_abstract_fp_term_rec(
                r,
                fp_s,
                var_bounds,
                widen_pow2,
                seen_digests,
                lemma_vcs,
                term_map,
                abs_decls,
                abs_bounds,
                any_abstracted,
            )),
        ),
        SymTerm::Sub(l, r) => SymTerm::Sub(
            Box::new(try_abstract_fp_term_rec(
                l,
                fp_s,
                var_bounds,
                widen_pow2,
                seen_digests,
                lemma_vcs,
                term_map,
                abs_decls,
                abs_bounds,
                any_abstracted,
            )),
            Box::new(try_abstract_fp_term_rec(
                r,
                fp_s,
                var_bounds,
                widen_pow2,
                seen_digests,
                lemma_vcs,
                term_map,
                abs_decls,
                abs_bounds,
                any_abstracted,
            )),
        ),
        SymTerm::Mul(l, r) => SymTerm::Mul(
            Box::new(try_abstract_fp_term_rec(
                l,
                fp_s,
                var_bounds,
                widen_pow2,
                seen_digests,
                lemma_vcs,
                term_map,
                abs_decls,
                abs_bounds,
                any_abstracted,
            )),
            Box::new(try_abstract_fp_term_rec(
                r,
                fp_s,
                var_bounds,
                widen_pow2,
                seen_digests,
                lemma_vcs,
                term_map,
                abs_decls,
                abs_bounds,
                any_abstracted,
            )),
        ),
        SymTerm::Neg(e) => SymTerm::Neg(Box::new(try_abstract_fp_term_rec(
            e,
            fp_s,
            var_bounds,
            widen_pow2,
            seen_digests,
            lemma_vcs,
            term_map,
            abs_decls,
            abs_bounds,
            any_abstracted,
        ))),
        _ => term.clone(),
    }
}

#[allow(clippy::too_many_arguments)]
fn abstract_post_formula(
    f: &SymFormula,
    var_bounds: &BTreeMap<String, (SmtSort, f64, f64)>,
    widen_pow2: bool,
    seen_digests: &mut BTreeSet<[u8; 32]>,
    lemma_vcs: &mut Vec<VerificationCondition>,
    term_map: &mut Vec<(SymTerm, SymTerm)>,
    abs_decls: &mut Vec<(String, SmtSort)>,
    abs_bounds: &mut SymFormula,
    any_abstracted: &mut bool,
) -> SymFormula {
    let mut try_abs = |term: &SymTerm, fp_s: SmtSort| -> SymTerm {
        try_abstract_fp_term_rec(
            term,
            fp_s,
            var_bounds,
            widen_pow2,
            seen_digests,
            lemma_vcs,
            term_map,
            abs_decls,
            abs_bounds,
            any_abstracted,
        )
    };

    match f {
        SymFormula::Eq(SymTerm::FuncApp(name, args, s), SymTerm::ConstBool(true))
            if (name == FP_IS_NAN_FN || name == FP_IS_INF_FN) && args.len() == 1 =>
        {
            let fp_s = infer_term_sort(&args[0])
                .filter(SmtSort::is_float)
                .unwrap_or(SmtSort::Float64);
            let na = try_abs(&args[0], fp_s);
            SymFormula::Eq(
                SymTerm::FuncApp(name.clone(), vec![na], *s),
                SymTerm::ConstBool(true),
            )
        }
        SymFormula::Eq(l, r) if l == r => {
            if let Some(fp_s) = combine_numeric_sorts(l, r).filter(SmtSort::is_float) {
                let nw = try_abs(l, fp_s);
                SymFormula::Eq(nw.clone(), nw)
            } else {
                f.clone()
            }
        }
        SymFormula::Lt(l, r)
        | SymFormula::Le(l, r)
        | SymFormula::Gt(l, r)
        | SymFormula::Ge(l, r) => {
            if let Some(fp_s) = combine_numeric_sorts(l, r).filter(SmtSort::is_float) {
                let nl = try_abs(l, fp_s);
                let nr = try_abs(r, fp_s);
                match f {
                    SymFormula::Lt(..) => SymFormula::Lt(nl, nr),
                    SymFormula::Le(..) => SymFormula::Le(nl, nr),
                    SymFormula::Gt(..) => SymFormula::Gt(nl, nr),
                    _ => SymFormula::Ge(nl, nr),
                }
            } else {
                f.clone()
            }
        }
        SymFormula::Not(inner) => SymFormula::Not(Box::new(abstract_post_formula(
            inner,
            var_bounds,
            widen_pow2,
            seen_digests,
            lemma_vcs,
            term_map,
            abs_decls,
            abs_bounds,
            any_abstracted,
        ))),
        SymFormula::And(cs) => SymFormula::And(
            cs.iter()
                .map(|c| {
                    abstract_post_formula(
                        c,
                        var_bounds,
                        widen_pow2,
                        seen_digests,
                        lemma_vcs,
                        term_map,
                        abs_decls,
                        abs_bounds,
                        any_abstracted,
                    )
                })
                .collect(),
        ),
        SymFormula::Or(cs) => SymFormula::Or(
            cs.iter()
                .map(|c| {
                    abstract_post_formula(
                        c,
                        var_bounds,
                        widen_pow2,
                        seen_digests,
                        lemma_vcs,
                        term_map,
                        abs_decls,
                        abs_bounds,
                        any_abstracted,
                    )
                })
                .collect(),
        ),
        SymFormula::Implies(p, q) => SymFormula::Implies(
            p.clone(),
            Box::new(abstract_post_formula(
                q,
                var_bounds,
                widen_pow2,
                seen_digests,
                lemma_vcs,
                term_map,
                abs_decls,
                abs_bounds,
                any_abstracted,
            )),
        ),
        _ => f.clone(),
    }
}

fn build_decomposition_plan(
    vc: &VerificationCondition,
    pre: &SymFormula,
    post: &SymFormula,
    var_bounds: &BTreeMap<String, (SmtSort, f64, f64)>,
    widen_pow2: bool,
) -> Option<(Vec<VerificationCondition>, VerificationCondition)> {
    let mut seen_digests = BTreeSet::new();
    let mut lemma_vcs = Vec::new();
    let mut term_map = Vec::new();
    let mut abs_decls = vc.declarations.clone();
    let mut abs_bounds = SymFormula::True;
    let mut any_abstracted = false;

    let new_post = abstract_post_formula(
        post,
        var_bounds,
        widen_pow2,
        &mut seen_digests,
        &mut lemma_vcs,
        &mut term_map,
        &mut abs_decls,
        &mut abs_bounds,
        &mut any_abstracted,
    );
    if !any_abstracted {
        return None;
    }

    let abs_formula = attach_intrinsic_uf_axioms(pre.clone().and(abs_bounds).implies(new_post));
    let abs_script = emit_smtlib2_query(SmtLogic::All, &abs_decls, &abs_formula);
    let abs_digest = *blake3::hash(abs_script.as_bytes()).as_bytes();
    let suffix = if widen_pow2 { "pow2_cut" } else { "abs_cut" };
    let abs_vc = VerificationCondition {
        func_name: vc.func_name.clone(),
        obligation_name: format!("{}_{suffix}", vc.obligation_name),
        clause_index: vc.clause_index,
        clause_description: vc.clause_description.clone(),
        logic: SmtLogic::All,
        declarations: abs_decls,
        formula: abs_formula,
        smt_lib2: abs_script,
        blake3_digest: abs_digest,
    };
    Some((lemma_vcs, abs_vc))
}

/// Decomposes a multi-operation IEEE-754 range/finiteness VC into candidate sequences of
/// Z3-verifiable 1-operation interval cut lemmas plus the abstracted goal VC.
pub(crate) fn decompose_float_range_vc(
    vc: &VerificationCondition,
) -> Vec<(Vec<VerificationCondition>, VerificationCondition)> {
    let SymFormula::Implies(raw_pre, raw_post) = &vc.formula else {
        return Vec::new();
    };
    let mut full_pre = raw_pre.as_ref().clone();
    let mut inner_post = raw_post.as_ref();
    while let SymFormula::Implies(p2, q2) = inner_post {
        full_pre = full_pre.and(p2.as_ref().clone());
        inner_post = q2.as_ref();
    }
    let mut mul_cnt = 0usize;
    let mut div_cnt = 0usize;
    count_float_nonlinear_ops_formula(inner_post, &mut mul_cnt, &mut div_cnt);
    if mul_cnt == 0 && div_cnt == 0 {
        return Vec::new();
    }

    let mut raw_lo = BTreeMap::new();
    let mut raw_hi = BTreeMap::new();
    collect_pre_var_bounds(&full_pre, &mut raw_lo, &mut raw_hi);
    let mut var_bounds = BTreeMap::new();
    for (k, (s, lo)) in raw_lo {
        if let Some((s2, hi)) = raw_hi.get(&k) {
            if s == *s2 && lo <= *hi {
                var_bounds.insert(k, (s, lo, *hi));
            }
        }
    }

    let mut plans = Vec::with_capacity(2);
    if post_only_checks_finiteness_or_reflexivity(inner_post) {
        if let Some(pow2_plan) = build_decomposition_plan(vc, &full_pre, inner_post, &var_bounds, true) {
            plans.push(pow2_plan);
        }
        if plans.is_empty() {
            if let Some(tight_plan) = build_decomposition_plan(vc, &full_pre, inner_post, &var_bounds, false) {
                plans.push(tight_plan);
            }
        }
    } else {
        if let Some(tight_plan) = build_decomposition_plan(vc, &full_pre, inner_post, &var_bounds, false) {
            plans.push(tight_plan);
        }
        if let Some(pow2_plan) = build_decomposition_plan(vc, &full_pre, inner_post, &var_bounds, true) {
            if plans
                .first()
                .is_none_or(|(p1_l, p1_a)| p1_a.blake3_digest != pow2_plan.1.blake3_digest || p1_l.len() != pow2_plan.0.len())
            {
                plans.push(pow2_plan);
            }
        }
    }
    plans
}
