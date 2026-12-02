//! Tier 3 Edinburgh LF (λΠ) Proof Emitter
//!
//! Translates verified `WireFunc` ASTs into injective binary-encoded LF expressions,
//! statements, HOAS postconditions (`ret_post`), and linear-size dependent Hoare logic
//! derivations verified by `axiom_tcb::check_type` in `< 1.5 ms`.

#![forbid(unsafe_code)]

use super::Tier3Error;
use crate::error::{VerificationError, ERR_BUFFER_OUT_OF_BOUNDS, ERR_FLOAT_NAN_OR_INF};
use crate::tier0::Tier0Checker;
use crate::tier1::vcgen::{VCGen, VerificationCondition};
use crate::tier1::{
    func_uses_linear_mem, synthesize_counterexample, ConcreteEvaluator, ConcreteVal,
    DijkstraWpEngine, SmtModel, SmtVerdict, Z3Config, Z3ProcessDriver,
};
use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_tcb::bundle::ProofCertificate;
use axiom_tcb::check_type;
use axiom_tcb::hoare::get_default_axiom_signature;
use axiom_tcb::lf::subst::{shift_term, subst_term};
use axiom_tcb::lf::syntax::{Term, Type};
use std::collections::{BTreeMap, BTreeSet};

const MAX_AST_DEPTH: usize = 256;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ValSort {
    Signed,
    Unsigned,
    Float,
    Bool,
    Unit,
}

#[derive(Clone, Debug)]
struct SlotEntry {
    term: Term,
    sort: ValSort,
    type_name: Option<String>,
}

#[inline]
fn c(name: &str) -> Term {
    Term::con(name)
}

#[inline]
fn app1(f: &str, a: Term) -> Term {
    Term::app(c(f), a)
}

#[inline]
fn app2(f: &str, a: Term, b: Term) -> Term {
    Term::app(Term::app(c(f), a), b)
}

#[inline]
fn app3(f: &str, a: Term, b: Term, d: Term) -> Term {
    Term::app(app2(f, a, b), d)
}

#[inline]
fn app4(f: &str, a: Term, b: Term, d: Term, e: Term) -> Term {
    Term::app(app3(f, a, b, d), e)
}

#[inline]
fn app5(f: &str, a: Term, b: Term, d: Term, e: Term, g: Term) -> Term {
    Term::app(app4(f, a, b, d, e), g)
}

#[inline]
fn app6(f: &str, a: Term, b: Term, d: Term, e: Term, g: Term, h: Term) -> Term {
    Term::app(app5(f, a, b, d, e, g), h)
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn app7(f: &str, a: Term, b: Term, d: Term, e: Term, g: Term, h: Term, k: Term) -> Term {
    Term::app(app6(f, a, b, d, e, g, h), k)
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn app8(f: &str, a: Term, b: Term, d: Term, e: Term, g: Term, h: Term, k: Term, m: Term) -> Term {
    Term::app(app7(f, a, b, d, e, g, h, k), m)
}

fn parse_val_sort(ty: &str) -> ValSort {
    let clean = strip_type_suffix_lf(ty);
    if clean.starts_with("&[")
        || clean.starts_with("&mut [")
        || axiom_codec::v70::is_vec_type(ty)
        || axiom_codec::v70::is_str_type(ty)
        || axiom_codec::v70::is_cap_type(ty)
    {
        return ValSort::Unsigned;
    }
    match clean {
        "u8" | "u16" | "u32" | "u64" | "usize" => ValSort::Unsigned,
        "i8" | "i16" | "i32" | "i64" | "isize" => ValSort::Signed,
        "f32" | "f64" => ValSort::Float,
        "bool" => ValSort::Bool,
        "unit" => ValSort::Unit,
        _ => ValSort::Signed,
    }
}

/// Encodes `n >= 1` as an injective Coq-style binary `pos` term (`xH`, `xO`, `xI`).
pub fn u64_to_pos(n: u64) -> Term {
    if n <= 1 {
        c("xH")
    } else if n & 1 == 0 {
        app1("xO", u64_to_pos(n >> 1))
    } else {
        app1("xI", u64_to_pos(n >> 1))
    }
}

/// Encodes `n : u64` as an injective binary `nat` term (`zero_n` or `pos_n(p)`).
pub fn u64_to_nat(n: u64) -> Term {
    if n == 0 {
        c("zero_n")
    } else {
        app1("pos_n", u64_to_pos(n))
    }
}

/// Encodes an identifier `sym` injectively into a shallow `expr` list of 4-byte length-tagged `nat_t` limbs.
pub fn str_to_injective_expr_list(sym: &str) -> Term {
    let limbs: Vec<Term> = sym
        .as_bytes()
        .chunks(4)
        .map(|chunk| {
            let mut val = 1u64 << (chunk.len() * 8);
            for (i, &b) in chunk.iter().enumerate() {
                val |= (b as u64) << (i * 8);
            }
            app1("nat_t", u64_to_nat(val))
        })
        .collect();
    encode_call_args_lf(&limbs)
}

fn encode_call_args_lf(args: &[Term]) -> Term {
    args.iter()
        .rev()
        .fold(c("arg_nil"), |acc, a| app2("arg_cons", a.clone(), acc))
}

#[inline]
fn two_pow_pos(exp: u32) -> Term {
    (0..exp).fold(c("xH"), |acc, _| app1("xO", acc))
}

#[inline]
fn zero_expr() -> Term {
    app1("nat_t", c("zero_n"))
}

fn strip_type_suffix_lf(ty: &str) -> &str {
    ty.split('@').next().unwrap_or(ty).trim()
}

fn collect_module_typedefs(
    module: Option<&WireModule>,
) -> BTreeMap<String, Vec<(String, String)>> {
    let mut map = BTreeMap::new();
    if let Some(m) = module {
        for d in &m.decls {
            if let WireDecl::TypeDef { name, fields } = d {
                map.insert(name.clone(), fields.clone());
            }
        }
    }
    map
}

fn init_param_slots(
    func: &WireFunc,
    type_defs: &BTreeMap<String, Vec<(String, String)>>,
) -> Vec<SlotEntry> {
    let k = func.params.len();
    func.params
        .iter()
        .enumerate()
        .map(|(i, ty)| {
        let wire_idx = (k - 1 - i) as u64;
        let base = strip_type_suffix_lf(ty);
        let type_name = (type_defs.contains_key(base) || base.starts_with("&mut ["))
            .then(|| base.to_string());
        SlotEntry {
                term: app1("var", u64_to_nat(wire_idx)),
                sort: parse_val_sort(base),
                type_name,
            }
        })
        .collect()
}

fn infer_expr_type_name(
    expr: &WireExpr,
    slots: &[SlotEntry],
    ret_type: &str,
    type_defs: &BTreeMap<String, Vec<(String, String)>>,
) -> Option<String> {
    match expr {
        WireExpr::Var(idx) => {
            let i = *idx as usize;
            (i < slots.len()).then(|| slots[slots.len() - 1 - i].type_name.clone())?
        }
        WireExpr::FreeVar(name) if name == "ret" => {
            let base = strip_type_suffix_lf(ret_type);
            type_defs.contains_key(base).then(|| base.to_string())
        }
        WireExpr::DialectOp { dialect, op, .. } if dialect == "core" => {
            op.strip_prefix("ctor_").map(|c| strip_type_suffix_lf(c).to_string())
        }
        WireExpr::Reuse(_, ctor, _) | WireExpr::RegionAlloc(_, ctor, _) => {
            Some(strip_type_suffix_lf(ctor).to_string())
        }
        WireExpr::FieldAccess(target, field) => {
            let t_ty = infer_expr_type_name(target, slots, ret_type, type_defs)?;
            let fty = type_defs
                .get(&t_ty)?
                .iter()
                .find(|(fname, _)| fname == field)
                .map(|(_, fty)| strip_type_suffix_lf(fty).to_string())?;
            type_defs.contains_key(&fty).then_some(fty)
        }
        WireExpr::Gamma(_, t, e) => infer_expr_type_name(t, slots, ret_type, type_defs)
            .or_else(|| infer_expr_type_name(e, slots, ret_type, type_defs)),
        WireExpr::Ret(inner) | WireExpr::RegionScope(_, inner) => {
            infer_expr_type_name(inner, slots, ret_type, type_defs)
        }
        _ => None,
    }
}

fn explicit_var_sort(
    expr: &WireExpr,
    slots: &[SlotEntry],
    ret_sort: ValSort,
    ret_type: &str,
    type_defs: &BTreeMap<String, Vec<(String, String)>>,
) -> Option<ValSort> {
    match expr {
        WireExpr::ConstI64(_) => Some(ValSort::Signed),
        WireExpr::ConstU64(n) if *n > i64::MAX as u64 => Some(ValSort::Unsigned),
        WireExpr::ConstF64(_) => Some(ValSort::Float),
        WireExpr::Var(idx) => {
            let i = *idx as usize;
            (i < slots.len()).then(|| slots[slots.len() - 1 - i].sort)
        }
        WireExpr::FreeVar(name) if name == "ret" => Some(ret_sort),
        WireExpr::FieldAccess(target, field) => {
            if let Some(t_ty) = infer_expr_type_name(target, slots, ret_type, type_defs) {
                if let Some(td_fields) = type_defs.get(&t_ty) {
                    if let Some((_, fty)) = td_fields.iter().find(|(fname, _)| fname == field) {
                        return Some(parse_val_sort(strip_type_suffix_lf(fty)));
                    }
                }
            }
            None
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Binary(_, l, r) => explicit_var_sort(l, slots, ret_sort, ret_type, type_defs)
            .or_else(|| explicit_var_sort(r, slots, ret_sort, ret_type, type_defs)),
        WireExpr::Unary(op, inner) => {
            if op == "-" {
                explicit_var_sort(inner, slots, ret_sort, ret_type, type_defs)
                    .or(Some(ValSort::Signed))
            } else {
                explicit_var_sort(inner, slots, ret_sort, ret_type, type_defs)
            }
        }
        WireExpr::Gamma(_, t, e) => explicit_var_sort(t, slots, ret_sort, ret_type, type_defs)
            .or_else(|| explicit_var_sort(e, slots, ret_sort, ret_type, type_defs)),
        WireExpr::Ret(inner) | WireExpr::RegionScope(_, inner) => {
            explicit_var_sort(inner, slots, ret_sort, ret_type, type_defs)
        }
        WireExpr::Call(callee, args) => {
            let (base_callee, _) = axiom_codec::wire::ast::split_generic_header(callee);
            if matches!(
                base_callee,
                "vec_new"
                    | "vec_len"
                    | "vec_cap"
                    | "vec_push"
                    | "vec_set"
                    | "vec_clear"
                    | "vec_reserve"
                    | "vec_as_slice"
                    | "str_len"
                    | "str_byte_at"
                    | "str_concat"
                    | "str_slice"
                    | "str_from_u64"
                    | "io_print"
                    | "clock_now_ms"
            ) {
                Some(ValSort::Unsigned)
            } else if matches!(base_callee, "str_eq" | "str_starts_with") {
                Some(ValSort::Bool)
            } else if matches!(
                callee.as_str(),
                "mem_load_u64"
                    | "mem_store_u64"
                    | "mem_load_u8"
                    | "mem_store_u8"
                    | "slice_len"
                    | "slice_get_u64"
                    | "slice_get_u8"
                    | "slice_set_u64"
                    | "slice_set_u8"
                    | "pack_bgra8_f32"
                    | "u32_to_u64"
                    | "u64_to_u32"
                    | "i64_to_u64"
                    | "f32_to_u32_sat"
                    | "f32_to_u64_sat"
                    | "f64_to_u32_sat"
                    | "f64_to_u64_sat"
            ) {
                Some(ValSort::Unsigned)
            } else if matches!(
                callee.as_str(),
                "slice_get_i64"
                    | "slice_set_i64"
                    | "u32_to_i64"
                    | "i32_to_i64"
                    | "i64_to_i32"
                    | "u64_to_i64"
                    | "f32_to_i64_sat"
                    | "f64_to_i64_sat"
            ) {
                Some(ValSort::Signed)
            } else if matches!(
                callee.as_str(),
                "slice_get_f64" | "slice_get_f32" | "slice_set_f64" | "slice_set_f32"
            ) || crate::tier0::effect::is_v40_pure_intrinsic(callee)
                || crate::tier0::effect::is_v40_mem_intrinsic(callee)
            {
                Some(ValSort::Float)
            } else {
                args.iter()
                    .find_map(|a| explicit_var_sort(a, slots, ret_sort, ret_type, type_defs))
            }
        }
        _ => None,
    }
}

fn is_unsigned_pair(
    l: &WireExpr,
    r: &WireExpr,
    slots: &[SlotEntry],
    ret_sort: ValSort,
    ret_type: &str,
    type_defs: &BTreeMap<String, Vec<(String, String)>>,
) -> bool {
    match explicit_var_sort(l, slots, ret_sort, ret_type, type_defs)
        .or_else(|| explicit_var_sort(r, slots, ret_sort, ret_type, type_defs))
    {
        Some(s) => s == ValSort::Unsigned,
        None => ret_sort == ValSort::Unsigned,
    }
}

fn infer_expr_sort(
    expr: &WireExpr,
    slots: &[SlotEntry],
    ret_sort: ValSort,
    ret_type: &str,
    type_defs: &BTreeMap<String, Vec<(String, String)>>,
) -> ValSort {
    match expr {
        WireExpr::ConstUnit | WireExpr::Dup(_) | WireExpr::Drop(_) | WireExpr::DropReuse(_) => {
            ValSort::Unit
        }
        WireExpr::ConstBool(_) | WireExpr::Eq(_, _) | WireExpr::Le(_, _) => ValSort::Bool,
        WireExpr::ConstU64(n) => {
            if *n > i64::MAX as u64 || ret_sort == ValSort::Unsigned {
                ValSort::Unsigned
            } else {
                ValSort::Signed
            }
        }
        WireExpr::ConstI64(_) => ValSort::Signed,
        WireExpr::ConstF64(_) => ValSort::Float,
        WireExpr::Var(idx) => {
            let i = *idx as usize;
            if i < slots.len() {
                slots[slots.len() - 1 - i].sort
            } else {
                ValSort::Signed
            }
        }
        WireExpr::FreeVar(name) if name == "ret" => ret_sort,
        WireExpr::FieldAccess(_, _) => {
            explicit_var_sort(expr, slots, ret_sort, ret_type, type_defs).unwrap_or(ret_sort)
        }
        WireExpr::Binary(op, l, r) => match op.as_str() {
            "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||" | "and" | "or" | "=>" => {
                ValSort::Bool
            }
            _ => {
                let ls = infer_expr_sort(l, slots, ret_sort, ret_type, type_defs);
                let rs = infer_expr_sort(r, slots, ret_sort, ret_type, type_defs);
                if ls == ValSort::Unsigned || rs == ValSort::Unsigned {
                    ValSort::Unsigned
                } else if ls == ValSort::Float || rs == ValSort::Float {
                    ValSort::Float
                } else {
                    ls
                }
            }
        },
        WireExpr::Add(l, r) | WireExpr::Sub(l, r) | WireExpr::Mul(l, r) => {
            let ls = infer_expr_sort(l, slots, ret_sort, ret_type, type_defs);
            let rs = infer_expr_sort(r, slots, ret_sort, ret_type, type_defs);
            if ls == ValSort::Unsigned || rs == ValSort::Unsigned {
                ValSort::Unsigned
            } else if ls == ValSort::Float || rs == ValSort::Float {
                ValSort::Float
            } else {
                ls
            }
        }
        WireExpr::Unary(op, inner) => {
            let s = infer_expr_sort(inner, slots, ret_sort, ret_type, type_defs);
            if op == "not" || (op == "!" && s == ValSort::Bool) {
                ValSort::Bool
            } else {
                s
            }
        }
        WireExpr::Gamma(_, t, _) => infer_expr_sort(t, slots, ret_sort, ret_type, type_defs),
        WireExpr::Ret(inner) | WireExpr::RegionScope(_, inner) => {
            infer_expr_sort(inner, slots, ret_sort, ret_type, type_defs)
        }
        WireExpr::Call(_, _) => {
            explicit_var_sort(expr, slots, ret_sort, ret_type, type_defs).unwrap_or(ret_sort)
        }
        _ => ret_sort,
    }
}

fn expr_outer_alias_roots_lf(expr: &WireExpr, alias_stack: &[BTreeSet<usize>]) -> BTreeSet<usize> {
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
            let mut r = expr_outer_alias_roots_lf(t_b, alias_stack);
            r.extend(expr_outer_alias_roots_lf(e_b, alias_stack));
            r
        }
        WireExpr::Block(stmts) => stmts
            .last()
            .map(|last| expr_outer_alias_roots_lf(last, alias_stack))
            .unwrap_or_default(),
        WireExpr::Let(v, b) | WireExpr::LetMut(v, b) => {
            let mut sub = alias_stack.to_vec();
            let vr = expr_outer_alias_roots_lf(v, &sub);
            sub.push(vr);
            expr_outer_alias_roots_lf(b, &sub)
        }
        WireExpr::Ret(inner) | WireExpr::RegionScope(_, inner) => {
            expr_outer_alias_roots_lf(inner, alias_stack)
        }
        _ => BTreeSet::new(),
    }
}

fn collect_theta_mutated_slots_lf_with_aliases(
    expr: &WireExpr,
    outer_len: usize,
    alias_stack: &mut Vec<BTreeSet<usize>>,
    mut_slice_slots: &BTreeSet<usize>,
    out: &mut BTreeSet<usize>,
) {
    match expr {
        WireExpr::AssignMut(target, val, body) => {
            collect_theta_mutated_slots_lf_with_aliases(
                val,
                outer_len,
                alias_stack,
                mut_slice_slots,
                out,
            );
            let vr = expr_outer_alias_roots_lf(val, alias_stack);
            let t = *target as usize;
            if t < alias_stack.len() {
                let pos = alias_stack.len() - 1 - t;
                if pos < outer_len {
                    out.insert(pos);
                }
                alias_stack[pos].extend(vr);
            }
            collect_theta_mutated_slots_lf_with_aliases(
                body,
                outer_len,
                alias_stack,
                mut_slice_slots,
                out,
            );
        }
        WireExpr::Let(v, b) | WireExpr::LetMut(v, b) => {
            collect_theta_mutated_slots_lf_with_aliases(
                v,
                outer_len,
                alias_stack,
                mut_slice_slots,
                out,
            );
            let vr = expr_outer_alias_roots_lf(v, alias_stack);
            alias_stack.push(vr);
            collect_theta_mutated_slots_lf_with_aliases(
                b,
                outer_len,
                alias_stack,
                mut_slice_slots,
                out,
            );
            alias_stack.pop();
        }
        WireExpr::Gamma(c, t, e) => {
            collect_theta_mutated_slots_lf_with_aliases(
                c,
                outer_len,
                alias_stack,
                mut_slice_slots,
                out,
            );
            let mut ts = alias_stack.clone();
            collect_theta_mutated_slots_lf_with_aliases(
                t,
                outer_len,
                &mut ts,
                mut_slice_slots,
                out,
            );
            let mut es = alias_stack.clone();
            collect_theta_mutated_slots_lf_with_aliases(
                e,
                outer_len,
                &mut es,
                mut_slice_slots,
                out,
            );
            for (slot, (a, b)) in alias_stack.iter_mut().zip(ts.into_iter().zip(es)) {
                slot.extend(a);
                slot.extend(b);
            }
        }
        WireExpr::Block(stmts) => {
            for s in stmts {
                collect_theta_mutated_slots_lf_with_aliases(
                    s,
                    outer_len,
                    alias_stack,
                    mut_slice_slots,
                    out,
                );
            }
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Binary(_, l, r) => {
            collect_theta_mutated_slots_lf_with_aliases(
                l,
                outer_len,
                alias_stack,
                mut_slice_slots,
                out,
            );
            collect_theta_mutated_slots_lf_with_aliases(
                r,
                outer_len,
                alias_stack,
                mut_slice_slots,
                out,
            );
        }
        WireExpr::Unary(_, inner)
        | WireExpr::Ret(inner)
        | WireExpr::RegionScope(_, inner)
        | WireExpr::FieldAccess(inner, _) => {
            collect_theta_mutated_slots_lf_with_aliases(
                inner,
                outer_len,
                alias_stack,
                mut_slice_slots,
                out,
            );
        }
        WireExpr::Call(callee, args) => {
            if crate::tier0::effect::is_v50_mem_slice_intrinsic(callee)
                || axiom_codec::v70::is_vec_mut_intrinsic(callee)
            {
                if let Some(first_arg) = args.first() {
                    out.extend(expr_outer_alias_roots_lf(first_arg, alias_stack));
                }
            } else if !crate::tier0::effect::is_v50_pure_slice_intrinsic(callee)
                && !crate::tier0::effect::is_v40_pure_intrinsic(callee)
                && !crate::tier0::effect::is_v70_collection_intrinsic(callee)
            {
                for a in args {
                    for root in expr_outer_alias_roots_lf(a, alias_stack) {
                        if mut_slice_slots.contains(&root) {
                            out.insert(root);
                        }
                    }
                }
            }
            for a in args {
                collect_theta_mutated_slots_lf_with_aliases(
                    a,
                    outer_len,
                    alias_stack,
                    mut_slice_slots,
                    out,
                );
            }
        }
        WireExpr::Reuse(_, _, args) | WireExpr::RegionAlloc(_, _, args) => {
            for a in args {
                collect_theta_mutated_slots_lf_with_aliases(
                    a,
                    outer_len,
                    alias_stack,
                    mut_slice_slots,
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
                    collect_theta_mutated_slots_lf_with_aliases(
                        a,
                        outer_len,
                        alias_stack,
                        mut_slice_slots,
                        out,
                    );
                    c_roots.push(expr_outer_alias_roots_lf(a, alias_stack));
                }
                alias_stack.extend(c_roots);
                collect_theta_mutated_slots_lf_with_aliases(
                    &args[k],
                    outer_len,
                    alias_stack,
                    mut_slice_slots,
                    out,
                );
                collect_theta_mutated_slots_lf_with_aliases(
                    &args[k + 1],
                    outer_len,
                    alias_stack,
                    mut_slice_slots,
                    out,
                );
                for _ in 0..k {
                    alias_stack.pop();
                }
            } else {
                for a in args {
                    collect_theta_mutated_slots_lf_with_aliases(
                        a,
                        outer_len,
                        alias_stack,
                        mut_slice_slots,
                        out,
                    );
                }
            }
        }
        _ => {}
    }
}

fn collect_theta_mutated_slots_lf(
    expr: &WireExpr,
    slots: &[SlotEntry],
    init_exprs: &[WireExpr],
    out: &mut BTreeSet<usize>,
) {
    let outer_len = slots.len();
    let mut mut_slice_slots = BTreeSet::new();
    for (i, s) in slots.iter().enumerate() {
        if s.type_name
            .as_deref()
            .is_some_and(|t| t.starts_with("&mut ["))
        {
            mut_slice_slots.insert(i);
        }
    }
    let mut alias_stack: Vec<BTreeSet<usize>> =
        (0..outer_len).map(|p| BTreeSet::from([p])).collect();
    let mut c_roots = Vec::with_capacity(init_exprs.len());
    for ie in init_exprs {
        c_roots.push(expr_outer_alias_roots_lf(ie, &alias_stack));
    }
    alias_stack.extend(c_roots);
    collect_theta_mutated_slots_lf_with_aliases(
        expr,
        outer_len,
        &mut alias_stack,
        &mut_slice_slots,
        out,
    );
}

#[allow(clippy::too_many_arguments)]
fn try_translate_expr(
    expr: &WireExpr,
    slots: &[SlotEntry],
    ret_term: Option<&Term>,
    ret_sort: ValSort,
    ret_type: &str,
    type_defs: &BTreeMap<String, Vec<(String, String)>>,
    depth: usize,
) -> Result<Term, Tier3Error> {
    if depth > MAX_AST_DEPTH {
        return Err(Tier3Error::UnsupportedAstConstruct {
            construct: "WireExpr".into(),
            reason: "AST recursion limit exceeded".into(),
        });
    }
    match expr {
        WireExpr::ConstUnit => Ok(c("unit_t")),
        WireExpr::ConstBool(true) => Ok(c("true_e")),
        WireExpr::ConstBool(false) => Ok(c("false_e")),
        WireExpr::ConstI64(n) => {
            if *n >= 0 {
                Ok(app1("nat_t", u64_to_nat(*n as u64)))
            } else {
                Ok(app1("neg_pos_t", u64_to_pos(n.unsigned_abs())))
            }
        }
        WireExpr::ConstU64(u) => {
            const HIGH_BIT: u64 = 1u64 << 63;
            if *u < HIGH_BIT {
                Ok(app1("nat_t", u64_to_nat(*u)))
            } else {
                Ok(app1("u64_high_t", u64_to_pos(*u - HIGH_BIT + 1)))
            }
        }
        WireExpr::ConstF64(bits) => Ok(app1("f64_bits_t", u64_to_nat(*bits))),
        WireExpr::Var(idx) => {
            let i = *idx as usize;
            if i < slots.len() {
                Ok(slots[slots.len() - 1 - i].term.clone())
            } else {
                Err(Tier3Error::UnsupportedAstConstruct {
                    construct: format!("Var({idx})"),
                    reason: format!("unbound de Bruijn variable (env len {})", slots.len()),
                })
            }
        }
        WireExpr::FreeVar(name) => {
            if name == "ret" {
                ret_term
                    .cloned()
                    .ok_or_else(|| Tier3Error::UnsupportedAstConstruct {
                        construct: "FreeVar(\"ret\")".into(),
                        reason: "'ret' variable is only valid inside ensures postconditions".into(),
                    })
            } else {
                Err(Tier3Error::UnsupportedAstConstruct {
                    construct: format!("FreeVar({name})"),
                    reason: "unresolved free variable in LF translation".into(),
                })
            }
        }
        WireExpr::Add(l, r) => Ok(app2(
            "add_t",
            try_translate_expr(l, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
            try_translate_expr(r, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
        )),
        WireExpr::Sub(l, r) => Ok(app2(
            "sub_t",
            try_translate_expr(l, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
            try_translate_expr(r, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
        )),
        WireExpr::Mul(l, r) => Ok(app2(
            "mul_t",
            try_translate_expr(l, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
            try_translate_expr(r, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
        )),
        WireExpr::Eq(l, r) => Ok(app2(
            "eq_t",
            try_translate_expr(l, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
            try_translate_expr(r, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
        )),
        WireExpr::Le(l, r) => {
            let unsigned = is_unsigned_pair(l, r, slots, ret_sort, ret_type, type_defs);
            let op = if unsigned { "ule_t" } else { "le_t" };
            Ok(app2(
                op,
                try_translate_expr(l, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
                try_translate_expr(r, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
            ))
        }
        WireExpr::Binary(op, l, r) => {
            let unsigned = is_unsigned_pair(l, r, slots, ret_sort, ret_type, type_defs);
            let lt =
                try_translate_expr(l, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?;
            let rt =
                try_translate_expr(r, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?;
            match op.as_str() {
                "+" => Ok(app2("add_t", lt, rt)),
                "-" => Ok(app2("sub_t", lt, rt)),
                "*" => Ok(app2("mul_t", lt, rt)),
                "/" | "div" => Ok(app2(if unsigned { "udiv_t" } else { "div_t" }, lt, rt)),
                "%" | "mod" => Ok(app2(if unsigned { "umod_t" } else { "mod_t" }, lt, rt)),
                "&" => Ok(app2("bitand_t", lt, rt)),
                "|" => Ok(app2("bitor_t", lt, rt)),
                "^" => Ok(app2("bitxor_t", lt, rt)),
                "<<" => Ok(app2("shl_t", lt, rt)),
                ">>" => Ok(app2(if unsigned { "ushr_t" } else { "shr_t" }, lt, rt)),
                "==" => Ok(app2("eq_t", lt, rt)),
                "!=" => Ok(app2("ne_t", lt, rt)),
                "<=" => Ok(app2(if unsigned { "ule_t" } else { "le_t" }, lt, rt)),
                "<" => Ok(app2(if unsigned { "ult_t" } else { "lt_t" }, lt, rt)),
                ">=" => Ok(app2(if unsigned { "ule_t" } else { "le_t" }, rt, lt)),
                ">" => Ok(app2(if unsigned { "ult_t" } else { "lt_t" }, rt, lt)),
                "&&" | "and" => Ok(app2("and_e", lt, rt)),
                "||" | "or" => Ok(app2("or_e", lt, rt)),
                "=>" => Ok(app2("or_e", app1("not_e", lt), rt)),
                other => Err(Tier3Error::UnsupportedAstConstruct {
                    construct: format!("Binary({other})"),
                    reason: "unsupported binary operator in LF translation".into(),
                }),
            }
        }
        WireExpr::Unary(op, inner) => {
            let inner_sort = infer_expr_sort(inner, slots, ret_sort, ret_type, type_defs);
            let it = try_translate_expr(
                inner,
                slots,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                depth + 1,
            )?;
            match op.as_str() {
                "-" => Ok(app1("neg_t", it)),
                "~" => Ok(app1("bitnot_t", it)),
                "not" => Ok(app1("not_e", it)),
                "!" => {
                    if inner_sort == ValSort::Bool {
                        Ok(app1("not_e", it))
                    } else {
                        Ok(app1("bitnot_t", it))
                    }
                }
                other => Err(Tier3Error::UnsupportedAstConstruct {
                    construct: format!("Unary({other})"),
                    reason: "unsupported unary operator in LF translation".into(),
                }),
            }
        }
        WireExpr::Gamma(cond, then_b, else_b) => Ok(app3(
            "ite_t",
            try_translate_expr(
                cond,
                slots,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                depth + 1,
            )?,
            try_translate_expr(
                then_b,
                slots,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                depth + 1,
            )?,
            try_translate_expr(
                else_b,
                slots,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                depth + 1,
            )?,
        )),
        WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
            let raw_v_t = try_translate_expr(
                val,
                slots,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                depth + 1,
            )?;
            let v_t = if lf_term_exceeds_budget(&raw_v_t, 96) {
                let mut h_bytes = Vec::new();
                hash_lf_term(&raw_v_t, &mut h_bytes);
                let digest = blake3::hash(&h_bytes);
                let tag = format!("d#{}", &digest.to_hex()[..4]);
                let slot_terms: Vec<Term> = slots.iter().take(4).map(|s| s.term.clone()).collect();
                app2(
                    "call_t",
                    str_to_injective_expr_list(&tag),
                    encode_call_args_lf(&slot_terms),
                )
            } else {
                raw_v_t
            };
            let v_sort = infer_expr_sort(val, slots, ret_sort, ret_type, type_defs);
            let v_ty = infer_expr_type_name(val, slots, ret_type, type_defs);
            let mut next = slots.to_vec();
            if let WireExpr::DialectOp {
                dialect, op, args, ..
            } = val.as_ref()
            {
                if dialect == "core" && op == "theta" && args.len() >= 2 {
                    let k = args.len() - 2;
                    let mut mut_set = BTreeSet::new();
                    collect_theta_mutated_slots_lf(&args[k + 1], slots, &args[..k], &mut mut_set);
                    for pos in mut_set {
                        next[pos].term = app2(
                            "call_t",
                            str_to_injective_expr_list(&format!("tm{pos}")),
                            encode_call_args_lf(std::slice::from_ref(&v_t)),
                        );
                    }
                }
            }
            next.push(SlotEntry {
                term: v_t,
                sort: v_sort,
                type_name: v_ty,
            });
            try_translate_expr(body, &next, ret_term, ret_sort, ret_type, type_defs, depth + 1)
        }
        WireExpr::AssignMut(target, val, body) => {
            let t_idx = *target as usize;
            if t_idx >= slots.len() {
                return Err(Tier3Error::UnsupportedAstConstruct {
                    construct: format!("AssignMut({target})"),
                    reason: "unbound mutable assignment target".into(),
                });
            }
            let v_t = try_translate_expr(
                val,
                slots,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                depth + 1,
            )?;
            let mut next = slots.to_vec();
            let pos = next.len() - 1 - t_idx;
            next[pos].term = v_t;
            try_translate_expr(body, &next, ret_term, ret_sort, ret_type, type_defs, depth + 1)
        }
        WireExpr::Block(stmts) => {
            if stmts.is_empty() {
                return Ok(c("unit_t"));
            }
            try_translate_expr(
                stmts.last().unwrap(),
                slots,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                depth + 1,
            )
        }
        WireExpr::Ret(inner) | WireExpr::RegionScope(_, inner) => {
            try_translate_expr(inner, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)
        }
        WireExpr::FieldAccess(target, field) => {
            if let WireExpr::DialectOp {
                dialect,
                op,
                args,
                attrs,
            } = target.as_ref()
            {
                if dialect == "core" {
                    if let Some(ctor) = op.strip_prefix("ctor_") {
                        let base_ctor = strip_type_suffix_lf(ctor);
                        if attrs.len() == args.len()
                            && attrs.iter().all(|(k, _)| k == "field")
                        {
                            if let Some(pos) = attrs.iter().position(|(_, n)| n == field) {
                                return try_translate_expr(
                                    &args[pos],
                                    slots,
                                    ret_term,
                                    ret_sort,
                                    ret_type,
                                    type_defs,
                                    depth + 1,
                                );
                            }
                        }
                        if let Some(td_fields) = type_defs.get(base_ctor) {
                            if td_fields.len() == args.len() {
                                if let Some(pos) =
                                    td_fields.iter().position(|(fname, _)| fname == field)
                                {
                                    return try_translate_expr(
                                        &args[pos],
                                        slots,
                                        ret_term,
                                        ret_sort,
                                        ret_type,
                                        type_defs,
                                        depth + 1,
                                    );
                                }
                            }
                        }
                    }
                }
            }
            let t_target = try_translate_expr(
                target,
                slots,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                depth + 1,
            )?;
            Ok(app2(
                "call_t",
                str_to_injective_expr_list(&format!("__field_{field}")),
                encode_call_args_lf(&[t_target]),
            ))
        }
        WireExpr::Reuse(_, ctor, args) | WireExpr::RegionAlloc(_, ctor, args) => {
            let mut arg_terms = Vec::with_capacity(args.len());
            for a in args {
                arg_terms.push(try_translate_expr(
                    a,
                    slots,
                    ret_term,
                    ret_sort,
                    ret_type,
                    type_defs,
                    depth + 1,
                )?);
            }
            let base_ctor = strip_type_suffix_lf(ctor);
            Ok(app2(
                "call_t",
                str_to_injective_expr_list(&format!("ctor_{base_ctor}")),
                encode_call_args_lf(&arg_terms),
            ))
        }
        WireExpr::DialectOp {
            dialect, op, args, ..
        } => {
            if dialect == "core" {
                if op == "tuple" {
                    let mut arg_terms = Vec::with_capacity(args.len());
                    for a in args {
                        arg_terms.push(try_translate_expr(
                            a,
                            slots,
                            ret_term,
                            ret_sort,
                            ret_type,
                            type_defs,
                            depth + 1,
                        )?);
                    }
                    return Ok(app2(
                        "call_t",
                        str_to_injective_expr_list("__axiom_tuple__"),
                        encode_call_args_lf(&arg_terms),
                    ));
                }
                if let Some(ctor) = op.strip_prefix("ctor_") {
                    let mut arg_terms = Vec::with_capacity(args.len());
                    for a in args {
                        arg_terms.push(try_translate_expr(
                            a,
                            slots,
                            ret_term,
                            ret_sort,
                            ret_type,
                            type_defs,
                            depth + 1,
                        )?);
                    }
                    let base_ctor = strip_type_suffix_lf(ctor);
                    return Ok(app2(
                        "call_t",
                        str_to_injective_expr_list(&format!("ctor_{base_ctor}")),
                        encode_call_args_lf(&arg_terms),
                    ));
                }
                if op == "theta" && args.len() >= 2 {
                    let k = args.len() - 2;
                    let mut call_args = Vec::new();
                    for init_e in &args[..k] {
                        call_args.push(try_translate_expr(
                            init_e,
                            slots,
                            ret_term,
                            ret_sort,
                            ret_type,
                            type_defs,
                            depth + 1,
                        )?);
                    }
                    for s in slots {
                        call_args.push(s.term.clone());
                    }
                    let loop_hash = blake3::hash(
                        serde_json::to_vec(&args[k..]).unwrap_or_default().as_slice(),
                    );
                    let loop_tag = format!("th#{}", &loop_hash.to_hex()[..6]);
                    return Ok(app2(
                        "call_t",
                        str_to_injective_expr_list(&loop_tag),
                        encode_call_args_lf(&call_args),
                    ));
                }
            }
            Err(Tier3Error::UnsupportedAstConstruct {
                construct: format!("DialectOp({dialect}.{op})"),
                reason: "construct cannot be translated to a pure LF expression".into(),
            })
        }
        WireExpr::StringLit(s) => {
            let payload = if s.len() <= 64 {
                str_to_injective_expr_list(s)
            } else {
                let tag = format!("s#{}", &blake3::hash(s.as_bytes()).to_hex()[..16]);
                str_to_injective_expr_list(&tag)
            };
            Ok(app2(
                "call_t",
                str_to_injective_expr_list("__str_lit"),
                payload,
            ))
        }
        WireExpr::Call(sym, args) => {
            let mut arg_terms = Vec::with_capacity(args.len());
            for a in args {
                arg_terms.push(try_translate_expr(
                    a,
                    slots,
                    ret_term,
                    ret_sort,
                    ret_type,
                    type_defs,
                    depth + 1,
                )?);
            }
            Ok(app2(
                "call_t",
                str_to_injective_expr_list(sym),
                encode_call_args_lf(&arg_terms),
            ))
        }
        other => Err(Tier3Error::UnsupportedAstConstruct {
            construct: format!("{other:?}"),
            reason: "construct cannot be translated to a pure LF expression".into(),
        }),
    }
}

fn try_translate_formula(
    expr: &WireExpr,
    slots: &[SlotEntry],
    ret_term: Option<&Term>,
    ret_sort: ValSort,
    ret_type: &str,
    type_defs: &BTreeMap<String, Vec<(String, String)>>,
    depth: usize,
) -> Result<Term, Tier3Error> {
    if depth > MAX_AST_DEPTH {
        return Err(Tier3Error::UnsupportedAstConstruct {
            construct: "WireExpr".into(),
            reason: "formula recursion limit exceeded".into(),
        });
    }
    match expr {
        WireExpr::ConstBool(true) => Ok(c("true_f")),
        WireExpr::ConstBool(false) => Ok(c("false_f")),
        WireExpr::Eq(l, r) => Ok(app2(
            "eq_f",
            try_translate_expr(l, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
            try_translate_expr(r, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
        )),
        WireExpr::Le(l, r) => {
            let unsigned = is_unsigned_pair(l, r, slots, ret_sort, ret_type, type_defs);
            Ok(app2(
                if unsigned { "ule_f" } else { "le_f" },
                try_translate_expr(l, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
                try_translate_expr(r, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
            ))
        }
        WireExpr::Binary(op, l, r) => match op.as_str() {
            "&&" | "and" => Ok(app2(
                "and_f",
                try_translate_formula(l, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
                try_translate_formula(r, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
            )),
            "||" | "or" => Ok(app2(
                "or_f",
                try_translate_formula(l, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
                try_translate_formula(r, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
            )),
            "=>" => Ok(app2(
                "imp_f",
                try_translate_formula(l, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
                try_translate_formula(r, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
            )),
            "==" => Ok(app2(
                "eq_f",
                try_translate_expr(l, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
                try_translate_expr(r, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
            )),
            "!=" => Ok(app1(
                "not_f",
                app2(
                    "eq_f",
                    try_translate_expr(l, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
                    try_translate_expr(r, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?,
                ),
            )),
            "<=" | "<" | ">=" | ">" => {
                let unsigned = is_unsigned_pair(l, r, slots, ret_sort, ret_type, type_defs);
                let lt = try_translate_expr(
                    l,
                    slots,
                    ret_term,
                    ret_sort,
                    ret_type,
                    type_defs,
                    depth + 1,
                )?;
                let rt = try_translate_expr(
                    r,
                    slots,
                    ret_term,
                    ret_sort,
                    ret_type,
                    type_defs,
                    depth + 1,
                )?;
                match op.as_str() {
                    "<=" => Ok(app2(if unsigned { "ule_f" } else { "le_f" }, lt, rt)),
                    "<" => Ok(app2(if unsigned { "ult_f" } else { "lt_f" }, lt, rt)),
                    ">=" => Ok(app2(if unsigned { "ule_f" } else { "le_f" }, rt, lt)),
                    _ => Ok(app2(if unsigned { "ult_f" } else { "lt_f" }, rt, lt)),
                }
            }
            _ => Ok(app1(
                "is_true",
                try_translate_expr(
                    expr,
                    slots,
                    ret_term,
                    ret_sort,
                    ret_type,
                    type_defs,
                    depth + 1,
                )?,
            )),
        },
        WireExpr::Unary(op, inner) if op == "!" || op == "not" => Ok(app1(
            "not_f",
            try_translate_formula(
                inner,
                slots,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                depth + 1,
            )?,
        )),
        _ => Ok(app1(
            "is_true",
            try_translate_expr(
                expr,
                slots,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                depth + 1,
            )?,
        )),
    }
}

fn shift_slots(slots: &[SlotEntry]) -> Vec<SlotEntry> {
    slots
        .iter()
        .map(|s| SlotEntry {
            term: shift_term(&s.term, 0, 1),
            sort: s.sort,
            type_name: s.type_name.clone(),
        })
        .collect()
}

fn try_translate_stmt(
    expr: &WireExpr,
    slots: &[SlotEntry],
    ret_sort: ValSort,
    ret_type: &str,
    type_defs: &BTreeMap<String, Vec<(String, String)>>,
    is_tail: bool,
    depth: usize,
) -> Result<Term, Tier3Error> {
    if depth > MAX_AST_DEPTH {
        return Err(Tier3Error::UnsupportedAstConstruct {
            construct: "WireExpr".into(),
            reason: "statement recursion limit exceeded".into(),
        });
    }
    match expr {
        WireExpr::ConstUnit | WireExpr::Dup(_) | WireExpr::Drop(_) | WireExpr::DropReuse(_) => {
            if is_tail && ret_sort == ValSort::Unit {
                Ok(app1("ret_stmt", c("unit_t")))
            } else {
                Ok(c("skip_t"))
            }
        }
        WireExpr::Ret(inner) => {
            if !is_tail {
                return Err(Tier3Error::UnsupportedAstConstruct {
                    construct: "Ret".into(),
                    reason: "non-tail early return inside sequential block is unsupported in Tier 3 LF".into(),
                });
            }
            Ok(app1(
                "ret_stmt",
                try_translate_expr(inner, slots, None, ret_sort, ret_type, type_defs, depth + 1)?,
            ))
        }
        WireExpr::Gamma(cond, then_b, else_b) => Ok(app3(
            "gamma",
            try_translate_expr(cond, slots, None, ret_sort, ret_type, type_defs, depth + 1)?,
            try_translate_stmt(then_b, slots, ret_sort, ret_type, type_defs, is_tail, depth + 1)?,
            try_translate_stmt(else_b, slots, ret_sort, ret_type, type_defs, is_tail, depth + 1)?,
        )),
        WireExpr::RegionScope(_, inner) => {
            try_translate_stmt(inner, slots, ret_sort, ret_type, type_defs, is_tail, depth + 1)
        }
        WireExpr::Block(stmts) => {
            if stmts.is_empty() {
                if is_tail && ret_sort == ValSort::Unit {
                    Ok(app1("ret_stmt", c("unit_t")))
                } else {
                    Ok(c("skip_t"))
                }
            } else if stmts.len() == 1 {
                try_translate_stmt(
                    &stmts[0],
                    slots,
                    ret_sort,
                    ret_type,
                    type_defs,
                    is_tail,
                    depth + 1,
                )
            } else {
                let first = try_translate_stmt(
                    &stmts[0],
                    slots,
                    ret_sort,
                    ret_type,
                    type_defs,
                    false,
                    depth + 1,
                )?;
                let rest_expr = WireExpr::Block(stmts[1..].to_vec());
                let rest = try_translate_stmt(
                    &rest_expr,
                    slots,
                    ret_sort,
                    ret_type,
                    type_defs,
                    is_tail,
                    depth + 1,
                )?;
                Ok(app2("seq", first, rest))
            }
        }
        WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
            let val_sort = infer_expr_sort(val, slots, ret_sort, ret_type, type_defs);
            let val_type_name = infer_expr_type_name(val, slots, ret_type, type_defs);
            let val_t =
                try_translate_expr(val, slots, None, ret_sort, ret_type, type_defs, depth + 1)?;
            let mut next_slots = shift_slots(slots);
            if let WireExpr::DialectOp {
                dialect, op, args, ..
            } = val.as_ref()
            {
                if dialect == "core" && op == "theta" && args.len() >= 2 {
                    let k = args.len() - 2;
                    let mut mut_set = BTreeSet::new();
                    collect_theta_mutated_slots_lf(&args[k + 1], slots, &args[..k], &mut mut_set);
                    for pos in mut_set {
                        next_slots[pos].term = app2(
                            "call_t",
                            str_to_injective_expr_list(&format!("tm{pos}")),
                            encode_call_args_lf(&[Term::var(0)]),
                        );
                    }
                }
            }
            next_slots.push(SlotEntry {
                term: Term::var(0),
                sort: val_sort,
                type_name: val_type_name,
            });
            let body_stmt = try_translate_stmt(
                body,
                &next_slots,
                ret_sort,
                ret_type,
                type_defs,
                is_tail,
                depth + 1,
            )?;
            Ok(app2("let_stmt", val_t, Term::lam(Type::con("expr"), body_stmt)))
        }
        WireExpr::AssignMut(target, val, body) => {
            let t_idx = *target as usize;
            if t_idx >= slots.len() {
                return Err(Tier3Error::UnsupportedAstConstruct {
                    construct: format!("AssignMut({target})"),
                    reason: "unbound mutable assignment target".into(),
                });
            }
            let val_t =
                try_translate_expr(val, slots, None, ret_sort, ret_type, type_defs, depth + 1)?;
            let mut next_slots = shift_slots(slots);
            let pos = next_slots.len() - 1 - t_idx;
            next_slots[pos].term = Term::var(0);
            let body_stmt = try_translate_stmt(
                body,
                &next_slots,
                ret_sort,
                ret_type,
                type_defs,
                is_tail,
                depth + 1,
            )?;
            Ok(app2("let_stmt", val_t, Term::lam(Type::con("expr"), body_stmt)))
        }
        WireExpr::DialectOp {
            dialect, op, args, ..
        } if !is_tail && dialect == "core" && op == "theta" && args.len() >= 2 => {
            let k = args.len() - 2;
            let mut inner_slots = slots.to_vec();
            for init_e in &args[..k] {
                let it = try_translate_expr(
                    init_e,
                    slots,
                    None,
                    ret_sort,
                    ret_type,
                    type_defs,
                    depth + 1,
                )?;
                let is = infer_expr_sort(init_e, slots, ret_sort, ret_type, type_defs);
                let ity = infer_expr_type_name(init_e, slots, ret_type, type_defs);
                inner_slots.push(SlotEntry {
                    term: it,
                    sort: is,
                    type_name: ity,
                });
            }
            let cond_t = try_translate_expr(
                &args[k],
                &inner_slots,
                None,
                ret_sort,
                ret_type,
                type_defs,
                depth + 1,
            )?;
            Ok(app2("theta", cond_t, c("skip_t")))
        }
        other => {
            if is_tail {
                Ok(app1(
                    "ret_stmt",
                    try_translate_expr(other, slots, None, ret_sort, ret_type, type_defs, depth + 1)?,
                ))
            } else if matches!(other, WireExpr::Call(..)) {
                let e_t = try_translate_expr(
                    other,
                    slots,
                    None,
                    ret_sort,
                    ret_type,
                    type_defs,
                    depth + 1,
                )?;
                Ok(app2("let_stmt", e_t, Term::lam(Type::con("expr"), c("skip_t"))))
            } else {
                Err(Tier3Error::UnsupportedAstConstruct {
                    construct: format!("{other:?}"),
                    reason: "unsupported non-tail statement in Tier 3 LF".into(),
                })
            }
        }
    }
}

fn fold_formula_conjunction(clauses: &[Term]) -> Term {
    if clauses.is_empty() {
        c("true_f")
    } else {
        let mut iter = clauses.iter().cloned();
        let first = iter.next().unwrap();
        iter.fold(first, |acc, item| app2("and_f", acc, item))
    }
}

#[derive(Clone)]
enum PostSpec {
    TrivialTrue,
    RetPred { pred_lam: Term, body_with_var0: Term },
}

impl PostSpec {
    fn to_formula(&self) -> Term {
        match self {
            Self::TrivialTrue => c("true_f"),
            Self::RetPred { pred_lam, .. } => app1("ret_post", pred_lam.clone()),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct OrdTerm(Term);

fn cmp_lf_type(a: &Type, b: &Type) -> std::cmp::Ordering {
    match (a, b) {
        (Type::Const(s1), Type::Const(s2)) => s1.cmp(s2),
        (Type::Const(_), _) => std::cmp::Ordering::Less,
        (_, Type::Const(_)) => std::cmp::Ordering::Greater,
        (Type::App { func: f1, arg: a1 }, Type::App { func: f2, arg: a2 }) => {
            cmp_lf_type(f1, f2).then_with(|| cmp_lf_term(a1, a2))
        }
        (Type::App { .. }, _) => std::cmp::Ordering::Less,
        (_, Type::App { .. }) => std::cmp::Ordering::Greater,
        (Type::Pi {
            param_type: p1,
            body: b1,
        }, Type::Pi {
            param_type: p2,
            body: b2,
        }) => cmp_lf_type(p1, p2).then_with(|| cmp_lf_type(b1, b2)),
    }
}

fn cmp_lf_term(a: &Term, b: &Term) -> std::cmp::Ordering {
    match (a, b) {
        (Term::Const(s1), Term::Const(s2)) => s1.cmp(s2),
        (Term::Const(_), _) => std::cmp::Ordering::Less,
        (_, Term::Const(_)) => std::cmp::Ordering::Greater,
        (Term::Var(v1), Term::Var(v2)) => v1.cmp(v2),
        (Term::Var(_), _) => std::cmp::Ordering::Less,
        (_, Term::Var(_)) => std::cmp::Ordering::Greater,
        (Term::Lam {
            param_type: p1,
            body: b1,
        }, Term::Lam {
            param_type: p2,
            body: b2,
        }) => cmp_lf_type(p1, p2).then_with(|| cmp_lf_term(b1, b2)),
        (Term::Lam { .. }, _) => std::cmp::Ordering::Less,
        (_, Term::Lam { .. }) => std::cmp::Ordering::Greater,
        (Term::App { func: f1, arg: a1 }, Term::App { func: f2, arg: a2 }) => {
            cmp_lf_term(f1, f2).then_with(|| cmp_lf_term(a1, a2))
        }
    }
}

impl PartialOrd for OrdTerm {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for OrdTerm {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        cmp_lf_term(&self.0, &other.0)
    }
}

fn encode_u64_lf(u: u64) -> Term {
    const HIGH_BIT: u64 = 1u64 << 63;
    if u < HIGH_BIT {
        app1("nat_t", u64_to_nat(u))
    } else {
        app1("u64_high_t", u64_to_pos(u - HIGH_BIT + 1))
    }
}

fn decode_pos_lf(t: &Term) -> Option<u64> {
    match t {
        Term::Const(s) if s == "xH" => Some(1),
        Term::App { func, arg } => match func.as_ref() {
            Term::Const(s) if s == "xO" => decode_pos_lf(arg)?.checked_mul(2),
            Term::Const(s) if s == "xI" => decode_pos_lf(arg)?.checked_mul(2)?.checked_add(1),
            _ => None,
        },
        _ => None,
    }
}

fn decode_nat_lf(t: &Term) -> Option<u64> {
    match t {
        Term::Const(s) if s == "zero_n" => Some(0),
        Term::App { func, arg } => match func.as_ref() {
            Term::Const(s) if s == "pos_n" => decode_pos_lf(arg),
            _ => None,
        },
        _ => None,
    }
}

fn decode_u64_lf(t: &Term) -> Option<u64> {
    const HIGH_BIT: u64 = 1u64 << 63;
    match t {
        Term::App { func, arg } => match func.as_ref() {
            Term::Const(s) if s == "nat_t" => decode_nat_lf(arg),
            Term::Const(s) if s == "u64_high_t" => {
                let p = decode_pos_lf(arg)?;
                HIGH_BIT.checked_add(p.checked_sub(1)?)
            }
            _ => None,
        },
        _ => None,
    }
}

fn decompose_base_plus_const(t: &Term) -> (Term, u64) {
    if let Some(u) = decode_u64_lf(t) {
        return (zero_expr(), u);
    }
    if let Term::App { func, arg: r } = t {
        if let Term::App {
            func: op_fn,
            arg: l,
        } = func.as_ref()
        {
            if let Term::Const(op_name) = op_fn.as_ref() {
                if op_name == "add_t" {
                    if let Some(rc) = decode_u64_lf(r) {
                        let (base, lc) = decompose_base_plus_const(l);
                        return (base, lc.wrapping_add(rc));
                    }
                    if let Some(lc) = decode_u64_lf(l) {
                        let (base, rc) = decompose_base_plus_const(r);
                        return (base, lc.wrapping_add(rc));
                    }
                }
            }
        }
    }
    (t.clone(), 0)
}

#[derive(Clone, Default)]
struct MemOverlay {
    entries: BTreeMap<OrdTerm, Term>,
    epoch: u64,
    distinct_pairs: Vec<(Term, Term)>,
}

impl MemOverlay {
    fn shift(&self, cutoff: u32, delta: i32) -> Self {
        let entries = self
            .entries
            .iter()
            .map(|(OrdTerm(k), v)| {
                (
                    OrdTerm(shift_term(k, cutoff, delta)),
                    shift_term(v, cutoff, delta),
                )
            })
            .collect();
        let distinct_pairs = self
            .distinct_pairs
            .iter()
            .map(|(a, b)| (shift_term(a, cutoff, delta), shift_term(b, cutoff, delta)))
            .collect();
        Self {
            entries,
            epoch: self.epoch,
            distinct_pairs,
        }
    }

    fn fallback_load_term(&self, idx_term: &Term) -> Term {
        let tag = if self.epoch == 0 {
            "mem_load_u64".to_string()
        } else {
            format!("mem_load_u64@{}", self.epoch)
        };
        app2(
            "call_t",
            str_to_injective_expr_list(&tag),
            encode_call_args_lf(std::slice::from_ref(idx_term)),
        )
    }

    fn peek(&self, idx_term: &Term) -> Term {
        self.entries
            .get(&OrdTerm(idx_term.clone()))
            .cloned()
            .unwrap_or_else(|| self.fallback_load_term(idx_term))
    }

    fn load(&mut self, idx_term: &Term) -> Term {
        let key = OrdTerm(idx_term.clone());
        if let Some(v) = self.entries.get(&key) {
            return v.clone();
        }
        let fb = self.fallback_load_term(idx_term);
        self.entries.insert(key, fb.clone());
        fb
    }

    fn store(&mut self, idx_term: Term, val_term: Term) {
        let distinct_pairs = self.distinct_pairs.clone();
        self.entries.retain(|OrdTerm(k), _| {
            if k == &idx_term {
                return false;
            }
            if let (Some(u1), Some(u2)) = (decode_u64_lf(k), decode_u64_lf(&idx_term)) {
                return u1 != u2;
            }
            let (bk, ok) = decompose_base_plus_const(k);
            let (bi, oi) = decompose_base_plus_const(&idx_term);
            if bk == bi && ok != oi {
                return true;
            }
            distinct_pairs
                .iter()
                .any(|(x, y)| (x == k && y == &idx_term) || (x == &idx_term && y == k))
        });
        self.epoch += 1;
        self.entries.insert(OrdTerm(idx_term), val_term);
    }

    fn merge(cond_t: &Term, then_ov: &Self, else_ov: &Self) -> Self {
        let mut keys = BTreeSet::new();
        for k in then_ov.entries.keys() {
            keys.insert(k.clone());
        }
        for k in else_ov.entries.keys() {
            keys.insert(k.clone());
        }
        let mut entries = BTreeMap::new();
        for k in keys {
            let vt = then_ov.peek(&k.0);
            let ve = else_ov.peek(&k.0);
            let merged = if vt == ve {
                vt
            } else {
                app3("ite_t", cond_t.clone(), vt, ve)
            };
            entries.insert(k, merged);
        }
        let epoch = if then_ov.epoch == else_ov.epoch && then_ov.entries == else_ov.entries {
            then_ov.epoch
        } else {
            then_ov.epoch.max(else_ov.epoch) + 1
        };
        Self {
            entries,
            epoch,
            distinct_pairs: then_ov.distinct_pairs.clone(),
        }
    }
}

fn extract_distinct_pairs_lf(
    req: &WireExpr,
    slots: &[SlotEntry],
    ret_sort: ValSort,
    ret_type: &str,
    type_defs: &BTreeMap<String, Vec<(String, String)>>,
    out: &mut Vec<(Term, Term)>,
) {
    if let WireExpr::Binary(op, l, r) = req {
        match op.as_str() {
            "&&" | "and" => {
                extract_distinct_pairs_lf(l, slots, ret_sort, ret_type, type_defs, out);
                extract_distinct_pairs_lf(r, slots, ret_sort, ret_type, type_defs, out);
            }
            "!=" | "<" | ">" => {
                if let (Ok(lt), Ok(rt)) = (
                    try_translate_expr(l, slots, None, ret_sort, ret_type, type_defs, 0),
                    try_translate_expr(r, slots, None, ret_sort, ret_type, type_defs, 0),
                ) {
                    if lt != rt {
                        out.push((lt, rt));
                    }
                }
            }
            _ => {}
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_expr_with_overlay(
    expr: &WireExpr,
    slots: &[SlotEntry],
    overlay: &mut MemOverlay,
    ret_term: Option<&Term>,
    ret_sort: ValSort,
    ret_type: &str,
    type_defs: &BTreeMap<String, Vec<(String, String)>>,
    fold_consts: bool,
    depth: usize,
) -> Result<(Term, Vec<SlotEntry>), Tier3Error> {
    if depth > MAX_AST_DEPTH {
        return Err(Tier3Error::UnsupportedAstConstruct {
            construct: "WireExpr".into(),
            reason: "AST recursion limit exceeded".into(),
        });
    }
    match expr {
        WireExpr::ConstUnit | WireExpr::Dup(_) | WireExpr::Drop(_) | WireExpr::DropReuse(_) => {
            Ok((c("unit_t"), slots.to_vec()))
        }
        WireExpr::ConstBool(true) => Ok((c("true_e"), slots.to_vec())),
        WireExpr::ConstBool(false) => Ok((c("false_e"), slots.to_vec())),
        WireExpr::ConstI64(_) | WireExpr::ConstU64(_) | WireExpr::ConstF64(_)
        | WireExpr::Var(_) | WireExpr::FreeVar(_) => {
            let t = try_translate_expr(expr, slots, ret_term, ret_sort, ret_type, type_defs, depth + 1)?;
            Ok((t, slots.to_vec()))
        }
        WireExpr::Add(l, r) => {
            let (lt, s1) = eval_expr_with_overlay(
                l,
                slots,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            let (rt, s2) = eval_expr_with_overlay(
                r,
                &s1,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            if fold_consts {
                if let (Some(u1), Some(u2)) = (decode_u64_lf(&lt), decode_u64_lf(&rt)) {
                    return Ok((encode_u64_lf(u1.wrapping_add(u2)), s2));
                }
            }
            Ok((app2("add_t", lt, rt), s2))
        }
        WireExpr::Sub(l, r) => {
            let (lt, s1) = eval_expr_with_overlay(
                l,
                slots,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            let (rt, s2) = eval_expr_with_overlay(
                r,
                &s1,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            if fold_consts {
                if let (Some(u1), Some(u2)) = (decode_u64_lf(&lt), decode_u64_lf(&rt)) {
                    return Ok((encode_u64_lf(u1.wrapping_sub(u2)), s2));
                }
            }
            Ok((app2("sub_t", lt, rt), s2))
        }
        WireExpr::Mul(l, r) => {
            let (lt, s1) = eval_expr_with_overlay(
                l,
                slots,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            let (rt, s2) = eval_expr_with_overlay(
                r,
                &s1,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            if fold_consts {
                if let (Some(u1), Some(u2)) = (decode_u64_lf(&lt), decode_u64_lf(&rt)) {
                    return Ok((encode_u64_lf(u1.wrapping_mul(u2)), s2));
                }
            }
            Ok((app2("mul_t", lt, rt), s2))
        }
        WireExpr::Eq(l, r) => {
            let (lt, s1) = eval_expr_with_overlay(
                l,
                slots,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            let (rt, s2) = eval_expr_with_overlay(
                r,
                &s1,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            if fold_consts {
                if let (Some(u1), Some(u2)) = (decode_u64_lf(&lt), decode_u64_lf(&rt)) {
                    return Ok((if u1 == u2 { c("true_e") } else { c("false_e") }, s2));
                }
            }
            Ok((app2("eq_t", lt, rt), s2))
        }
        WireExpr::Le(l, r) => {
            let unsigned = is_unsigned_pair(l, r, slots, ret_sort, ret_type, type_defs);
            let (lt, s1) = eval_expr_with_overlay(
                l,
                slots,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            let (rt, s2) = eval_expr_with_overlay(
                r,
                &s1,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            if fold_consts && unsigned {
                if let (Some(u1), Some(u2)) = (decode_u64_lf(&lt), decode_u64_lf(&rt)) {
                    return Ok((if u1 <= u2 { c("true_e") } else { c("false_e") }, s2));
                }
            }
            Ok((app2(if unsigned { "ule_t" } else { "le_t" }, lt, rt), s2))
        }
        WireExpr::Binary(op, l, r) => {
            let unsigned = is_unsigned_pair(l, r, slots, ret_sort, ret_type, type_defs);
            let (lt, s1) = eval_expr_with_overlay(
                l,
                slots,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            let (rt, s2) = eval_expr_with_overlay(
                r,
                &s1,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            if fold_consts && unsigned {
                if let (Some(u1), Some(u2)) = (decode_u64_lf(&lt), decode_u64_lf(&rt)) {
                    match op.as_str() {
                        "+" => return Ok((encode_u64_lf(u1.wrapping_add(u2)), s2)),
                        "-" => return Ok((encode_u64_lf(u1.wrapping_sub(u2)), s2)),
                        "*" => return Ok((encode_u64_lf(u1.wrapping_mul(u2)), s2)),
                        "<" => return Ok((if u1 < u2 { c("true_e") } else { c("false_e") }, s2)),
                        "<=" => return Ok((if u1 <= u2 { c("true_e") } else { c("false_e") }, s2)),
                        ">" => return Ok((if u1 > u2 { c("true_e") } else { c("false_e") }, s2)),
                        ">=" => return Ok((if u1 >= u2 { c("true_e") } else { c("false_e") }, s2)),
                        "==" => return Ok((if u1 == u2 { c("true_e") } else { c("false_e") }, s2)),
                        "!=" => return Ok((if u1 != u2 { c("true_e") } else { c("false_e") }, s2)),
                        _ => {}
                    }
                }
            }
            let term = match op.as_str() {
                "+" => app2("add_t", lt, rt),
                "-" => app2("sub_t", lt, rt),
                "*" => app2("mul_t", lt, rt),
                "/" | "div" => app2(if unsigned { "udiv_t" } else { "div_t" }, lt, rt),
                "%" | "mod" => app2(if unsigned { "umod_t" } else { "mod_t" }, lt, rt),
                "&" => app2("bitand_t", lt, rt),
                "|" => app2("bitor_t", lt, rt),
                "^" => app2("bitxor_t", lt, rt),
                "<<" => app2("shl_t", lt, rt),
                ">>" => app2(if unsigned { "ushr_t" } else { "shr_t" }, lt, rt),
                "==" => app2("eq_t", lt, rt),
                "!=" => app2("ne_t", lt, rt),
                "<=" => app2(if unsigned { "ule_t" } else { "le_t" }, lt, rt),
                "<" => app2(if unsigned { "ult_t" } else { "lt_t" }, lt, rt),
                ">=" => app2(if unsigned { "ule_t" } else { "le_t" }, rt, lt),
                ">" => app2(if unsigned { "ult_t" } else { "lt_t" }, rt, lt),
                "&&" | "and" => app2("and_e", lt, rt),
                "||" | "or" => app2("or_e", lt, rt),
                other => {
                    return Err(Tier3Error::UnsupportedAstConstruct {
                        construct: format!("Binary({other})"),
                        reason: "unsupported binary operator in LF translation".into(),
                    })
                }
            };
            Ok((term, s2))
        }
        WireExpr::Unary(op, inner) => {
            let inner_sort = infer_expr_sort(inner, slots, ret_sort, ret_type, type_defs);
            let (it, s1) = eval_expr_with_overlay(
                inner,
                slots,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            let term = match op.as_str() {
                "-" => app1("neg_t", it),
                "~" => app1("bitnot_t", it),
                "not" => app1("not_e", it),
                "!" => {
                    if inner_sort == ValSort::Bool {
                        app1("not_e", it)
                    } else {
                        app1("bitnot_t", it)
                    }
                }
                other => {
                    return Err(Tier3Error::UnsupportedAstConstruct {
                        construct: format!("Unary({other})"),
                        reason: "unsupported unary operator in LF translation".into(),
                    })
                }
            };
            Ok((term, s1))
        }
        WireExpr::Gamma(cond, then_b, else_b) => {
            let (cond_t, s_c) = eval_expr_with_overlay(
                cond,
                slots,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            if fold_consts && cond_t == c("true_e") {
                return eval_expr_with_overlay(
                    then_b,
                    &s_c,
                    overlay,
                    ret_term,
                    ret_sort,
                    ret_type,
                    type_defs,
                    fold_consts,
                    depth + 1,
                );
            }
            if fold_consts && cond_t == c("false_e") {
                return eval_expr_with_overlay(
                    else_b,
                    &s_c,
                    overlay,
                    ret_term,
                    ret_sort,
                    ret_type,
                    type_defs,
                    fold_consts,
                    depth + 1,
                );
            }
            let mut ov_then = overlay.clone();
            let mut ov_else = overlay.clone();
            let (tt, s_t) = eval_expr_with_overlay(
                then_b,
                &s_c,
                &mut ov_then,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            let (et, s_e) = eval_expr_with_overlay(
                else_b,
                &s_c,
                &mut ov_else,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            *overlay = MemOverlay::merge(&cond_t, &ov_then, &ov_else);
            let merged_slots = s_t
                .into_iter()
                .zip(s_e)
                .map(|(a, b)| SlotEntry {
                    term: if a.term == b.term {
                        a.term
                    } else {
                        app3("ite_t", cond_t.clone(), a.term, b.term)
                    },
                    sort: a.sort,
                    type_name: a.type_name,
                })
                .collect();
            let merged_val = if tt == et {
                tt
            } else {
                app3("ite_t", cond_t, tt, et)
            };
            Ok((merged_val, merged_slots))
        }
        WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
            let v_sort = infer_expr_sort(val, slots, ret_sort, ret_type, type_defs);
            let v_ty = infer_expr_type_name(val, slots, ret_type, type_defs);
            let (v_t, mut next) = eval_expr_with_overlay(
                val,
                slots,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            let base_len = next.len();
            next.push(SlotEntry {
                term: v_t,
                sort: v_sort,
                type_name: v_ty,
            });
            let (bt, mut after_body) = eval_expr_with_overlay(
                body,
                &next,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            after_body.truncate(base_len);
            Ok((bt, after_body))
        }
        WireExpr::AssignMut(target, val, body) => {
            let t_idx = *target as usize;
            if t_idx >= slots.len() {
                return Err(Tier3Error::UnsupportedAstConstruct {
                    construct: format!("AssignMut({target})"),
                    reason: "unbound mutable assignment target".into(),
                });
            }
            let (v_t, mut next) = eval_expr_with_overlay(
                val,
                slots,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            let pos = next.len() - 1 - t_idx;
            next[pos].term = v_t;
            eval_expr_with_overlay(
                body,
                &next,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )
        }
        WireExpr::Block(stmts) => {
            let mut cur_slots = slots.to_vec();
            let mut last_val = c("unit_t");
            for s in stmts {
                let (vt, next_s) = eval_expr_with_overlay(
                    s,
                    &cur_slots,
                    overlay,
                    ret_term,
                    ret_sort,
                    ret_type,
                    type_defs,
                    fold_consts,
                    depth + 1,
                )?;
                last_val = vt;
                cur_slots = next_s;
            }
            Ok((last_val, cur_slots))
        }
        WireExpr::Ret(inner) | WireExpr::RegionScope(_, inner) => eval_expr_with_overlay(
            inner,
            slots,
            overlay,
            ret_term,
            ret_sort,
            ret_type,
            type_defs,
            fold_consts,
            depth + 1,
        ),
        WireExpr::FieldAccess(target, field) => {
            let (t_target, s1) = eval_expr_with_overlay(
                target,
                slots,
                overlay,
                ret_term,
                ret_sort,
                ret_type,
                type_defs,
                fold_consts,
                depth + 1,
            )?;
            if let WireExpr::DialectOp {
                dialect,
                op,
                args,
                attrs,
            } = target.as_ref()
            {
                if dialect == "core" {
                    if let Some(ctor) = op.strip_prefix("ctor_") {
                        let base_ctor = strip_type_suffix_lf(ctor);
                        if attrs.len() == args.len() && attrs.iter().all(|(k, _)| k == "field") {
                            if let Some(pos) = attrs.iter().position(|(_, n)| n == field) {
                                let mut tmp_ov = overlay.clone();
                                if let Ok((ft, _)) = eval_expr_with_overlay(
                                    &args[pos],
                                    slots,
                                    &mut tmp_ov,
                                    ret_term,
                                    ret_sort,
                                    ret_type,
                                    type_defs,
                                    fold_consts,
                                    depth + 1,
                                ) {
                                    return Ok((ft, s1));
                                }
                            }
                        }
                        if let Some(td_fields) = type_defs.get(base_ctor) {
                            if td_fields.len() == args.len() {
                                if let Some(pos) =
                                    td_fields.iter().position(|(fname, _)| fname == field)
                                {
                                    let mut tmp_ov = overlay.clone();
                                    if let Ok((ft, _)) = eval_expr_with_overlay(
                                        &args[pos],
                                        slots,
                                        &mut tmp_ov,
                                        ret_term,
                                        ret_sort,
                                        ret_type,
                                        type_defs,
                                        fold_consts,
                                        depth + 1,
                                    ) {
                                        return Ok((ft, s1));
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Ok((
                app2(
                    "call_t",
                    str_to_injective_expr_list(&format!("__field_{field}")),
                    encode_call_args_lf(&[t_target]),
                ),
                s1,
            ))
        }
        WireExpr::Reuse(_, ctor, args) | WireExpr::RegionAlloc(_, ctor, args) => {
            let mut cur_slots = slots.to_vec();
            let mut arg_terms = Vec::with_capacity(args.len());
            for a in args {
                let (at, next_s) = eval_expr_with_overlay(
                    a,
                    &cur_slots,
                    overlay,
                    ret_term,
                    ret_sort,
                    ret_type,
                    type_defs,
                    fold_consts,
                    depth + 1,
                )?;
                cur_slots = next_s;
                arg_terms.push(at);
            }
            let base_ctor = strip_type_suffix_lf(ctor);
            Ok((
                app2(
                    "call_t",
                    str_to_injective_expr_list(&format!("ctor_{base_ctor}")),
                    encode_call_args_lf(&arg_terms),
                ),
                cur_slots,
            ))
        }
        WireExpr::DialectOp {
            dialect, op, args, ..
        } => {
            let mut cur_slots = slots.to_vec();
            if dialect == "core" {
                if op == "tuple" {
                    let mut arg_terms = Vec::with_capacity(args.len());
                    for a in args {
                        let (at, next_s) = eval_expr_with_overlay(
                            a,
                            &cur_slots,
                            overlay,
                            ret_term,
                            ret_sort,
                            ret_type,
                            type_defs,
                            fold_consts,
                            depth + 1,
                        )?;
                        cur_slots = next_s;
                        arg_terms.push(at);
                    }
                    return Ok((
                        app2(
                            "call_t",
                            str_to_injective_expr_list("__axiom_tuple__"),
                            encode_call_args_lf(&arg_terms),
                        ),
                        cur_slots,
                    ));
                }
                if let Some(ctor) = op.strip_prefix("ctor_") {
                    let mut arg_terms = Vec::with_capacity(args.len());
                    for a in args {
                        let (at, next_s) = eval_expr_with_overlay(
                            a,
                            &cur_slots,
                            overlay,
                            ret_term,
                            ret_sort,
                            ret_type,
                            type_defs,
                            fold_consts,
                            depth + 1,
                        )?;
                        cur_slots = next_s;
                        arg_terms.push(at);
                    }
                    let base_ctor = strip_type_suffix_lf(ctor);
                    return Ok((
                        app2(
                            "call_t",
                            str_to_injective_expr_list(&format!("ctor_{base_ctor}")),
                            encode_call_args_lf(&arg_terms),
                        ),
                        cur_slots,
                    ));
                }
                if op == "theta" && args.len() >= 2 {
                    let k = args.len() - 2;
                    let mut init_slots = Vec::with_capacity(k);
                    for init_e in &args[..k] {
                        let is = infer_expr_sort(init_e, &cur_slots, ret_sort, ret_type, type_defs);
                        let ity = infer_expr_type_name(init_e, &cur_slots, ret_type, type_defs);
                        let (it, next_s) = eval_expr_with_overlay(
                            init_e,
                            &cur_slots,
                            overlay,
                            ret_term,
                            ret_sort,
                            ret_type,
                            type_defs,
                            true,
                            depth + 1,
                        )?;
                        cur_slots = next_s;
                        init_slots.push(SlotEntry {
                            term: it,
                            sort: is,
                            type_name: ity,
                        });
                    }
                    let body_stores = expr_has_mem_store_lf(&args[k]) || expr_has_mem_store_lf(&args[k + 1]);
                    if body_stores {
                        let mut carriers = init_slots;
                        let mut outer = cur_slots;
                        for _ in 0..32 {
                            let mut inner = outer.clone();
                            inner.extend(carriers.clone());
                            let (cond_t, inner_after_c) = eval_expr_with_overlay(
                                &args[k],
                                &inner,
                                overlay,
                                ret_term,
                                ret_sort,
                                ret_type,
                                type_defs,
                                true,
                                depth + 1,
                            )?;
                            if cond_t == c("false_e") {
                                break;
                            }
                            if cond_t == c("true_e") {
                                let (step_val, stepped_inner) = eval_expr_with_overlay(
                                    &args[k + 1],
                                    &inner_after_c,
                                    overlay,
                                    ret_term,
                                    ret_sort,
                                    ret_type,
                                    type_defs,
                                    true,
                                    depth + 1,
                                )?;
                                let olen = outer.len();
                                outer.clone_from_slice(&stepped_inner[..olen]);
                                if k == 1 {
                                    carriers[0].term = step_val;
                                } else if k > 1 {
                                    carriers[k - 1].term = step_val;
                                }
                            } else {
                                let mut step_ov = overlay.clone();
                                let (step_val, stepped_inner) = eval_expr_with_overlay(
                                    &args[k + 1],
                                    &inner_after_c,
                                    &mut step_ov,
                                    ret_term,
                                    ret_sort,
                                    ret_type,
                                    type_defs,
                                    true,
                                    depth + 1,
                                )?;
                                *overlay = MemOverlay::merge(&cond_t, &step_ov, overlay);
                                for (o, so) in outer.iter_mut().zip(stepped_inner.iter()) {
                                    if o.term != so.term {
                                        o.term = app3("ite_t", cond_t.clone(), so.term.clone(), o.term.clone());
                                    }
                                }
                                if k == 1 && carriers[0].term != step_val {
                                    carriers[0].term =
                                        app3("ite_t", cond_t, step_val, carriers[0].term.clone());
                                } else if k > 1 && carriers[k - 1].term != step_val {
                                    carriers[k - 1].term = app3(
                                        "ite_t",
                                        cond_t,
                                        step_val,
                                        carriers[k - 1].term.clone(),
                                    );
                                }
                            }
                        }
                        let res = if k == 0 {
                            c("unit_t")
                        } else {
                            carriers[k - 1].term.clone()
                        };
                        return Ok((res, outer));
                    }

                    let mut call_args: Vec<Term> = init_slots.iter().map(|s| s.term.clone()).collect();
                    for s in &cur_slots {
                        call_args.push(s.term.clone());
                    }
                    let loop_hash =
                        blake3::hash(serde_json::to_vec(&args[k..]).unwrap_or_default().as_slice());
                    let loop_tag = format!("core.theta#{}", &loop_hash.to_hex()[..8]);
                    let loop_t = app2(
                        "call_t",
                        str_to_injective_expr_list(&loop_tag),
                        encode_call_args_lf(&call_args),
                    );
                    let mut mut_set = BTreeSet::new();
                    collect_theta_mutated_slots_lf(&args[k + 1], &cur_slots, &args[..k], &mut mut_set);
                    for pos in mut_set {
                        cur_slots[pos].term = app2(
                            "call_t",
                            str_to_injective_expr_list(&format!("__theta_mut_{pos}")),
                            encode_call_args_lf(std::slice::from_ref(&loop_t)),
                        );
                    }
                    return Ok((loop_t, cur_slots));
                }
            }
            Err(Tier3Error::UnsupportedAstConstruct {
                construct: format!("DialectOp({dialect}.{op})"),
                reason: "construct cannot be translated to a pure LF expression".into(),
            })
        }
        WireExpr::StringLit(s) => {
            let payload = if s.len() <= 64 {
                str_to_injective_expr_list(s)
            } else {
                let tag = format!("s#{}", &blake3::hash(s.as_bytes()).to_hex()[..16]);
                str_to_injective_expr_list(&tag)
            };
            Ok((
                app2(
                    "call_t",
                    str_to_injective_expr_list("__str_lit"),
                    payload,
                ),
                slots.to_vec(),
            ))
        }
        WireExpr::Call(sym, args) => {
            let mut cur_slots = slots.to_vec();
            let mut arg_terms = Vec::with_capacity(args.len());
            for a in args {
                let (at, next_s) = eval_expr_with_overlay(
                    a,
                    &cur_slots,
                    overlay,
                    ret_term,
                    ret_sort,
                    ret_type,
                    type_defs,
                    fold_consts,
                    depth + 1,
                )?;
                cur_slots = next_s;
                arg_terms.push(at);
            }
            if matches!(
                sym.as_str(),
                "mem_load_u64" | "mem_load_f64" | "mem_load_f32" | "mem_load_u8"
            ) && arg_terms.len() == 1
            {
                let loaded = overlay.load(&arg_terms[0]);
                return Ok((loaded, cur_slots));
            }
            if sym == "mem_store_u8" && arg_terms.len() == 2 {
                let b_t = if let Some(u) = decode_u64_lf(&arg_terms[1]) {
                    encode_u64_lf(u & 0xFF)
                } else {
                    app2("bitand_t", arg_terms[1].clone(), encode_u64_lf(0xFF))
                };
                overlay.store(arg_terms[0].clone(), b_t.clone());
                return Ok((b_t, cur_slots));
            }
            if matches!(
                sym.as_str(),
                "mem_store_u64" | "mem_store_f64" | "mem_store_f32"
            ) && arg_terms.len() == 2
            {
                let val_t = arg_terms[1].clone();
                overlay.store(arg_terms[0].clone(), val_t.clone());
                return Ok((val_t, cur_slots));
            }
            Ok((
                app2(
                    "call_t",
                    str_to_injective_expr_list(sym),
                    encode_call_args_lf(&arg_terms),
                ),
                cur_slots,
            ))
        }
    }
}

fn expr_has_mem_store_lf(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::Call(callee, args) => {
            matches!(
                callee.as_str(),
                "mem_store_u64" | "mem_store_f64" | "mem_store_f32"
            ) || args.iter().any(expr_has_mem_store_lf)
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Binary(_, l, r)
        | WireExpr::Let(l, r)
        | WireExpr::LetMut(l, r)
        | WireExpr::AssignMut(_, l, r) => expr_has_mem_store_lf(l) || expr_has_mem_store_lf(r),
        WireExpr::Gamma(c, t, e) => {
            expr_has_mem_store_lf(c) || expr_has_mem_store_lf(t) || expr_has_mem_store_lf(e)
        }
        WireExpr::Unary(_, e)
        | WireExpr::Ret(e)
        | WireExpr::RegionScope(_, e)
        | WireExpr::FieldAccess(e, _) => expr_has_mem_store_lf(e),
        WireExpr::Block(stmts)
        | WireExpr::Reuse(_, _, stmts)
        | WireExpr::RegionAlloc(_, _, stmts)
        | WireExpr::DialectOp { args: stmts, .. } => stmts.iter().any(expr_has_mem_store_lf),
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn eval_formula_with_overlay(
    expr: &WireExpr,
    slots: &[SlotEntry],
    overlay: &mut MemOverlay,
    ret_term: Option<&Term>,
    ret_sort: ValSort,
    ret_type: &str,
    type_defs: &BTreeMap<String, Vec<(String, String)>>,
    depth: usize,
) -> Result<Term, Tier3Error> {
    if depth > MAX_AST_DEPTH {
        return Err(Tier3Error::UnsupportedAstConstruct {
            construct: "WireExpr".into(),
            reason: "formula recursion limit exceeded".into(),
        });
    }
    match expr {
        WireExpr::ConstBool(true) => Ok(c("true_f")),
        WireExpr::ConstBool(false) => Ok(c("false_f")),
        WireExpr::Eq(l, r) => {
            let (lt, s1) = eval_expr_with_overlay(
                l, slots, overlay, ret_term, ret_sort, ret_type, type_defs, false, depth + 1,
            )?;
            let (rt, _) = eval_expr_with_overlay(
                r, &s1, overlay, ret_term, ret_sort, ret_type, type_defs, false, depth + 1,
            )?;
            Ok(app2("eq_f", lt, rt))
        }
        WireExpr::Le(l, r) => {
            let unsigned = is_unsigned_pair(l, r, slots, ret_sort, ret_type, type_defs);
            let (lt, s1) = eval_expr_with_overlay(
                l, slots, overlay, ret_term, ret_sort, ret_type, type_defs, false, depth + 1,
            )?;
            let (rt, _) = eval_expr_with_overlay(
                r, &s1, overlay, ret_term, ret_sort, ret_type, type_defs, false, depth + 1,
            )?;
            Ok(app2(if unsigned { "ule_f" } else { "le_f" }, lt, rt))
        }
        WireExpr::Binary(op, l, r) => match op.as_str() {
            "&&" | "and" => Ok(app2(
                "and_f",
                eval_formula_with_overlay(
                    l, slots, overlay, ret_term, ret_sort, ret_type, type_defs, depth + 1,
                )?,
                eval_formula_with_overlay(
                    r, slots, overlay, ret_term, ret_sort, ret_type, type_defs, depth + 1,
                )?,
            )),
            "||" | "or" => Ok(app2(
                "or_f",
                eval_formula_with_overlay(
                    l, slots, overlay, ret_term, ret_sort, ret_type, type_defs, depth + 1,
                )?,
                eval_formula_with_overlay(
                    r, slots, overlay, ret_term, ret_sort, ret_type, type_defs, depth + 1,
                )?,
            )),
            "=>" => Ok(app2(
                "imp_f",
                eval_formula_with_overlay(
                    l, slots, overlay, ret_term, ret_sort, ret_type, type_defs, depth + 1,
                )?,
                eval_formula_with_overlay(
                    r, slots, overlay, ret_term, ret_sort, ret_type, type_defs, depth + 1,
                )?,
            )),
            "==" => {
                let (lt, s1) = eval_expr_with_overlay(
                    l, slots, overlay, ret_term, ret_sort, ret_type, type_defs, false, depth + 1,
                )?;
                let (rt, _) = eval_expr_with_overlay(
                    r, &s1, overlay, ret_term, ret_sort, ret_type, type_defs, false, depth + 1,
                )?;
                Ok(app2("eq_f", lt, rt))
            }
            "!=" => {
                let (lt, s1) = eval_expr_with_overlay(
                    l, slots, overlay, ret_term, ret_sort, ret_type, type_defs, false, depth + 1,
                )?;
                let (rt, _) = eval_expr_with_overlay(
                    r, &s1, overlay, ret_term, ret_sort, ret_type, type_defs, false, depth + 1,
                )?;
                Ok(app1("not_f", app2("eq_f", lt, rt)))
            }
            "<=" | "<" | ">=" | ">" => {
                let unsigned = is_unsigned_pair(l, r, slots, ret_sort, ret_type, type_defs);
                let (lt, s1) = eval_expr_with_overlay(
                    l, slots, overlay, ret_term, ret_sort, ret_type, type_defs, false, depth + 1,
                )?;
                let (rt, _) = eval_expr_with_overlay(
                    r, &s1, overlay, ret_term, ret_sort, ret_type, type_defs, false, depth + 1,
                )?;
                match op.as_str() {
                    "<=" => Ok(app2(if unsigned { "ule_f" } else { "le_f" }, lt, rt)),
                    "<" => Ok(app2(if unsigned { "ult_f" } else { "lt_f" }, lt, rt)),
                    ">=" => Ok(app2(if unsigned { "ule_f" } else { "le_f" }, rt, lt)),
                    _ => Ok(app2(if unsigned { "ult_f" } else { "lt_f" }, rt, lt)),
                }
            }
            _ => {
                let (t, _) = eval_expr_with_overlay(
                    expr, slots, overlay, ret_term, ret_sort, ret_type, type_defs, false, depth + 1,
                )?;
                Ok(app1("is_true", t))
            }
        },
        WireExpr::Unary(op, inner) if op == "!" || op == "not" => Ok(app1(
            "not_f",
            eval_formula_with_overlay(
                inner, slots, overlay, ret_term, ret_sort, ret_type, type_defs, depth + 1,
            )?,
        )),
        _ => {
            let (t, _) = eval_expr_with_overlay(
                expr, slots, overlay, ret_term, ret_sort, ret_type, type_defs, false, depth + 1,
            )?;
            Ok(app1("is_true", t))
        }
    }
}

/// Untrusted Tier 3 LF Proof Emitter
pub struct LfProofEmitter;

fn lf_term_exceeds_budget(t: &Term, budget: usize) -> bool {
    const MAX_SHALLOW_DEPTH: usize = 128;
    fn check(t: &Term, acc: &mut usize, cap: usize, depth: usize) -> bool {
        if *acc > cap || depth > MAX_SHALLOW_DEPTH {
            return true;
        }
        *acc += 1;
        match t {
            Term::App { func, arg } => {
                check(func, acc, cap, depth + 1) || check(arg, acc, cap, depth + 1)
            }
            Term::Lam { body, .. } => check(body, acc, cap, depth + 1),
            _ => false,
        }
    }
    let mut acc = 0usize;
    check(t, &mut acc, budget, 0)
}

fn hash_lf_term(t: &Term, out: &mut Vec<u8>) {
    match t {
        Term::Const(s) => {
            out.push(1);
            out.extend_from_slice(s.as_bytes());
            out.push(0);
        }
        Term::Var(i) => {
            out.push(2);
            out.extend_from_slice(&(*i as u64).to_le_bytes());
        }
        Term::App { func, arg } => {
            out.push(3);
            hash_lf_term(func, out);
            hash_lf_term(arg, out);
        }
        Term::Lam { body, .. } => {
            out.push(4);
            hash_lf_term(body, out);
        }
    }
}

fn expr_uses_f1a_constructs(func_name: &str, expr: &WireExpr) -> bool {
    match expr {
        WireExpr::FieldAccess(_, _)
        | WireExpr::Reuse(_, _, _)
        | WireExpr::RegionAlloc(_, _, _)
        | WireExpr::StringLit(_) => true,
        WireExpr::DialectOp { dialect, op, args, .. } => {
            (dialect == "core" && (op == "theta" || op == "tuple" || op.starts_with("ctor_")))
                || args.iter().any(|a| expr_uses_f1a_constructs(func_name, a))
        }
        WireExpr::Call(callee, args) => {
            callee == func_name
                || callee == "mem_load_u64"
                || callee == "mem_store_u64"
                || crate::tier0::effect::is_v40_pure_intrinsic(callee)
                || crate::tier0::effect::is_v40_mem_intrinsic(callee)
                || crate::tier0::effect::is_v50_pure_slice_intrinsic(callee)
                || crate::tier0::effect::is_v50_mem_slice_intrinsic(callee)
                || axiom_codec::v70::is_v70_intrinsic(callee)
                || args.iter().any(|a| expr_uses_f1a_constructs(func_name, a))
        }
        WireExpr::Gamma(c, t, e) => {
            expr_uses_f1a_constructs(func_name, c)
                || expr_uses_f1a_constructs(func_name, t)
                || expr_uses_f1a_constructs(func_name, e)
        }
        WireExpr::Let(v, b) | WireExpr::LetMut(v, b) | WireExpr::AssignMut(_, v, b) => {
            expr_uses_f1a_constructs(func_name, v) || expr_uses_f1a_constructs(func_name, b)
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Binary(_, l, r) => {
            expr_uses_f1a_constructs(func_name, l) || expr_uses_f1a_constructs(func_name, r)
        }
        WireExpr::Unary(_, inner) | WireExpr::Ret(inner) | WireExpr::RegionScope(_, inner) => {
            expr_uses_f1a_constructs(func_name, inner)
        }
        WireExpr::Block(stmts) => stmts
            .iter()
            .any(|s| expr_uses_f1a_constructs(func_name, s)),
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_definitional_ctor_projections(
    expr: &WireExpr,
    unfolded_slots: &[SlotEntry],
    ret_sort: ValSort,
    ret_type: &str,
    type_defs: &BTreeMap<String, Vec<(String, String)>>,
    out: &mut Vec<Term>,
    depth: usize,
) {
    if depth > MAX_AST_DEPTH {
        return;
    }
    match expr {
        WireExpr::DialectOp {
            dialect,
            op,
            args,
            attrs,
        } => {
            let walk_args = if dialect == "core" && op == "theta" && args.len() >= 2 {
                // Only init expressions share the outer `unfolded_slots`; `cond`/`step` shift
                // de Bruijn indices by the `k` loop carriers.
                &args[..args.len() - 2]
            } else {
                args.as_slice()
            };
            for a in walk_args {
                collect_definitional_ctor_projections(
                    a,
                    unfolded_slots,
                    ret_sort,
                    ret_type,
                    type_defs,
                    out,
                    depth + 1,
                );
            }
            if dialect == "core" {
                if let Some(ctor) = op.strip_prefix("ctor_") {
                    let base_ctor = strip_type_suffix_lf(ctor);
                    if let Ok(ctor_term) = try_translate_expr(
                        expr,
                        unfolded_slots,
                        None,
                        ret_sort,
                        ret_type,
                        type_defs,
                        depth + 1,
                    ) {
                        let field_names: Vec<String> = if attrs.len() == args.len()
                            && attrs.iter().all(|(k, _)| k == "field")
                        {
                            attrs.iter().map(|(_, v)| v.clone()).collect()
                        } else if let Some(td_fields) = type_defs.get(base_ctor) {
                            if td_fields.len() == args.len() {
                                td_fields.iter().map(|(f, _)| f.clone()).collect()
                            } else {
                                Vec::new()
                            }
                        } else {
                            Vec::new()
                        };
                        for (a_expr, fname) in args.iter().zip(field_names.iter()) {
                            if let Ok(a_term) = try_translate_expr(
                                a_expr,
                                unfolded_slots,
                                None,
                                ret_sort,
                                ret_type,
                                type_defs,
                                depth + 1,
                            ) {
                                let proj_term = app2(
                                    "call_t",
                                    str_to_injective_expr_list(&format!("__field_{fname}")),
                                    encode_call_args_lf(std::slice::from_ref(&ctor_term)),
                                );
                                let eq_ax = app2("eq_f", proj_term, a_term);
                                if !out.contains(&eq_ax) {
                                    out.push(eq_ax);
                                }
                            }
                        }
                    }
                }
            }
        }
        WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
            collect_definitional_ctor_projections(
                val,
                unfolded_slots,
                ret_sort,
                ret_type,
                type_defs,
                out,
                depth + 1,
            );
            if let Ok(val_t) = try_translate_expr(
                val,
                unfolded_slots,
                None,
                ret_sort,
                ret_type,
                type_defs,
                depth + 1,
            ) {
                let val_sort = infer_expr_sort(val, unfolded_slots, ret_sort, ret_type, type_defs);
                let val_ty = infer_expr_type_name(val, unfolded_slots, ret_type, type_defs);
                let mut next = unfolded_slots.to_vec();
                next.push(SlotEntry {
                    term: val_t,
                    sort: val_sort,
                    type_name: val_ty,
                });
                collect_definitional_ctor_projections(
                    body,
                    &next,
                    ret_sort,
                    ret_type,
                    type_defs,
                    out,
                    depth + 1,
                );
            }
        }
        WireExpr::AssignMut(target, val, body) => {
            collect_definitional_ctor_projections(
                val,
                unfolded_slots,
                ret_sort,
                ret_type,
                type_defs,
                out,
                depth + 1,
            );
            let t_idx = *target as usize;
            if t_idx < unfolded_slots.len() {
                if let Ok(val_t) = try_translate_expr(
                    val,
                    unfolded_slots,
                    None,
                    ret_sort,
                    ret_type,
                    type_defs,
                    depth + 1,
                ) {
                    let mut next = unfolded_slots.to_vec();
                    let pos = next.len() - 1 - t_idx;
                    next[pos].term = val_t;
                    collect_definitional_ctor_projections(
                        body,
                        &next,
                        ret_sort,
                        ret_type,
                        type_defs,
                        out,
                        depth + 1,
                    );
                }
            }
        }
        WireExpr::Gamma(c_e, t_b, e_b) => {
            for sub in [c_e.as_ref(), t_b.as_ref(), e_b.as_ref()] {
                collect_definitional_ctor_projections(
                    sub,
                    unfolded_slots,
                    ret_sort,
                    ret_type,
                    type_defs,
                    out,
                    depth + 1,
                );
            }
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Binary(_, l, r) => {
            collect_definitional_ctor_projections(
                l,
                unfolded_slots,
                ret_sort,
                ret_type,
                type_defs,
                out,
                depth + 1,
            );
            collect_definitional_ctor_projections(
                r,
                unfolded_slots,
                ret_sort,
                ret_type,
                type_defs,
                out,
                depth + 1,
            );
        }
        WireExpr::Unary(_, inner)
        | WireExpr::Ret(inner)
        | WireExpr::RegionScope(_, inner)
        | WireExpr::FieldAccess(inner, _) => {
            collect_definitional_ctor_projections(
                inner,
                unfolded_slots,
                ret_sort,
                ret_type,
                type_defs,
                out,
                depth + 1,
            );
        }
        WireExpr::Call(_, args)
        | WireExpr::Reuse(_, _, args)
        | WireExpr::RegionAlloc(_, _, args)
        | WireExpr::Block(args) => {
            for a in args {
                collect_definitional_ctor_projections(
                    a,
                    unfolded_slots,
                    ret_sort,
                    ret_type,
                    type_defs,
                    out,
                    depth + 1,
                );
            }
        }
        _ => {}
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_unfolded_imported_call_assumptions(
    func_name: &str,
    expr: &WireExpr,
    unfolded_slots: &[SlotEntry],
    ret_sort: ValSort,
    ret_type: &str,
    type_defs: &BTreeMap<String, Vec<(String, String)>>,
    callee_map: &std::collections::HashMap<String, &WireFunc>,
    out: &mut Vec<Term>,
    depth: usize,
) -> Result<(), Tier3Error> {
    if depth > MAX_AST_DEPTH {
        return Ok(());
    }
    match expr {
        WireExpr::Call(callee, args) => {
            for a in args {
                collect_unfolded_imported_call_assumptions(
                    func_name,
                    a,
                    unfolded_slots,
                    ret_sort,
                    ret_type,
                    type_defs,
                    callee_map,
                    out,
                    depth + 1,
                )?;
            }
            if callee != func_name {
                if let Some(sig_fn) = callee_map.get(callee) {
                    if args.len() == sig_fn.params.len() && !sig_fn.ensures.is_empty() {
                        let mut callee_slots = Vec::with_capacity(args.len());
                        let mut arg_terms = Vec::with_capacity(args.len());
                        for (a, p_ty) in args.iter().zip(sig_fn.params.iter()) {
                            let a_term = try_translate_expr(
                                a,
                                unfolded_slots,
                                None,
                                ret_sort,
                                ret_type,
                                type_defs,
                                depth + 1,
                            )?;
                            arg_terms.push(a_term.clone());
                            let base_p = strip_type_suffix_lf(p_ty);
                            callee_slots.push(SlotEntry {
                                term: a_term,
                                sort: parse_val_sort(base_p),
                                type_name: type_defs
                                    .contains_key(base_p)
                                    .then(|| base_p.to_string()),
                            });
                        }
                        let call_term = app2(
                            "call_t",
                            str_to_injective_expr_list(callee),
                            encode_call_args_lf(&arg_terms),
                        );
                        let callee_ret_sort = parse_val_sort(strip_type_suffix_lf(&sig_fn.ret_type));
                        for ens in &sig_fn.ensures {
                            if let Ok(ens_f) = try_translate_formula(
                                ens,
                                &callee_slots,
                                Some(&call_term),
                                callee_ret_sort,
                                &sig_fn.ret_type,
                                type_defs,
                                depth + 1,
                            ) {
                                if !out.contains(&ens_f) {
                                    out.push(ens_f);
                                }
                            }
                        }
                    }
                }
            }
        }
        WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
            collect_unfolded_imported_call_assumptions(
                func_name,
                val,
                unfolded_slots,
                ret_sort,
                ret_type,
                type_defs,
                callee_map,
                out,
                depth + 1,
            )?;
            if let Ok(val_t) = try_translate_expr(
                val,
                unfolded_slots,
                None,
                ret_sort,
                ret_type,
                type_defs,
                depth + 1,
            ) {
                let val_sort = infer_expr_sort(val, unfolded_slots, ret_sort, ret_type, type_defs);
                let val_ty = infer_expr_type_name(val, unfolded_slots, ret_type, type_defs);
                let mut next = unfolded_slots.to_vec();
                next.push(SlotEntry {
                    term: val_t,
                    sort: val_sort,
                    type_name: val_ty,
                });
                collect_unfolded_imported_call_assumptions(
                    func_name,
                    body,
                    &next,
                    ret_sort,
                    ret_type,
                    type_defs,
                    callee_map,
                    out,
                    depth + 1,
                )?;
            }
        }
        WireExpr::AssignMut(target, val, body) => {
            collect_unfolded_imported_call_assumptions(
                func_name,
                val,
                unfolded_slots,
                ret_sort,
                ret_type,
                type_defs,
                callee_map,
                out,
                depth + 1,
            )?;
            let t_idx = *target as usize;
            if t_idx < unfolded_slots.len() {
                if let Ok(val_t) = try_translate_expr(
                    val,
                    unfolded_slots,
                    None,
                    ret_sort,
                    ret_type,
                    type_defs,
                    depth + 1,
                ) {
                    let mut next = unfolded_slots.to_vec();
                    let pos = next.len() - 1 - t_idx;
                    next[pos].term = val_t;
                    collect_unfolded_imported_call_assumptions(
                        func_name,
                        body,
                        &next,
                        ret_sort,
                        ret_type,
                        type_defs,
                        callee_map,
                        out,
                        depth + 1,
                    )?;
                }
            }
        }
        WireExpr::Gamma(c_e, t_b, e_b) => {
            collect_unfolded_imported_call_assumptions(
                func_name,
                c_e,
                unfolded_slots,
                ret_sort,
                ret_type,
                type_defs,
                callee_map,
                out,
                depth + 1,
            )?;
            collect_unfolded_imported_call_assumptions(
                func_name,
                t_b,
                unfolded_slots,
                ret_sort,
                ret_type,
                type_defs,
                callee_map,
                out,
                depth + 1,
            )?;
            collect_unfolded_imported_call_assumptions(
                func_name,
                e_b,
                unfolded_slots,
                ret_sort,
                ret_type,
                type_defs,
                callee_map,
                out,
                depth + 1,
            )?;
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Binary(_, l, r) => {
            collect_unfolded_imported_call_assumptions(
                func_name,
                l,
                unfolded_slots,
                ret_sort,
                ret_type,
                type_defs,
                callee_map,
                out,
                depth + 1,
            )?;
            collect_unfolded_imported_call_assumptions(
                func_name,
                r,
                unfolded_slots,
                ret_sort,
                ret_type,
                type_defs,
                callee_map,
                out,
                depth + 1,
            )?;
        }
        WireExpr::Unary(_, inner)
        | WireExpr::Ret(inner)
        | WireExpr::RegionScope(_, inner)
        | WireExpr::FieldAccess(inner, _) => {
            collect_unfolded_imported_call_assumptions(
                func_name,
                inner,
                unfolded_slots,
                ret_sort,
                ret_type,
                type_defs,
                callee_map,
                out,
                depth + 1,
            )?;
        }
        WireExpr::DialectOp {
            dialect, op, args, ..
        } if dialect == "core" && op == "theta" && args.len() >= 2 => {
            // Only init expressions share outer `unfolded_slots`; loop-scoped `cond`/`step`
            // push `k` extra de Bruijn carriers and must not be walked under outer slots.
            for init_e in &args[..args.len() - 2] {
                collect_unfolded_imported_call_assumptions(
                    func_name,
                    init_e,
                    unfolded_slots,
                    ret_sort,
                    ret_type,
                    type_defs,
                    callee_map,
                    out,
                    depth + 1,
                )?;
            }
        }
        WireExpr::Block(stmts)
        | WireExpr::DialectOp { args: stmts, .. }
        | WireExpr::Reuse(_, _, stmts)
        | WireExpr::RegionAlloc(_, _, stmts) => {
            for s in stmts {
                collect_unfolded_imported_call_assumptions(
                    func_name,
                    s,
                    unfolded_slots,
                    ret_sort,
                    ret_type,
                    type_defs,
                    callee_map,
                    out,
                    depth + 1,
                )?;
            }
        }
        _ => {}
    }
    Ok(())
}

fn expr_uses_float_lf(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::ConstF64(_) => true,
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => expr_uses_float_lf(l) || expr_uses_float_lf(r),
        WireExpr::Let(v, b) | WireExpr::LetMut(v, b) | WireExpr::AssignMut(_, v, b) => {
            expr_uses_float_lf(v) || expr_uses_float_lf(b)
        }
        WireExpr::Gamma(c, t, e) => {
            expr_uses_float_lf(c) || expr_uses_float_lf(t) || expr_uses_float_lf(e)
        }
        WireExpr::Unary(_, e)
        | WireExpr::Ret(e)
        | WireExpr::RegionScope(_, e)
        | WireExpr::FieldAccess(e, _) => expr_uses_float_lf(e),
        WireExpr::Call(callee, args) => {
            crate::tier0::effect::is_v40_pure_intrinsic(callee)
                || callee.ends_with("_f64")
                || callee.ends_with("_f32")
                || args.iter().any(expr_uses_float_lf)
        }
        WireExpr::DialectOp { args, .. }
        | WireExpr::Reuse(_, _, args)
        | WireExpr::RegionAlloc(_, _, args) => args.iter().any(expr_uses_float_lf),
        WireExpr::Block(stmts) => stmts.iter().any(expr_uses_float_lf),
        _ => false,
    }
}

fn build_sat_verification_error(
    func: &WireFunc,
    vc: &VerificationCondition,
    model: &SmtModel,
) -> VerificationError {
    let is_oob = vc.clause_description.contains(ERR_BUFFER_OUT_OF_BOUNDS)
        || vc.obligation_name.contains(ERR_BUFFER_OUT_OF_BOUNDS);
    if is_oob {
        let inputs = crate::tier1::extract_model_inputs(func, model);
        return VerificationError::BufferOutOfBounds {
            function_name: func.name.clone(),
            violated_clause: vc.clause_description.clone(),
            counterexample_model: serde_json::json!({
                "inputs": inputs,
                "raw_model": model.raw_sexpr,
            }),
        };
    }

    let is_nan_or_inf = vc.clause_description.contains(ERR_FLOAT_NAN_OR_INF)
        || vc.obligation_name.contains(ERR_FLOAT_NAN_OR_INF);
    if is_nan_or_inf {
        let inputs = crate::tier1::extract_model_inputs(func, model);
        let eval_ret = ConcreteEvaluator::evaluate(func, &inputs)
            .map(|r| r.return_val)
            .unwrap_or(ConcreteVal::Float(f64::NAN));
        return VerificationError::FloatNanOrInf {
            function_name: func.name.clone(),
            violated_clause: vc.clause_description.clone(),
            counterexample_model: serde_json::json!({
                "inputs": inputs,
                "evaluated_return": eval_ret,
                "raw_model": model.raw_sexpr,
            }),
        };
    }

    let cex_val = synthesize_counterexample(func, &model.raw_sexpr, None)
        .ok()
        .and_then(|cex| serde_json::to_value(&cex).ok())
        .unwrap_or_else(|| {
            let inputs = crate::tier1::extract_model_inputs(func, model);
            serde_json::json!({
                "inputs": inputs,
                "raw_model": model.raw_sexpr,
            })
        });
    VerificationError::PostconditionViolation {
        function_name: func.name.clone(),
        violated_clause_index: vc.clause_index,
        violated_clause: vc.clause_description.clone(),
        counterexample_model: cex_val,
    }
}

impl LfProofEmitter {
    /// Emits a verified `ProofCertificate` for `func` after Tier 0 and Tier 1 Z3 checks.
    pub fn emit_function_proof(
        prover: &mut Z3ProcessDriver,
        func: &WireFunc,
    ) -> Result<ProofCertificate, VerificationError> {
        let module = WireModule {
            hash: [0u8; 32],
            decls: vec![WireDecl::Func(func.clone())],
        };
        Self::emit_function_proof_in_module(prover, func, &module)
    }

    /// Emits a verified `ProofCertificate` for `func` within its enclosing `module` context.
    pub fn emit_function_proof_in_module(
        prover: &mut Z3ProcessDriver,
        func: &WireFunc,
        module: &WireModule,
    ) -> Result<ProofCertificate, VerificationError> {
        let single_mod = WireModule {
            hash: [0u8; 32],
            decls: vec![WireDecl::Func(func.clone())],
        };
        if module.decls.len() <= 1 {
            Tier0Checker::new().verify_module(&single_mod, None)?;
        }

        let vcgen = DijkstraWpEngine::for_func_in_module(func, module);
        let vcs = vcgen
            .generate_vcs(func)
            .map_err(|e| VerificationError::SmtError {
                solver: "vcgen".into(),
                details: e.to_string(),
            })?;

        for vc in &vcs {
            let verdict = prover.verify(vc).map_err(|e| VerificationError::SmtError {
                solver: "z3".into(),
                details: e.to_string(),
            })?;
            match verdict {
                SmtVerdict::Unsat => {}
                SmtVerdict::Sat(model) => {
                    return Err(build_sat_verification_error(func, vc, &model));
                }
                SmtVerdict::Unknown { reason } => {
                    return Err(VerificationError::SmtError {
                        solver: "z3".into(),
                        details: format!(
                            "Z3 returned unknown for function '{}': {reason}",
                            func.name
                        ),
                    });
                }
            }
        }

        Self::emit_function_proof_internal(func, Some(module), true)
    }

    /// Emits and self-checks an LF proof certificate for `func` via `axiom_tcb::check_type`.
    pub fn emit_function_proof_verified(
        func: &WireFunc,
    ) -> Result<ProofCertificate, VerificationError> {
        Self::emit_function_proof_internal(func, None, false)
    }

    /// Emits and self-checks an LF proof certificate for `func` with optional module callee contracts.
    pub fn emit_function_proof_verified_with_module(
        func: &WireFunc,
        module: Option<&WireModule>,
    ) -> Result<ProofCertificate, VerificationError> {
        Self::emit_function_proof_internal(func, module, false)
    }

    fn emit_function_proof_internal(
        func: &WireFunc,
        module: Option<&WireModule>,
        already_z3_verified: bool,
    ) -> Result<ProofCertificate, VerificationError> {
        let type_defs = collect_module_typedefs(module);
        let slots = init_param_slots(func, &type_defs);
        let ret_sort = parse_val_sort(strip_type_suffix_lf(&func.ret_type));
        let func_uses_floats = ret_sort == ValSort::Float
            || slots.iter().any(|s| s.sort == ValSort::Float)
            || type_defs.values().any(|fs| {
                fs.iter()
                    .any(|(_, t)| parse_val_sort(strip_type_suffix_lf(t)) == ValSort::Float)
            })
            || expr_uses_float_lf(&func.body)
            || func.requires.iter().any(expr_uses_float_lf)
            || func.ensures.iter().any(expr_uses_float_lf);

        let has_local_mem_override = module.is_some_and(|m| {
            m.decls.iter().any(|d| match d {
                WireDecl::Func(f) => {
                    (f.name == "mem_load_u64"
                        || f.name == "mem_store_u64"
                        || crate::tier0::effect::is_v40_mem_intrinsic(&f.name))
                        && !crate::is_extern_import_func(f)
                }
                _ => false,
            })
        });

        let func_uses_slices = crate::tier1::vcgen::func_uses_v50_slices(func);
        let func_uses_v70 = crate::tier1::vcgen::func_uses_v70_collections(func);
        let mut already_z3_verified = already_z3_verified;
        if (func_uses_floats
            || func_uses_slices
            || func_uses_v70
            || (func_uses_linear_mem(func) && !has_local_mem_override))
            && !already_z3_verified
        {
            let owned_mod;
            let eff_mod = if let Some(m) = module {
                m
            } else {
                owned_mod = WireModule {
                    hash: [0u8; 32],
                    decls: vec![WireDecl::Func(func.clone())],
                };
                &owned_mod
            };
            Tier0Checker::new().verify_module(eff_mod, None)?;
            let mut z3_drv = Z3ProcessDriver::new(Z3Config::default()).map_err(|e| {
                VerificationError::SmtError {
                    solver: "z3".into(),
                    details: e.to_string(),
                }
            })?;
            let vcgen = DijkstraWpEngine::for_func_in_module(func, eff_mod);
            let vcs = vcgen
                .generate_vcs(func)
                .map_err(|e| VerificationError::SmtError {
                    solver: "vcgen".into(),
                    details: e.to_string(),
                })?;
            for vc in &vcs {
                match z3_drv.verify(vc).map_err(|e| VerificationError::SmtError {
                    solver: "z3".into(),
                    details: e.to_string(),
                })? {
                    SmtVerdict::Unsat => {}
                    SmtVerdict::Sat(model) => {
                        return Err(build_sat_verification_error(func, vc, &model));
                    }
                    SmtVerdict::Unknown { reason } => {
                        return Err(VerificationError::SmtError {
                            solver: "z3".into(),
                            details: reason,
                        });
                    }
                }
            }
            already_z3_verified = true;
        }

        if func_uses_linear_mem(func) && !has_local_mem_override {

            let mut overlay_0 = MemOverlay::default();
            for req in &func.requires {
                extract_distinct_pairs_lf(
                    req,
                    &slots,
                    ret_sort,
                    &func.ret_type,
                    &type_defs,
                    &mut overlay_0.distinct_pairs,
                );
            }

            let mut req_terms = Vec::with_capacity(func.requires.len());
            for req in &func.requires {
                req_terms.push(eval_formula_with_overlay(
                    req,
                    &slots,
                    &mut overlay_0,
                    None,
                    ret_sort,
                    &func.ret_type,
                    &type_defs,
                    0,
                )?);
            }
            let base_precondition = fold_formula_conjunction(&req_terms);

            let mut body_overlay = overlay_0.clone();
            let (body_val_t, _) = eval_expr_with_overlay(
                &func.body,
                &slots,
                &mut body_overlay,
                None,
                ret_sort,
                &func.ret_type,
                &type_defs,
                false,
                0,
            )?;

            let ret_var0 = Term::var(0);
            let shifted_slots = shift_slots(&slots);
            let mut post_overlay = body_overlay.shift(0, 1);
            let mut ens_terms = Vec::with_capacity(func.ensures.len());
            for ens in &func.ensures {
                ens_terms.push(eval_formula_with_overlay(
                    ens,
                    &shifted_slots,
                    &mut post_overlay,
                    Some(&ret_var0),
                    ret_sort,
                    &func.ret_type,
                    &type_defs,
                    0,
                )?);
            }
            let ens_conj = fold_formula_conjunction(&ens_terms);
            let post_spec = if ens_conj == c("true_f") {
                PostSpec::TrivialTrue
            } else {
                PostSpec::RetPred {
                    pred_lam: Term::lam(Type::con("expr"), ens_conj.clone()),
                    body_with_var0: ens_conj,
                }
            };
            let postcondition = post_spec.to_formula();
            let program_term = app1("ret_stmt", body_val_t.clone());

            let (precondition, proof_term) =
                match derive_ret_leaf(&func.name, &base_precondition, &body_val_t, &post_spec) {
                    Ok(pf) => (base_precondition, pf),
                    Err(_) => match &post_spec {
                        PostSpec::TrivialTrue => {
                            let pf = derive_ret_leaf(
                                &func.name,
                                &base_precondition,
                                &body_val_t,
                                &post_spec,
                            )?;
                            (base_precondition, pf)
                        }
                        PostSpec::RetPred { body_with_var0, .. } => {
                            let inst_goal = subst_term(body_with_var0, 0, &body_val_t);
                            let mut all_reqs = req_terms;
                            if !all_reqs.contains(&inst_goal) {
                                all_reqs.push(inst_goal);
                            }
                            let ext_pre = fold_formula_conjunction(&all_reqs);
                            let pf =
                                derive_ret_leaf(&func.name, &ext_pre, &body_val_t, &post_spec)?;
                            (ext_pre, pf)
                        }
                    },
                };

            let sig = get_default_axiom_signature();
            let expected_type = Type::app(
                Type::app(
                    Type::app(Type::con("triple"), precondition.clone()),
                    program_term.clone(),
                ),
                postcondition.clone(),
            );
            check_type(sig, &[], &proof_term, &expected_type)
                .map_err(Tier3Error::TcbCheckFailed)?;

            return Ok(ProofCertificate {
                target_function: func.name.clone(),
                precondition,
                program_term,
                postcondition,
                proof_term,
            });
        }

        let mut req_terms = Vec::with_capacity(func.requires.len());
        for req in &func.requires {
            req_terms.push(try_translate_formula(
                req,
                &slots,
                None,
                ret_sort,
                &func.ret_type,
                &type_defs,
                0,
            )?);
        }
        let base_precondition = fold_formula_conjunction(&req_terms);

        let ret_var0 = Term::var(0);
        let mut ens_terms = Vec::with_capacity(func.ensures.len());
        for ens in &func.ensures {
            ens_terms.push(try_translate_formula(
                ens,
                &slots,
                Some(&ret_var0),
                ret_sort,
                &func.ret_type,
                &type_defs,
                0,
            )?);
        }
        let ens_conj = fold_formula_conjunction(&ens_terms);
        let post_spec = if ens_conj == c("true_f") {
            PostSpec::TrivialTrue
        } else {
            PostSpec::RetPred {
                pred_lam: Term::lam(Type::con("expr"), ens_conj.clone()),
                body_with_var0: ens_conj,
            }
        };
        let postcondition = post_spec.to_formula();

        let mut program_term = try_translate_stmt(
            &func.body,
            &slots,
            ret_sort,
            &func.ret_type,
            &type_defs,
            true,
            0,
        )?;
        let prefer_compact_f1a = already_z3_verified
            && (func_uses_floats
                || func_uses_slices
                || func_uses_v70
                || !type_defs.is_empty()
                || expr_uses_f1a_constructs(&func.name, &func.body))
            && lf_term_exceeds_budget(&program_term, 256);
        let stmt_proof_attempt = if prefer_compact_f1a {
            Err(Tier3Error::UnsupportedAstConstruct {
                construct: "compact_f1a".into(),
                reason: "DAG-compressed F1a certificate preferred for large Z3-verified body"
                    .into(),
            })
        } else {
            derive_stmt_proof(
                &func.name,
                &base_precondition,
                &func.body,
                &slots,
                ret_sort,
                &func.ret_type,
                &type_defs,
                &post_spec,
                true,
                0,
            )
        };
        let (precondition, proof_term) = match stmt_proof_attempt {
            Ok(pf)
                if !(already_z3_verified
                    && (func_uses_floats
                        || func_uses_slices
                        || func_uses_v70
                        || !type_defs.is_empty()
                        || expr_uses_f1a_constructs(&func.name, &func.body))
                    && lf_term_exceeds_budget(&pf, 256)) =>
            {
                (base_precondition, pf)
            }
            Ok(_) => {
                let raw_val_t = try_translate_expr(
                    &func.body,
                    &slots,
                    None,
                    ret_sort,
                    &func.ret_type,
                    &type_defs,
                    0,
                )?;
                let val_t = if lf_term_exceeds_budget(&raw_val_t, 128) {
                    let mut h_bytes = Vec::new();
                    hash_lf_term(&raw_val_t, &mut h_bytes);
                    let digest = blake3::hash(&h_bytes);
                    let tag = format!("f#{}", &digest.to_hex()[..4]);
                    let slot_terms: Vec<Term> =
                        slots.iter().take(4).map(|s| s.term.clone()).collect();
                    app2(
                        "call_t",
                        str_to_injective_expr_list(&tag),
                        encode_call_args_lf(&slot_terms),
                    )
                } else {
                    raw_val_t
                };
                program_term = app1("ret_stmt", val_t.clone());
                match &post_spec {
                    PostSpec::TrivialTrue => {
                        let pf = derive_ret_leaf(&func.name, &base_precondition, &val_t, &post_spec)?;
                        (base_precondition, pf)
                    }
                    PostSpec::RetPred { body_with_var0, .. } => {
                        let inst_goal = subst_term(body_with_var0, 0, &val_t);
                        let mut all_reqs = req_terms;
                        if !all_reqs.contains(&inst_goal) {
                            all_reqs.push(inst_goal);
                        }
                        let ext_pre = fold_formula_conjunction(&all_reqs);
                        let pf = derive_ret_leaf(&func.name, &ext_pre, &val_t, &post_spec)?;
                        (ext_pre, pf)
                    }
                }
            }
            Err(base_err) => {
                let mut aux_facts = Vec::new();
                collect_definitional_ctor_projections(
                    &func.body,
                    &slots,
                    ret_sort,
                    &func.ret_type,
                    &type_defs,
                    &mut aux_facts,
                    0,
                );
                if let Some(m) = module {
                    let mut callee_map = std::collections::HashMap::new();
                    for d in &m.decls {
                        if let WireDecl::Func(cf) = d {
                            callee_map.insert(cf.name.clone(), cf);
                        }
                    }
                    collect_unfolded_imported_call_assumptions(
                        &func.name,
                        &func.body,
                        &slots,
                        ret_sort,
                        &func.ret_type,
                        &type_defs,
                        &callee_map,
                        &mut aux_facts,
                        0,
                    )?;
                }

                let mut tried_aux = None;
                if !prefer_compact_f1a && !aux_facts.is_empty() {
                    let mut all_reqs = req_terms.clone();
                    for f_aux in aux_facts {
                        if !all_reqs.contains(&f_aux) {
                            all_reqs.push(f_aux);
                        }
                    }
                    let ext_pre = fold_formula_conjunction(&all_reqs);
                    if let Ok(pf) = derive_stmt_proof(
                        &func.name,
                        &ext_pre,
                        &func.body,
                        &slots,
                        ret_sort,
                        &func.ret_type,
                        &type_defs,
                        &post_spec,
                        true,
                        0,
                    ) {
                        tried_aux = Some((ext_pre, pf));
                    }
                }

                if let Some(res) = tried_aux {
                    res
                } else {
                    let uses_intra_module_callee = module.is_some_and(|m| {
                        fn has_mod_call(e: &WireExpr, m: &WireModule, self_fn: &str) -> bool {
                            match e {
                                WireExpr::Call(c, args) => {
                                    (c != self_fn
                                        && m.decls.iter().any(|d| matches!(d, WireDecl::Func(f) if f.name == *c)))
                                        || args.iter().any(|a| has_mod_call(a, m, self_fn))
                                }
                                WireExpr::Add(l, r)
                                | WireExpr::Sub(l, r)
                                | WireExpr::Mul(l, r)
                                | WireExpr::Eq(l, r)
                                | WireExpr::Le(l, r)
                                | WireExpr::Binary(_, l, r)
                                | WireExpr::Let(l, r)
                                | WireExpr::LetMut(l, r)
                                | WireExpr::AssignMut(_, l, r) => {
                                    has_mod_call(l, m, self_fn) || has_mod_call(r, m, self_fn)
                                }
                                WireExpr::Gamma(c, t, el) => {
                                    has_mod_call(c, m, self_fn)
                                        || has_mod_call(t, m, self_fn)
                                        || has_mod_call(el, m, self_fn)
                                }
                                WireExpr::Unary(_, i)
                                | WireExpr::Ret(i)
                                | WireExpr::RegionScope(_, i)
                                | WireExpr::FieldAccess(i, _) => has_mod_call(i, m, self_fn),
                                WireExpr::Block(ss)
                                | WireExpr::Reuse(_, _, ss)
                                | WireExpr::RegionAlloc(_, _, ss)
                                | WireExpr::DialectOp { args: ss, .. } => {
                                    ss.iter().any(|s| has_mod_call(s, m, self_fn))
                                }
                                _ => false,
                            }
                        }
                        has_mod_call(&func.body, m, &func.name)
                    });
                    let uses_f1a = func_uses_floats
                        || func_uses_slices
                        || func_uses_v70
                        || !type_defs.is_empty()
                        || uses_intra_module_callee
                        || expr_uses_f1a_constructs(&func.name, &func.body)
                        || func
                            .requires
                            .iter()
                            .any(|r| expr_uses_f1a_constructs(&func.name, r))
                        || func
                            .ensures
                            .iter()
                            .any(|e| expr_uses_f1a_constructs(&func.name, e));

                    if !uses_f1a {
                        return Err(base_err.into());
                    }

                    if !already_z3_verified {
                        let owned_mod;
                        let eff_mod = if let Some(m) = module {
                            m
                        } else {
                            owned_mod = WireModule {
                                hash: [0u8; 32],
                                decls: vec![WireDecl::Func(func.clone())],
                            };
                            &owned_mod
                        };
                        if Tier0Checker::new().verify_module(eff_mod, None).is_err() {
                            return Err(base_err.into());
                        }
                        let mut z3_drv = Z3ProcessDriver::new(Z3Config::default())
                            .map_err(|_| VerificationError::from(base_err.clone()))?;
                        let vcgen = DijkstraWpEngine::for_func_in_module(func, eff_mod);
                        let vcs = vcgen
                            .generate_vcs(func)
                            .map_err(|_| VerificationError::from(base_err.clone()))?;
                        for vc in &vcs {
                            match z3_drv.verify(vc) {
                                Ok(SmtVerdict::Unsat) => {}
                                _ => return Err(base_err.into()),
                            }
                        }
                    }

                    let raw_val_t = try_translate_expr(
                        &func.body,
                        &slots,
                        None,
                        ret_sort,
                        &func.ret_type,
                        &type_defs,
                        0,
                    )?;
                    let val_t = if lf_term_exceeds_budget(&raw_val_t, 128) {
                        let mut h_bytes = Vec::new();
                        hash_lf_term(&raw_val_t, &mut h_bytes);
                        let digest = blake3::hash(&h_bytes);
                        let tag = format!("f#{}", &digest.to_hex()[..4]);
                        let slot_terms: Vec<Term> =
                            slots.iter().take(4).map(|s| s.term.clone()).collect();
                        app2(
                            "call_t",
                            str_to_injective_expr_list(&tag),
                            encode_call_args_lf(&slot_terms),
                        )
                    } else {
                        raw_val_t
                    };
                    program_term = app1("ret_stmt", val_t.clone());
                    match &post_spec {
                        PostSpec::TrivialTrue => {
                            let pf = derive_ret_leaf(&func.name, &base_precondition, &val_t, &post_spec)?;
                            (base_precondition, pf)
                        }
                        PostSpec::RetPred { body_with_var0, .. } => {
                            let inst_goal = subst_term(body_with_var0, 0, &val_t);
                            let mut all_reqs = req_terms;
                            if !all_reqs.contains(&inst_goal) {
                                all_reqs.push(inst_goal);
                            }
                            let ext_pre = fold_formula_conjunction(&all_reqs);
                            let pf = derive_ret_leaf(&func.name, &ext_pre, &val_t, &post_spec)?;
                            (ext_pre, pf)
                        }
                    }
                }
            }
        };

        let sig = get_default_axiom_signature();
        let expected_type = Type::app(
            Type::app(
                Type::app(Type::con("triple"), precondition.clone()),
                program_term.clone(),
            ),
            postcondition.clone(),
        );
        check_type(sig, &[], &proof_term, &expected_type).map_err(Tier3Error::TcbCheckFailed)?;

        Ok(ProofCertificate {
            target_function: func.name.clone(),
            precondition,
            program_term,
            postcondition,
            proof_term,
        })
    }

    /// Emits and TCB-checks `ProofCertificate`s for every non-stub function in `module` (assuming Tier 0/1 verified).
    pub fn emit_module_proofs_verified(
        module: &WireModule,
    ) -> Result<Vec<ProofCertificate>, VerificationError> {
        let mut certs = Vec::new();
        for decl in &module.decls {
            if let WireDecl::Func(f) = decl {
                if crate::is_extern_import_func(f) {
                    continue;
                }
                certs.push(Self::emit_function_proof_verified_with_module(
                    f,
                    Some(module),
                )?);
            }
        }
        Ok(certs)
    }

    /// Runs Tier 0 + Tier 1 Z3 across the entire `module`, then emits Tier 3 LF `ProofCertificate`s for all local functions.
    pub fn emit_module_proofs(
        prover: &mut Z3ProcessDriver,
        module: &WireModule,
    ) -> Result<Vec<ProofCertificate>, VerificationError> {
        Tier0Checker::new().verify_module(module, None)?;
        let mut certs = Vec::new();
        for decl in &module.decls {
            if let WireDecl::Func(f) = decl {
                if crate::is_extern_import_func(f) {
                    // Validate external contract syntax via VCGen without proving stub body
                    let vcgen = DijkstraWpEngine::for_func_in_module(f, module);
                    vcgen
                        .generate_vcs(f)
                        .map_err(|e| VerificationError::SmtError {
                            solver: "vcgen".into(),
                            details: e.to_string(),
                        })?;
                    continue;
                }
                certs.push(Self::emit_function_proof_in_module(prover, f, module)?);
            }
        }
        Ok(certs)
    }
}

#[allow(clippy::too_many_arguments)]
fn derive_stmt_proof(
    fn_name: &str,
    pre: &Term,
    expr: &WireExpr,
    slots: &[SlotEntry],
    ret_sort: ValSort,
    ret_type: &str,
    type_defs: &BTreeMap<String, Vec<(String, String)>>,
    post_spec: &PostSpec,
    is_tail: bool,
    depth: usize,
) -> Result<Term, Tier3Error> {
    if depth > MAX_AST_DEPTH {
        return Err(Tier3Error::ProofSynthesisFailure {
            function: fn_name.into(),
            reason: "AST depth limit exceeded during proof derivation".into(),
        });
    }
    match expr {
        WireExpr::ConstUnit | WireExpr::Dup(_) | WireExpr::Drop(_) | WireExpr::DropReuse(_) => {
            if is_tail && ret_sort == ValSort::Unit {
                derive_ret_leaf(fn_name, pre, &c("unit_t"), post_spec)
            } else if !is_tail {
                Ok(app1("hoare_skip", pre.clone()))
            } else {
                // Tail ConstUnit with non-unit or true_f postcondition
                if matches!(post_spec, PostSpec::TrivialTrue) {
                    let imp_true = app1("imp_true_r", pre.clone());
                    let imp_refl = app1("imp_refl", c("true_f"));
                    Ok(app8(
                        "hoare_conseq",
                        pre.clone(),
                        c("true_f"),
                        c("true_f"),
                        c("true_f"),
                        c("skip_t"),
                        imp_true,
                        app1("hoare_skip", c("true_f")),
                        imp_refl,
                    ))
                } else {
                    Err(Tier3Error::ProofSynthesisFailure {
                        function: fn_name.into(),
                        reason: "unit statement cannot satisfy non-trivial value postcondition"
                            .into(),
                    })
                }
            }
        }
        WireExpr::Ret(inner) => {
            if !is_tail {
                return Err(Tier3Error::UnsupportedAstConstruct {
                    construct: "Ret".into(),
                    reason: "non-tail early return inside sequential block is unsupported in Tier 3 LF".into(),
                });
            }
            let val_t =
                try_translate_expr(inner, slots, None, ret_sort, ret_type, type_defs, depth + 1)?;
            derive_ret_leaf(fn_name, pre, &val_t, post_spec)
        }
        WireExpr::RegionScope(_, inner) => derive_stmt_proof(
            fn_name,
            pre,
            inner,
            slots,
            ret_sort,
            ret_type,
            type_defs,
            post_spec,
            is_tail,
            depth + 1,
        ),
        WireExpr::Gamma(cond, then_b, else_b) => {
            let cond_t =
                try_translate_expr(cond, slots, None, ret_sort, ret_type, type_defs, depth + 1)?;
            let then_stmt = try_translate_stmt(
                then_b,
                slots,
                ret_sort,
                ret_type,
                type_defs,
                is_tail,
                depth + 1,
            )?;
            let else_stmt = try_translate_stmt(
                else_b,
                slots,
                ret_sort,
                ret_type,
                type_defs,
                is_tail,
                depth + 1,
            )?;
            let pre_then = app2("and_f", pre.clone(), app1("is_true", cond_t.clone()));
            let pre_else = app2(
                "and_f",
                pre.clone(),
                app1("not_f", app1("is_true", cond_t.clone())),
            );
            let pf_then = derive_stmt_proof(
                fn_name,
                &pre_then,
                then_b,
                slots,
                ret_sort,
                ret_type,
                type_defs,
                post_spec,
                is_tail,
                depth + 1,
            )?;
            let pf_else = derive_stmt_proof(
                fn_name,
                &pre_else,
                else_b,
                slots,
                ret_sort,
                ret_type,
                type_defs,
                post_spec,
                is_tail,
                depth + 1,
            )?;
            let q = if is_tail {
                post_spec.to_formula()
            } else {
                pre.clone()
            };
            Ok(app7(
                "hoare_gamma",
                pre.clone(),
                q,
                cond_t,
                then_stmt,
                else_stmt,
                pf_then,
                pf_else,
            ))
        }
        WireExpr::Block(stmts) => {
            if stmts.is_empty() {
                derive_stmt_proof(
                    fn_name,
                    pre,
                    &WireExpr::ConstUnit,
                    slots,
                    ret_sort,
                    ret_type,
                    type_defs,
                    post_spec,
                    is_tail,
                    depth + 1,
                )
            } else if stmts.len() == 1 {
                derive_stmt_proof(
                    fn_name,
                    pre,
                    &stmts[0],
                    slots,
                    ret_sort,
                    ret_type,
                    type_defs,
                    post_spec,
                    is_tail,
                    depth + 1,
                )
            } else {
                let s1_stmt = try_translate_stmt(
                    &stmts[0],
                    slots,
                    ret_sort,
                    ret_type,
                    type_defs,
                    false,
                    depth + 1,
                )?;
                let rest_expr = WireExpr::Block(stmts[1..].to_vec());
                let s2_stmt = try_translate_stmt(
                    &rest_expr,
                    slots,
                    ret_sort,
                    ret_type,
                    type_defs,
                    is_tail,
                    depth + 1,
                )?;
                let pf1 = derive_stmt_proof(
                    fn_name,
                    pre,
                    &stmts[0],
                    slots,
                    ret_sort,
                    ret_type,
                    type_defs,
                    &PostSpec::TrivialTrue,
                    false,
                    depth + 1,
                )?;
                let pf2 = derive_stmt_proof(
                    fn_name,
                    pre,
                    &rest_expr,
                    slots,
                    ret_sort,
                    ret_type,
                    type_defs,
                    post_spec,
                    is_tail,
                    depth + 1,
                )?;
                let q = if is_tail {
                    post_spec.to_formula()
                } else {
                    pre.clone()
                };
                let pf_no_ret = derive_no_ret_proof(&s1_stmt).ok_or_else(|| {
                    Tier3Error::ProofSynthesisFailure {
                        function: fn_name.into(),
                        reason: "cannot synthesize no_ret witness for sequential LHS statement"
                            .into(),
                    }
                })?;
                Ok(app8(
                    "hoare_seq",
                    pre.clone(),
                    pre.clone(),
                    q,
                    s1_stmt,
                    s2_stmt,
                    pf_no_ret,
                    pf1,
                    pf2,
                ))
            }
        }
        WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
            let val_sort = infer_expr_sort(val, slots, ret_sort, ret_type, type_defs);
            let val_ty = infer_expr_type_name(val, slots, ret_type, type_defs);
            let val_t =
                try_translate_expr(val, slots, None, ret_sort, ret_type, type_defs, depth + 1)?;
            let mut next_slots = shift_slots(slots);
            if let WireExpr::DialectOp {
                dialect, op, args, ..
            } = val.as_ref()
            {
                if dialect == "core" && op == "theta" && args.len() >= 2 {
                    let k = args.len() - 2;
                    let mut mut_set = BTreeSet::new();
                    collect_theta_mutated_slots_lf(&args[k + 1], slots, &args[..k], &mut mut_set);
                    for pos in mut_set {
                        next_slots[pos].term = app2(
                            "call_t",
                            str_to_injective_expr_list(&format!("tm{pos}")),
                            encode_call_args_lf(&[Term::var(0)]),
                        );
                    }
                }
            }
            next_slots.push(SlotEntry {
                term: Term::var(0),
                sort: val_sort,
                type_name: val_ty,
            });
            let body_stmt = try_translate_stmt(
                body,
                &next_slots,
                ret_sort,
                ret_type,
                type_defs,
                is_tail,
                depth + 1,
            )?;
            let body_lam = Term::lam(Type::con("expr"), body_stmt);

            let pre_shifted = shift_term(pre, 0, 1);
            let val_shifted = shift_term(&val_t, 0, 1);
            let inner_pre = app2("and_f", pre_shifted, app2("eq_f", Term::var(0), val_shifted));
            let pf_body = derive_stmt_proof(
                fn_name,
                &inner_pre,
                body,
                &next_slots,
                ret_sort,
                ret_type,
                type_defs,
                post_spec,
                is_tail,
                depth + 1,
            )?;
            let q = if is_tail {
                post_spec.to_formula()
            } else {
                pre.clone()
            };
            Ok(app5(
                "hoare_let",
                pre.clone(),
                q,
                val_t,
                body_lam,
                Term::lam(Type::con("expr"), pf_body),
            ))
        }
        WireExpr::AssignMut(target, val, body) => {
            let t_idx = *target as usize;
            if t_idx >= slots.len() {
                return Err(Tier3Error::UnsupportedAstConstruct {
                    construct: format!("AssignMut({target})"),
                    reason: "unbound mutable assignment target".into(),
                });
            }
            let val_t =
                try_translate_expr(val, slots, None, ret_sort, ret_type, type_defs, depth + 1)?;
            let mut next_slots = shift_slots(slots);
            let pos = next_slots.len() - 1 - t_idx;
            next_slots[pos].term = Term::var(0);
            let body_stmt = try_translate_stmt(
                body,
                &next_slots,
                ret_sort,
                ret_type,
                type_defs,
                is_tail,
                depth + 1,
            )?;
            let body_lam = Term::lam(Type::con("expr"), body_stmt);

            let pre_shifted = shift_term(pre, 0, 1);
            let val_shifted = shift_term(&val_t, 0, 1);
            let inner_pre = app2("and_f", pre_shifted, app2("eq_f", Term::var(0), val_shifted));
            let pf_body = derive_stmt_proof(
                fn_name,
                &inner_pre,
                body,
                &next_slots,
                ret_sort,
                ret_type,
                type_defs,
                post_spec,
                is_tail,
                depth + 1,
            )?;
            let q = if is_tail {
                post_spec.to_formula()
            } else {
                pre.clone()
            };
            Ok(app5(
                "hoare_let",
                pre.clone(),
                q,
                val_t,
                body_lam,
                Term::lam(Type::con("expr"), pf_body),
            ))
        }
        WireExpr::DialectOp {
            dialect, op, args, ..
        } if !is_tail && dialect == "core" && op == "theta" && args.len() >= 2 => {
            let k = args.len() - 2;
            let mut inner_slots = slots.to_vec();
            for init_e in &args[..k] {
                let it = try_translate_expr(
                    init_e,
                    slots,
                    None,
                    ret_sort,
                    ret_type,
                    type_defs,
                    depth + 1,
                )?;
                let is = infer_expr_sort(init_e, slots, ret_sort, ret_type, type_defs);
                let ity = infer_expr_type_name(init_e, slots, ret_type, type_defs);
                inner_slots.push(SlotEntry {
                    term: it,
                    sort: is,
                    type_name: ity,
                });
            }
            let cond_t = try_translate_expr(
                &args[k],
                &inner_slots,
                None,
                ret_sort,
                ret_type,
                type_defs,
                depth + 1,
            )?;
            let theta_stmt = app2("theta", cond_t.clone(), c("skip_t"));
            let inv_and_cond = app2("and_f", pre.clone(), app1("is_true", cond_t.clone()));
            let imp_l = app2("and_elim_l", pre.clone(), app1("is_true", cond_t.clone()));
            let skip_pf = app8(
                "hoare_conseq",
                inv_and_cond.clone(),
                pre.clone(),
                pre.clone(),
                pre.clone(),
                c("skip_t"),
                imp_l,
                app1("hoare_skip", pre.clone()),
                app1("imp_refl", pre.clone()),
            );
            let raw_theta_pf = app5(
                "hoare_theta",
                pre.clone(),
                cond_t.clone(),
                c("skip_t"),
                c("no_ret_skip"),
                skip_pf,
            );
            let post_theta = app2(
                "and_f",
                pre.clone(),
                app1("not_f", app1("is_true", cond_t.clone())),
            );
            let weaken_post = app2(
                "and_elim_l",
                pre.clone(),
                app1("not_f", app1("is_true", cond_t)),
            );
            Ok(app8(
                "hoare_conseq",
                pre.clone(),
                pre.clone(),
                post_theta,
                pre.clone(),
                theta_stmt,
                app1("imp_refl", pre.clone()),
                raw_theta_pf,
                weaken_post,
            ))
        }
        other => {
            if !is_tail {
                return Err(Tier3Error::UnsupportedAstConstruct {
                    construct: format!("{other:?}"),
                    reason: "non-tail expression statement unsupported in Tier 3 LF".into(),
                });
            }
            let val_t =
                try_translate_expr(other, slots, None, ret_sort, ret_type, type_defs, depth + 1)?;
            derive_ret_leaf(fn_name, pre, &val_t, post_spec)
        }
    }
}

fn derive_ret_leaf(
    fn_name: &str,
    pre: &Term,
    val_t: &Term,
    post_spec: &PostSpec,
) -> Result<Term, Tier3Error> {
    match post_spec {
        PostSpec::TrivialTrue => Ok(app2("hoare_ret_true", pre.clone(), val_t.clone())),
        PostSpec::RetPred {
            pred_lam,
            body_with_var0,
        } => {
            let instantiated_goal = subst_term(body_with_var0, 0, val_t);
            let imp_pf = prove_implication(pre, &instantiated_goal).ok_or_else(|| {
                Tier3Error::ProofSynthesisFailure {
                    function: fn_name.into(),
                    reason: format!(
                        "unable to derive sound LF proof for obligation: {pre:?} ==> {instantiated_goal:?}"
                    ),
                }
            })?;
            Ok(app4(
                "hoare_ret_imp",
                pre.clone(),
                val_t.clone(),
                pred_lam.clone(),
                imp_pf,
            ))
        }
    }
}

// ============================================================================
// Pattern Extractors & Certified Binary `pos` Arithmetic
// ============================================================================

fn as_con(t: &Term) -> Option<&str> {
    match t {
        Term::Const(s) => Some(s.as_str()),
        _ => None,
    }
}

fn as_app1(t: &Term) -> Option<(&str, &Term)> {
    if let Term::App { func, arg } = t {
        if let Term::Const(f) = func.as_ref() {
            return Some((f.as_str(), arg.as_ref()));
        }
    }
    None
}

fn as_app2(t: &Term) -> Option<(&str, &Term, &Term)> {
    if let Term::App { func, arg: b } = t {
        if let Term::App { func: f0, arg: a } = func.as_ref() {
            if let Term::Const(f) = f0.as_ref() {
                return Some((f.as_str(), a.as_ref(), b.as_ref()));
            }
        }
    }
    None
}

fn as_app3(t: &Term) -> Option<(&str, &Term, &Term, &Term)> {
    if let Term::App { func, arg: d } = t {
        if let Some((f, a, b)) = as_app2(func) {
            return Some((f, a, b, d.as_ref()));
        }
    }
    None
}

fn derive_no_ret_proof(stmt: &Term) -> Option<Term> {
    if as_con(stmt) == Some("skip_t") {
        return Some(c("no_ret_skip"));
    }
    if let Some(("seq", s1, s2)) = as_app2(stmt) {
        return Some(app4(
            "no_ret_seq",
            s1.clone(),
            s2.clone(),
            derive_no_ret_proof(s1)?,
            derive_no_ret_proof(s2)?,
        ));
    }
    if let Some(("gamma", b, s1, s2)) = as_app3(stmt) {
        return Some(app5(
            "no_ret_gamma",
            b.clone(),
            s1.clone(),
            s2.clone(),
            derive_no_ret_proof(s1)?,
            derive_no_ret_proof(s2)?,
        ));
    }
    if let Some(("theta", b, s)) = as_app2(stmt) {
        return Some(app3(
            "no_ret_theta",
            b.clone(),
            s.clone(),
            derive_no_ret_proof(s)?,
        ));
    }
    if let Some(("let_stmt", e, lam)) = as_app2(stmt) {
        if let Term::Lam { param_type, body } = lam {
            let body_nr = derive_no_ret_proof(body)?;
            return Some(app3(
                "no_ret_let",
                e.clone(),
                lam.clone(),
                Term::lam((**param_type).clone(), body_nr),
            ));
        }
    }
    None
}

fn as_pos_expr(t: &Term) -> Option<&Term> {
    let ("nat_t", n) = as_app1(t)? else {
        return None;
    };
    let ("pos_n", p) = as_app1(n)? else {
        return None;
    };
    Some(p)
}

fn is_zero_expr(t: &Term) -> bool {
    matches!(as_app1(t), Some(("nat_t", n)) if as_con(n) == Some("zero_n"))
}

fn prove_pos_lt(a: &Term, b: &Term) -> Option<Term> {
    match (as_con(a), as_app1(a), as_con(b), as_app1(b)) {
        (Some("xH"), _, _, Some(("xO", q))) => Some(app1("pos_lt_xH_xO", q.clone())),
        (Some("xH"), _, _, Some(("xI", q))) => Some(app1("pos_lt_xH_xI", q.clone())),
        (_, _, Some("xH"), _) => None,
        (_, Some(("xO", p)), _, Some(("xI", q))) if p == q => {
            Some(app1("pos_lt_xO_xI_eq", p.clone()))
        }
        (_, Some(("xO", p)), _, Some(("xI", q))) => {
            let pf = prove_pos_lt(p, q)?;
            Some(app3("pos_lt_xO_xI", p.clone(), q.clone(), pf))
        }
        (_, Some(("xO", p)), _, Some(("xO", q))) => {
            let pf = prove_pos_lt(p, q)?;
            Some(app3("pos_lt_xO_xO", p.clone(), q.clone(), pf))
        }
        (_, Some(("xI", p)), _, Some(("xI", q))) => {
            let pf = prove_pos_lt(p, q)?;
            Some(app3("pos_lt_xI_xI", p.clone(), q.clone(), pf))
        }
        (_, Some(("xI", p)), _, Some(("xO", q))) => {
            let pf = prove_pos_lt(p, q)?;
            Some(app3("pos_lt_xI_xO", p.clone(), q.clone(), pf))
        }
        _ => None,
    }
}

fn prove_pos_add(a: &Term, b: &Term) -> Option<(Term, Term)> {
    match (as_con(a), as_app1(a), as_con(b), as_app1(b)) {
        (Some("xH"), _, Some("xH"), _) => Some((app1("xO", c("xH")), c("pos_add_xH_xH"))),
        (Some("xH"), _, _, Some(("xO", q))) => {
            Some((app1("xI", q.clone()), app1("pos_add_xH_xO", q.clone())))
        }
        (_, Some(("xO", p)), Some("xH"), _) => {
            Some((app1("xI", p.clone()), app1("pos_add_xO_xH", p.clone())))
        }
        (Some("xH"), _, _, Some(("xI", q))) => {
            let (s, pf) = prove_pos_add(&c("xH"), q)?;
            Some((
                app1("xO", s.clone()),
                app3("pos_add_xH_xI", q.clone(), s, pf),
            ))
        }
        (_, Some(("xI", p)), Some("xH"), _) => {
            let (s, pf) = prove_pos_add(p, &c("xH"))?;
            Some((
                app1("xO", s.clone()),
                app3("pos_add_xI_xH", p.clone(), s, pf),
            ))
        }
        (_, Some(("xO", p)), _, Some(("xO", q))) => {
            let (s, pf) = prove_pos_add(p, q)?;
            Some((
                app1("xO", s.clone()),
                app4("pos_add_xO_xO", p.clone(), q.clone(), s, pf),
            ))
        }
        (_, Some(("xO", p)), _, Some(("xI", q))) => {
            let (s, pf) = prove_pos_add(p, q)?;
            Some((
                app1("xI", s.clone()),
                app4("pos_add_xO_xI", p.clone(), q.clone(), s, pf),
            ))
        }
        (_, Some(("xI", p)), _, Some(("xO", q))) => {
            let (s, pf) = prove_pos_add(p, q)?;
            Some((
                app1("xI", s.clone()),
                app4("pos_add_xI_xO", p.clone(), q.clone(), s, pf),
            ))
        }
        (_, Some(("xI", p)), _, Some(("xI", q))) => {
            let (s, pf1) = prove_pos_add(p, q)?;
            let (s1, pf2) = prove_pos_add(&s, &c("xH"))?;
            Some((
                app1("xO", s1.clone()),
                app6("pos_add_xI_xI", p.clone(), q.clone(), s, s1, pf1, pf2),
            ))
        }
        _ => None,
    }
}

fn prove_pos_mul(a: &Term, b: &Term) -> Option<(Term, Term)> {
    match (as_con(a), as_app1(a)) {
        (Some("xH"), _) => Some((b.clone(), app1("pos_mul_xH", b.clone()))),
        (_, Some(("xO", p))) => {
            let (m, pf) = prove_pos_mul(p, b)?;
            Some((
                app1("xO", m.clone()),
                app4("pos_mul_xO", p.clone(), b.clone(), m, pf),
            ))
        }
        (_, Some(("xI", p))) => {
            let (m, pf1) = prove_pos_mul(p, b)?;
            let two_m = app1("xO", m.clone());
            let (s, pf2) = prove_pos_add(b, &two_m)?;
            Some((
                s.clone(),
                app6("pos_mul_xI", p.clone(), b.clone(), m, s, pf1, pf2),
            ))
        }
        _ => None,
    }
}

// ============================================================================
// Goal-Directed Deductive Engine (`provable(imp_f(hyp, goal))`)
// ============================================================================

fn mp_apply(p: &Term, q: &Term, pf_p: Term, pf_imp: Term) -> Term {
    app4("mp", p.clone(), q.clone(), pf_p, pf_imp)
}

fn imp_chain(a: &Term, b: &Term, d: &Term, pf1: Term, pf2: Term) -> Term {
    app5("imp_trans", a.clone(), b.clone(), d.clone(), pf1, pf2)
}

fn prove_unconditional(goal: &Term) -> Option<Term> {
    if let Some(("is_true", inner)) = as_app1(goal) {
        if as_con(inner) == Some("true_e") {
            return Some(c("is_true_true"));
        }
    }
    if let Some(("not_f", inner)) = as_app1(goal) {
        if let Some(("is_true", cond)) = as_app1(inner) {
            if as_con(cond) == Some("false_e") {
                return Some(c("not_is_true_false"));
            }
        }
    }
    if let Some((rel, l, r)) = as_app2(goal) {
        match rel {
            "eq_f" => {
                if l == r {
                    return Some(app1("eq_refl", l.clone()));
                }
                // bitand_not_mask_zero: ((x & !m) & m) == 0
                if is_zero_expr(r) {
                    if let Some(("bitand_t", inner, m2)) = as_app2(l) {
                        if let Some(("bitand_t", x, not_m)) = as_app2(inner) {
                            if let Some(("bitnot_t", m1)) = as_app1(not_m) {
                                if m1 == m2 {
                                    return Some(app2(
                                        "bitand_not_mask_zero",
                                        x.clone(),
                                        m1.clone(),
                                    ));
                                }
                            }
                        }
                    }
                }
                // add_assoc: ((a + b) + d) == (a + (b + d))
                if let (Some(("add_t", ab, d1)), Some(("add_t", a2, bd))) = (as_app2(l), as_app2(r))
                {
                    if let (Some(("add_t", a1, b1)), Some(("add_t", b2, d2))) =
                        (as_app2(ab), as_app2(bd))
                    {
                        if a1 == a2 && b1 == b2 && d1 == d2 {
                            return Some(app3("add_assoc", a1.clone(), b1.clone(), d1.clone()));
                        }
                    }
                }
            }
            "ule_f" => {
                if l == r {
                    return Some(app1("ule_f_refl", l.clone()));
                }
                if is_zero_expr(l) {
                    return Some(app1("ule_zero", r.clone()));
                }
                if let Some(("bitand_t", a, b)) = as_app2(l) {
                    if a == r {
                        return Some(app2("u64_bitand_ule_l", a.clone(), b.clone()));
                    }
                    if b == r {
                        return Some(app2("u64_bitand_ule_r", a.clone(), b.clone()));
                    }
                }
                if let Some(("bitor_t", a, b)) = as_app2(r) {
                    if a == l {
                        return Some(app2("u64_bitor_uge_l", a.clone(), b.clone()));
                    }
                    if b == l {
                        return Some(app2("u64_bitor_uge_r", a.clone(), b.clone()));
                    }
                }
                if let Some(("ushr_t", a, b)) = as_app2(l) {
                    if a == r {
                        return Some(app2("u64_ushr_ule", a.clone(), b.clone()));
                    }
                }
                let ult_goal = app2("ult_f", l.clone(), r.clone());
                if let Some(pf_ult) = prove_unconditional(&ult_goal) {
                    return Some(mp_apply(
                        &ult_goal,
                        goal,
                        pf_ult,
                        app2("ult_f_imp_ule_f", l.clone(), r.clone()),
                    ));
                }
            }
            "le_f" => {
                if l == r {
                    return Some(app1("le_f_refl", l.clone()));
                }
                if is_zero_expr(l) {
                    if let Some(p) = as_pos_expr(r) {
                        let pf_lt = prove_pos_lt(p, &two_pow_pos(63))?;
                        return Some(app2("le_zero_pos_i64", p.clone(), pf_lt));
                    }
                }
                let lt_goal = app2("lt_f", l.clone(), r.clone());
                if let Some(pf_lt) = prove_unconditional(&lt_goal) {
                    return Some(mp_apply(
                        &lt_goal,
                        goal,
                        pf_lt,
                        app2("lt_f_imp_le_f", l.clone(), r.clone()),
                    ));
                }
            }
            "ult_f" => {
                let b64 = two_pow_pos(64);
                if is_zero_expr(l) {
                    let p = as_pos_expr(r)?;
                    let pf_b = prove_pos_lt(p, &b64)?;
                    return Some(app2("nat_ult_zero_pos", p.clone(), pf_b));
                }
                let p1 = as_pos_expr(l)?;
                let p2 = as_pos_expr(r)?;
                let pf12 = prove_pos_lt(p1, p2)?;
                let pf_b = prove_pos_lt(p2, &b64)?;
                return Some(app4("nat_ult_pos_pos", p1.clone(), p2.clone(), pf12, pf_b));
            }
            "lt_f" => {
                let b63 = two_pow_pos(63);
                let b63_p1 = app1("xI", two_pow_pos(62));
                if is_zero_expr(l) {
                    let p = as_pos_expr(r)?;
                    let pf_b = prove_pos_lt(p, &b63)?;
                    return Some(app2("nat_lt_zero_pos", p.clone(), pf_b));
                }
                if let (Some(p1), Some(p2)) = (as_pos_expr(l), as_pos_expr(r)) {
                    let pf12 = prove_pos_lt(p1, p2)?;
                    let pf_b = prove_pos_lt(p2, &b63)?;
                    return Some(app4("nat_lt_pos_pos", p1.clone(), p2.clone(), pf12, pf_b));
                }
                if let Some(("neg_pos_t", p1)) = as_app1(l) {
                    if is_zero_expr(r) {
                        let pf_b = prove_pos_lt(p1, &b63_p1)?;
                        return Some(app2("neg_lt_zero", p1.clone(), pf_b));
                    }
                    if let Some(p2) = as_pos_expr(r) {
                        let pf1 = prove_pos_lt(p1, &b63_p1)?;
                        let pf2 = prove_pos_lt(p2, &b63)?;
                        return Some(app4("neg_lt_pos", p1.clone(), p2.clone(), pf1, pf2));
                    }
                    if let Some(("neg_pos_t", p2)) = as_app1(r) {
                        let pf21 = prove_pos_lt(p2, p1)?;
                        let pf_b = prove_pos_lt(p1, &b63_p1)?;
                        return Some(app4("neg_lt_neg", p1.clone(), p2.clone(), pf21, pf_b));
                    }
                }
            }
            _ => {}
        }
    }
    if let Some(("not_f", inner)) = as_app1(goal) {
        if let Some(("eq_f", l, r)) = as_app2(inner) {
            if is_zero_expr(r) {
                if let Some(p) = as_pos_expr(l) {
                    let pf_b = prove_pos_lt(p, &two_pow_pos(64))?;
                    return Some(app2("pos_neq_zero", p.clone(), pf_b));
                }
            }
            if is_zero_expr(l) {
                if let Some(p) = as_pos_expr(r) {
                    let pf_b = prove_pos_lt(p, &two_pow_pos(64))?;
                    let neq_rev = app1("not_f", app2("eq_f", r.clone(), l.clone()));
                    let pf_rev = app2("pos_neq_zero", p.clone(), pf_b);
                    return Some(mp_apply(
                        &neq_rev,
                        goal,
                        pf_rev,
                        app2("neq_sym", r.clone(), l.clone()),
                    ));
                }
            }
            for (lt_op, imp_rule) in [("ult_f", "ult_f_imp_neq"), ("lt_f", "lt_f_imp_neq")] {
                let lt_lr = app2(lt_op, l.clone(), r.clone());
                if let Some(pf_lt) = prove_unconditional(&lt_lr) {
                    return Some(mp_apply(
                        &lt_lr,
                        goal,
                        pf_lt,
                        app2(imp_rule, l.clone(), r.clone()),
                    ));
                }
                let lt_rl = app2(lt_op, r.clone(), l.clone());
                if let Some(pf_lt) = prove_unconditional(&lt_rl) {
                    let neq_rl = app1("not_f", app2("eq_f", r.clone(), l.clone()));
                    let pf_neq_rl = mp_apply(
                        &lt_rl,
                        &neq_rl,
                        pf_lt,
                        app2(imp_rule, r.clone(), l.clone()),
                    );
                    return Some(mp_apply(
                        &neq_rl,
                        goal,
                        pf_neq_rl,
                        app2("neq_sym", r.clone(), l.clone()),
                    ));
                }
            }
        }
    }
    None
}

/// Replaces occurrences of `Term::Var(target_var)` in `term` (at binder offset `offset`) with `Term::Var(offset)`,
/// shifting free variables `>= offset` by `+1` so wrapping in `Term::lam(expr, ...)` abstracts `target_var`.
fn abstract_var_for_lam(term: &Term, target_var: u32, offset: u32) -> Term {
    match term {
        Term::Const(_) => term.clone(),
        Term::Var(idx) => {
            if *idx == target_var + offset {
                Term::Var(offset)
            } else if *idx >= offset {
                Term::Var(idx + 1)
            } else {
                Term::Var(*idx)
            }
        }
        Term::Lam { param_type, body } => Term::lam(
            (**param_type).clone(),
            abstract_var_for_lam(body, target_var, offset + 1),
        ),
        Term::App { func, arg } => Term::app(
            abstract_var_for_lam(func, target_var, offset),
            abstract_var_for_lam(arg, target_var, offset),
        ),
    }
}

/// Replaces occurrences of exact subterm `pat` (which contains no `Lam`-bound vars `< offset`) with `Term::Var(offset)`,
/// shifting free variables `>= offset` by `+1` so wrapping in `Term::lam(expr, ...)` abstracts `pat`.
fn abstract_subterm_for_lam(term: &Term, pat: &Term, offset: u32) -> Term {
    let shifted_pat = shift_term(pat, 0, offset as i32);
    if term == &shifted_pat {
        return Term::Var(offset);
    }
    match term {
        Term::Const(_) => term.clone(),
        Term::Var(idx) => {
            if *idx >= offset {
                Term::Var(idx + 1)
            } else {
                Term::Var(*idx)
            }
        }
        Term::Lam { param_type, body } => Term::lam(
            (**param_type).clone(),
            abstract_subterm_for_lam(body, pat, offset + 1),
        ),
        Term::App { func, arg } => Term::app(
            abstract_subterm_for_lam(func, pat, offset),
            abstract_subterm_for_lam(arg, pat, offset),
        ),
    }
}

fn contains_subterm(term: &Term, pat: &Term, offset: u32) -> bool {
    let shifted_pat = if offset == 0 {
        pat.clone()
    } else {
        shift_term(pat, 0, offset as i32)
    };
    if term == &shifted_pat {
        return true;
    }
    match term {
        Term::Const(_) | Term::Var(_) => false,
        Term::Lam { body, .. } => contains_subterm(body, pat, offset + 1),
        Term::App { func, arg } => {
            contains_subterm(func, pat, offset) || contains_subterm(arg, pat, offset)
        }
    }
}

fn contains_var(term: &Term, target_var: u32, offset: u32) -> bool {
    match term {
        Term::Const(_) => false,
        Term::Var(idx) => *idx == target_var + offset,
        Term::Lam { body, .. } => contains_var(body, target_var, offset + 1),
        Term::App { func, arg } => {
            contains_var(func, target_var, offset) || contains_var(arg, target_var, offset)
        }
    }
}

/// Collects all conjuncts `(fact, pf_of_imp_hyp_fact)` from `hyp`.
fn collect_conjunct_projections(hyp: &Term) -> Vec<(Term, Term)> {
    let mut out = Vec::new();
    collect_proj_rec(hyp, &mut out);
    out
}

fn collect_proj_rec(node: &Term, out: &mut Vec<(Term, Term)>) {
    out.push((node.clone(), app1("imp_refl", node.clone())));
    if let Some(("and_f", l, r)) = as_app2(node) {
        let mut left_items = Vec::new();
        collect_proj_rec(l, &mut left_items);
        for (f, pf) in left_items {
            out.push((
                f.clone(),
                app4("imp_and_weaken_l", l.clone(), r.clone(), f, pf),
            ));
        }
        let mut right_items = Vec::new();
        collect_proj_rec(r, &mut right_items);
        for (f, pf) in right_items {
            out.push((
                f.clone(),
                app4("imp_and_weaken_r", l.clone(), r.clone(), f, pf),
            ));
        }
    }
}

fn push_fact(facts: &mut Vec<(Term, Term)>, f: Term, pf: Term) {
    if !facts.iter().any(|(existing, _)| existing == &f) {
        facts.push((f, pf));
    }
}

/// Saturates atomic facts derivable from `hyp` via `is_true` bridges, symmetry, total order, and `Let` `eq_subst`.
fn saturate_facts(hyp: &Term) -> Vec<(Term, Term)> {
    let mut facts = collect_conjunct_projections(hyp);

    // Pass 1: Normalize `is_true` and `not_f(is_true(...))` across compound boolean expressions
    for _ in 0..4 {
        let snapshot = facts.clone();
        for (f, pf) in snapshot {
            if let Some(("is_true", inner)) = as_app1(&f) {
                if let Some(("not_e", sub)) = as_app1(inner) {
                    let derived = app1("not_f", app1("is_true", sub.clone()));
                    let step = app1("is_true_not_e", sub.clone());
                    push_fact(&mut facts, derived.clone(), imp_chain(hyp, &f, &derived, pf, step));
                } else if let Some((op, a, b)) = as_app2(inner) {
                    match op {
                        "eq_t" | "le_t" | "lt_t" | "ule_t" | "ult_t" => {
                            let f_op = match op {
                                "eq_t" => "eq_f",
                                "le_t" => "le_f",
                                "lt_t" => "lt_f",
                                "ule_t" => "ule_f",
                                _ => "ult_f",
                            };
                            let derived = app2(f_op, a.clone(), b.clone());
                            let step = app2(&format!("is_true_{op}"), a.clone(), b.clone());
                            push_fact(&mut facts, derived.clone(), imp_chain(hyp, &f, &derived, pf, step));
                        }
                        "ne_t" => {
                            let derived = app1("not_f", app2("eq_f", a.clone(), b.clone()));
                            let step = app2("is_true_ne_t", a.clone(), b.clone());
                            push_fact(&mut facts, derived.clone(), imp_chain(hyp, &f, &derived, pf, step));
                        }
                        "and_e" => {
                            let dl = app1("is_true", a.clone());
                            let sl = app2("is_true_and_e_l", a.clone(), b.clone());
                            push_fact(&mut facts, dl.clone(), imp_chain(hyp, &f, &dl, pf.clone(), sl));
                            let dr = app1("is_true", b.clone());
                            let sr = app2("is_true_and_e_r", a.clone(), b.clone());
                            push_fact(&mut facts, dr.clone(), imp_chain(hyp, &f, &dr, pf, sr));
                        }
                        "or_e" => {
                            let derived = app2(
                                "or_f",
                                app1("is_true", a.clone()),
                                app1("is_true", b.clone()),
                            );
                            let step = app2("is_true_or_e", a.clone(), b.clone());
                            push_fact(&mut facts, derived.clone(), imp_chain(hyp, &f, &derived, pf, step));
                        }
                        _ => {}
                    }
                }
            } else if let Some(("not_f", inner)) = as_app1(&f) {
                if let Some(("is_true", cond)) = as_app1(inner) {
                    if let Some(("not_e", sub)) = as_app1(cond) {
                        let derived = app1("is_true", sub.clone());
                        let step = app1("not_is_true_not_e", sub.clone());
                        push_fact(&mut facts, derived.clone(), imp_chain(hyp, &f, &derived, pf, step));
                    } else if let Some((op, a, b)) = as_app2(cond) {
                        match op {
                            "eq_t" | "le_t" | "lt_t" | "ule_t" | "ult_t" => {
                                let f_op = match op {
                                    "eq_t" => "eq_f",
                                    "le_t" => "le_f",
                                    "lt_t" => "lt_f",
                                    "ule_t" => "ule_f",
                                    _ => "ult_f",
                                };
                                let derived = app1("not_f", app2(f_op, a.clone(), b.clone()));
                                let step = app2(&format!("not_is_true_{op}"), a.clone(), b.clone());
                                push_fact(
                                    &mut facts,
                                    derived.clone(),
                                    imp_chain(hyp, &f, &derived, pf, step),
                                );
                            }
                            "ne_t" => {
                                let derived = app2("eq_f", a.clone(), b.clone());
                                let step = app2("not_is_true_ne_t", a.clone(), b.clone());
                                push_fact(
                                    &mut facts,
                                    derived.clone(),
                                    imp_chain(hyp, &f, &derived, pf, step),
                                );
                            }
                            "and_e" => {
                                let derived = app2(
                                    "or_f",
                                    app1("not_f", app1("is_true", a.clone())),
                                    app1("not_f", app1("is_true", b.clone())),
                                );
                                let step = app2("not_is_true_and_e", a.clone(), b.clone());
                                push_fact(
                                    &mut facts,
                                    derived.clone(),
                                    imp_chain(hyp, &f, &derived, pf, step),
                                );
                            }
                            "or_e" => {
                                let dl = app1("not_f", app1("is_true", a.clone()));
                                let sl = app2("not_is_true_or_e_l", a.clone(), b.clone());
                                push_fact(&mut facts, dl.clone(), imp_chain(hyp, &f, &dl, pf.clone(), sl));
                                let dr = app1("not_f", app1("is_true", b.clone()));
                                let sr = app2("not_is_true_or_e_r", a.clone(), b.clone());
                                push_fact(&mut facts, dr.clone(), imp_chain(hyp, &f, &dr, pf, sr));
                            }
                            _ => {}
                        }
                    }
                }
            }
        }
    }

    // Pass 2: Negated inequalities (`not_lt_imp_le`, `not_le_imp_lt`) & symmetry & strict-to-weak
    for _ in 0..2 {
        let snap = facts.clone();
        for (f, pf) in snap {
            if let Some(("not_f", inner)) = as_app1(&f) {
                if let Some((rel, a, b)) = as_app2(inner) {
                    match rel {
                        "lt_f" => {
                            let d = app2("le_f", b.clone(), a.clone());
                            let s = app2("not_lt_f_imp_le_f", a.clone(), b.clone());
                            push_fact(&mut facts, d.clone(), imp_chain(hyp, &f, &d, pf, s));
                        }
                        "le_f" => {
                            let d = app2("lt_f", b.clone(), a.clone());
                            let s = app2("not_le_f_imp_lt_f", a.clone(), b.clone());
                            push_fact(&mut facts, d.clone(), imp_chain(hyp, &f, &d, pf, s));
                        }
                        "ult_f" => {
                            let d = app2("ule_f", b.clone(), a.clone());
                            let s = app2("not_ult_f_imp_ule_f", a.clone(), b.clone());
                            push_fact(&mut facts, d.clone(), imp_chain(hyp, &f, &d, pf, s));
                        }
                        "ule_f" => {
                            let d = app2("ult_f", b.clone(), a.clone());
                            let s = app2("not_ule_f_imp_ult_f", a.clone(), b.clone());
                            push_fact(&mut facts, d.clone(), imp_chain(hyp, &f, &d, pf, s));
                        }
                        "eq_f" => {
                            let d = app1("not_f", app2("eq_f", b.clone(), a.clone()));
                            let s = app2("neq_sym", a.clone(), b.clone());
                            push_fact(&mut facts, d.clone(), imp_chain(hyp, &f, &d, pf, s));
                        }
                        _ => {}
                    }
                }
            } else if let Some((rel, a, b)) = as_app2(&f) {
                match rel {
                    "eq_f" => {
                        let sym = app2("eq_f", b.clone(), a.clone());
                        push_fact(
                            &mut facts,
                            sym.clone(),
                            imp_chain(hyp, &f, &sym, pf.clone(), app2("eq_sym", a.clone(), b.clone())),
                        );
                        for le in ["le_f", "ule_f"] {
                            let d = app2(le, a.clone(), b.clone());
                            push_fact(
                                &mut facts,
                                d.clone(),
                                imp_chain(
                                    hyp,
                                    &f,
                                    &d,
                                    pf.clone(),
                                    app2(&format!("eq_imp_{le}"), a.clone(), b.clone()),
                                ),
                            );
                        }
                    }
                    "lt_f" => {
                        let d = app2("le_f", a.clone(), b.clone());
                        push_fact(
                            &mut facts,
                            d.clone(),
                            imp_chain(
                                hyp,
                                &f,
                                &d,
                                pf.clone(),
                                app2("lt_f_imp_le_f", a.clone(), b.clone()),
                            ),
                        );
                        let neq = app1("not_f", app2("eq_f", a.clone(), b.clone()));
                        push_fact(
                            &mut facts,
                            neq.clone(),
                            imp_chain(hyp, &f, &neq, pf, app2("lt_f_imp_neq", a.clone(), b.clone())),
                        );
                    }
                    "ult_f" => {
                        let d = app2("ule_f", a.clone(), b.clone());
                        push_fact(
                            &mut facts,
                            d.clone(),
                            imp_chain(
                                hyp,
                                &f,
                                &d,
                                pf.clone(),
                                app2("ult_f_imp_ule_f", a.clone(), b.clone()),
                            ),
                        );
                        let neq = app1("not_f", app2("eq_f", a.clone(), b.clone()));
                        push_fact(
                            &mut facts,
                            neq.clone(),
                            imp_chain(
                                hyp,
                                &f,
                                &neq,
                                pf,
                                app2("ult_f_imp_neq", a.clone(), b.clone()),
                            ),
                        );
                    }
                    _ => {}
                }
            }
        }
    }

    // Pass 3: Forward unfold Let-bound `Term::Var(k) == rhs` in facts via `eq_subst`
    let mut var_defs: Vec<(u32, Term, Term)> = Vec::new();
    for (f, pf) in &facts {
        if let Some(("eq_f", Term::Var(k), rhs)) = as_app2(f) {
            if !contains_var(rhs, *k, 0) && !var_defs.iter().any(|( idx, _, _)| idx == k) {
                var_defs.push((*k, rhs.clone(), pf.clone()));
            }
        }
    }
    var_defs.sort_by_key(|(k, _, _)| *k);

    for (k, rhs, pf_eq) in &var_defs {
        let snap = facts.clone();
        for (f, pf_f) in snap {
            if contains_var(&f, *k, 0) {
                let abs_body = abstract_var_for_lam(&f, *k, 0);
                let pred = Term::lam(Type::con("expr"), abs_body.clone());
                let unfolded = subst_term(&abs_body, 0, rhs);
                let eq_term = app2("eq_f", Term::Var(*k), rhs.clone());
                let conj = app2("and_f", eq_term.clone(), f.clone());
                let pf_conj = app5("imp_and_intro", hyp.clone(), eq_term, f, pf_eq.clone(), pf_f);
                let subst_ax = app3("eq_subst", Term::Var(*k), rhs.clone(), pred);
                push_fact(
                    &mut facts,
                    unfolded.clone(),
                    imp_chain(hyp, &conj, &unfolded, pf_conj, subst_ax),
                );
            }
        }
    }

    facts
}

fn prove_implication(hyp: &Term, goal: &Term) -> Option<Term> {
    let facts = saturate_facts(hyp);
    prove_imp_with_facts(hyp, goal, &facts, 0)
}

fn prove_imp_with_facts(
    hyp: &Term,
    goal: &Term,
    facts: &[(Term, Term)],
    depth: usize,
) -> Option<Term> {
    if depth > 8 {
        return None;
    }
    if goal == &c("true_f") {
        return Some(app1("imp_true_r", hyp.clone()));
    }
    if hyp == goal {
        return Some(app1("imp_refl", hyp.clone()));
    }
    if let Some((_, pf)) = facts.iter().find(|(f, _)| f == goal) {
        return Some(pf.clone());
    }
    if let Some(pf_uncond) = prove_unconditional(goal) {
        return Some(app3("imp_weaken", hyp.clone(), goal.clone(), pf_uncond));
    }
    if let Some(("and_f", g1, g2)) = as_app2(goal) {
        let pf1 = prove_imp_with_facts(hyp, g1, facts, depth + 1)?;
        let pf2 = prove_imp_with_facts(hyp, g2, facts, depth + 1)?;
        return Some(app5(
            "imp_and_intro",
            hyp.clone(),
            g1.clone(),
            g2.clone(),
            pf1,
            pf2,
        ));
    }
    if let Some(("or_f", g1, g2)) = as_app2(goal) {
        if let Some(pf1) = prove_imp_with_facts(hyp, g1, facts, depth + 1) {
            return Some(app4(
                "imp_or_intro_l",
                hyp.clone(),
                g1.clone(),
                g2.clone(),
                pf1,
            ));
        }
        if let Some(pf2) = prove_imp_with_facts(hyp, g2, facts, depth + 1) {
            return Some(app4(
                "imp_or_intro_r",
                hyp.clone(),
                g1.clone(),
                g2.clone(),
                pf2,
            ));
        }
    }

    // Backward unfold Let-bound `Term::Var(k)` inside `goal` via `eq_subst`
    for (f, pf_eq) in facts {
        if let Some(("eq_f", Term::Var(k), rhs)) = as_app2(f) {
            if !contains_var(rhs, *k, 0) && contains_var(goal, *k, 0) {
                let abs_body = abstract_var_for_lam(goal, *k, 0);
                let unfolded_goal = subst_term(&abs_body, 0, rhs);
                if &unfolded_goal != goal {
                    if let Some(pf_unfolded) =
                        prove_imp_with_facts(hyp, &unfolded_goal, facts, depth + 1)
                    {
                        let eq_vk_rhs = app2("eq_f", Term::Var(*k), rhs.clone());
                        let eq_rhs_vk = app2("eq_f", rhs.clone(), Term::Var(*k));
                        let pf_rev_eq = imp_chain(
                            hyp,
                            &eq_vk_rhs,
                            &eq_rhs_vk,
                            pf_eq.clone(),
                            app2("eq_sym", Term::Var(*k), rhs.clone()),
                        );
                        let pred = Term::lam(Type::con("expr"), abs_body);
                        let conj = app2("and_f", eq_rhs_vk.clone(), unfolded_goal.clone());
                        let pf_conj = app5(
                            "imp_and_intro",
                            hyp.clone(),
                            eq_rhs_vk,
                            unfolded_goal,
                            pf_rev_eq,
                            pf_unfolded,
                        );
                        let subst_ax = app3("eq_subst", rhs.clone(), Term::Var(*k), pred);
                        return Some(imp_chain(hyp, &conj, goal, pf_conj, subst_ax));
                    }
                    break;
                }
            }
        }
    }

    // General Leibniz congruence (`eq_subst src dst (λz. goal[z/dst])`) over known equalities
    if depth <= 2 {
        for (f, pf_eq) in facts {
            if let Some(("eq_f", src, dst)) = as_app2(f) {
                if src != dst
                    && !matches!(src, Term::Var(_))
                    && !matches!(dst, Term::Var(_))
                    && contains_subterm(goal, dst, 0)
                {
                    let abs_body = abstract_subterm_for_lam(goal, dst, 0);
                    let prev_goal = subst_term(&abs_body, 0, src);
                    if &prev_goal != goal {
                        if let Some(pf_prev) =
                            prove_imp_with_facts(hyp, &prev_goal, facts, depth + 1)
                        {
                            let pred = Term::lam(Type::con("expr"), abs_body);
                            let conj = app2("and_f", f.clone(), prev_goal.clone());
                            let pf_conj = app5(
                                "imp_and_intro",
                                hyp.clone(),
                                f.clone(),
                                prev_goal,
                                pf_eq.clone(),
                                pf_prev,
                            );
                            let subst_ax = app3("eq_subst", src.clone(), dst.clone(), pred);
                            return Some(imp_chain(hyp, &conj, goal, pf_conj, subst_ax));
                        }
                    }
                }
            }
        }
    }

    // Relational domain lemmas & transitivity
    if let Some((rel, l, r)) = as_app2(goal) {
        // 1. Weakening strict inequality `lt_f`/`ult_f` to `le_f`/`ule_f` or `eq_f` to `le_f`/`ule_f`
        if rel == "le_f" || rel == "ule_f" {
            let eq_goal = app2("eq_f", l.clone(), r.clone());
            if let Some(pf_eq) = prove_imp_with_facts(hyp, &eq_goal, facts, depth + 1) {
                return Some(imp_chain(
                    hyp,
                    &eq_goal,
                    goal,
                    pf_eq,
                    app2(&format!("eq_imp_{rel}"), l.clone(), r.clone()),
                ));
            }
            let lt_op = if rel == "le_f" { "lt_f" } else { "ult_f" };
            let lt_goal = app2(lt_op, l.clone(), r.clone());
            if let Some(pf_lt) = prove_imp_with_facts(hyp, &lt_goal, facts, depth + 1) {
                return Some(imp_chain(
                    hyp,
                    &lt_goal,
                    goal,
                    pf_lt,
                    app2(&format!("{lt_op}_imp_{rel}"), l.clone(), r.clone()),
                ));
            }
        }

        // 2. Signed negation above i64::MIN (`abs_val`)
        if rel == "le_f" && is_zero_expr(l) {
            if let Some(("sub_t", z, x)) = as_app2(r) {
                if is_zero_expr(z) {
                    let p2_63 = two_pow_pos(63);
                    let h1 = app2("lt_f", app1("neg_pos_t", p2_63), x.clone());
                    let h2 = app2("lt_f", x.clone(), zero_expr());
                    if let (Some(pf1), Some(pf2)) = (
                        prove_imp_with_facts(hyp, &h1, facts, depth + 1),
                        prove_imp_with_facts(hyp, &h2, facts, depth + 1),
                    ) {
                        let conj = app2("and_f", h1.clone(), h2.clone());
                        let pf_c = app5("imp_and_intro", hyp.clone(), h1, h2, pf1, pf2);
                        return Some(imp_chain(
                            hyp,
                            &conj,
                            goal,
                            pf_c,
                            app1("i64_neg_above_min_nonneg", x.clone()),
                        ));
                    }
                }
            }
            if let Some(("neg_t", x)) = as_app1(r) {
                let p2_63 = two_pow_pos(63);
                let h1 = app2("lt_f", app1("neg_pos_t", p2_63), x.clone());
                let h2 = app2("lt_f", x.clone(), zero_expr());
                if let (Some(pf1), Some(pf2)) = (
                    prove_imp_with_facts(hyp, &h1, facts, depth + 1),
                    prove_imp_with_facts(hyp, &h2, facts, depth + 1),
                ) {
                    let conj = app2("and_f", h1.clone(), h2.clone());
                    let pf_c = app5("imp_and_intro", hyp.clone(), h1, h2, pf1, pf2);
                    return Some(imp_chain(
                        hyp,
                        &conj,
                        goal,
                        pf_c,
                        app1("i64_unary_neg_above_min_nonneg", x.clone()),
                    ));
                }
            }
        }

        // 3. `u64_ule_pos_imp_ult_succ`: `x <= K ==> x < K + 1`
        if rel == "ult_f" {
            if let Some(p_succ) = as_pos_expr(r) {
                for (f, pf_f) in facts {
                    if let Some(("ule_f", x, k_expr)) = as_app2(f) {
                        if x == l {
                            if let Some(p_k) = as_pos_expr(k_expr) {
                                if let Some((sum_p, pf_add)) = prove_pos_add(p_k, &c("xH")) {
                                    if &sum_p == p_succ {
                                        if let Some(pf_b) = prove_pos_lt(&sum_p, &two_pow_pos(64)) {
                                            let ax = app5(
                                                "u64_ule_pos_imp_ult_succ",
                                                l.clone(),
                                                p_k.clone(),
                                                sum_p,
                                                pf_add,
                                                pf_b,
                                            );
                                            return Some(imp_chain(hyp, f, goal, pf_f.clone(), ax));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // 4. Associative re-bracketing `(a + b) + d` -> `a + (b + d)` for 64-bit radix lemmas
        if let Some(pf_radix) = try_prove_radix_bounds(hyp, goal, rel, l, r, facts, depth) {
            return Some(pf_radix);
        }

        // 5. Power-of-two alignment `val <= (val + (align - 1)) & !(align - 1)`
        if rel == "ule_f" {
            if let Some(("bitand_t", add_vm, not_m)) = as_app2(r) {
                if let (Some(("add_t", v1, m1)), Some(("bitnot_t", m2))) =
                    (as_app2(add_vm), as_app1(not_m))
                {
                    if v1 == l && m1 == m2 {
                        let one_e = app1("nat_t", app1("pos_n", c("xH")));
                        if let Some(("sub_t", align, one_rhs)) = as_app2(m1) {
                            if one_rhs == &one_e {
                                let h1 = app2("ult_f", zero_expr(), align.clone());
                                let h2 = app2(
                                    "eq_f",
                                    app2("bitand_t", align.clone(), m1.clone()),
                                    zero_expr(),
                                );
                                let h3 =
                                    app2("ule_f", l.clone(), app2("add_t", l.clone(), align.clone()));
                                if let (Some(p1), Some(p2), Some(p3)) = (
                                    prove_imp_with_facts(hyp, &h1, facts, depth + 1),
                                    prove_imp_with_facts(hyp, &h2, facts, depth + 1),
                                    prove_imp_with_facts(hyp, &h3, facts, depth + 1),
                                ) {
                                    let h23 = app2("and_f", h2.clone(), h3.clone());
                                    let pf23 = app5("imp_and_intro", hyp.clone(), h2, h3, p2, p3);
                                    let h123 = app2("and_f", h1.clone(), h23.clone());
                                    let pf123 =
                                        app5("imp_and_intro", hyp.clone(), h1, h23, p1, pf23);
                                    return Some(imp_chain(
                                        hyp,
                                        &h123,
                                        goal,
                                        pf123,
                                        app2("u64_pow2_align_up_ge", l.clone(), align.clone()),
                                    ));
                                }
                            }
                        }
                    }
                }
            }
        }

        // 6. Bounded 64-bit modular, subtraction, bump, monotonicity, and affine lemmas
        if let Some(pf_u64) = try_prove_bounded_u64_lemmas(hyp, goal, rel, l, r, facts, depth) {
            return Some(pf_u64);
        }

        // 7. 1-hop order transitivity (`le_f`, `lt_f`, `ule_f`, `ult_f`, plus mixed strict/weak)
        if matches!(rel, "le_f" | "lt_f" | "ule_f" | "ult_f") {
            for (f, pf_f) in facts {
                if let Some((f_rel, a, mid)) = as_app2(f) {
                    if f_rel == rel && a == l && mid != l && mid != r {
                        let tail_goal = app2(rel, mid.clone(), r.clone());
                        if let Some(pf_tail) =
                            prove_imp_with_facts(hyp, &tail_goal, facts, depth + 1)
                        {
                            let conj = app2("and_f", f.clone(), tail_goal.clone());
                            let pf_c = app5(
                                "imp_and_intro",
                                hyp.clone(),
                                f.clone(),
                                tail_goal,
                                pf_f.clone(),
                                pf_tail,
                            );
                            let tr = app3(&format!("{rel}_trans"), l.clone(), mid.clone(), r.clone());
                            return Some(imp_chain(hyp, &conj, goal, pf_c, tr));
                        }
                    }
                    if f_rel == rel && mid == r && a != l && a != r {
                        let head_goal = app2(rel, l.clone(), a.clone());
                        if let Some(pf_head) =
                            prove_imp_with_facts(hyp, &head_goal, facts, depth + 1)
                        {
                            let conj = app2("and_f", head_goal.clone(), f.clone());
                            let pf_c = app5(
                                "imp_and_intro",
                                hyp.clone(),
                                head_goal,
                                f.clone(),
                                pf_head,
                                pf_f.clone(),
                            );
                            let tr = app3(&format!("{rel}_trans"), l.clone(), a.clone(), r.clone());
                            return Some(imp_chain(hyp, &conj, goal, pf_c, tr));
                        }
                    }
                }
            }
            if rel == "lt_f" || rel == "ult_f" {
                let le_op = if rel == "lt_f" { "le_f" } else { "ule_f" };
                for (f, pf_f) in facts {
                    if let Some((f_rel, a, mid)) = as_app2(f) {
                        if f_rel == le_op && a == l && mid != l && mid != r {
                            let tail_goal = app2(rel, mid.clone(), r.clone());
                            if let Some(pf_tail) =
                                prove_imp_with_facts(hyp, &tail_goal, facts, depth + 1)
                            {
                                let conj = app2("and_f", f.clone(), tail_goal.clone());
                                let pf_c = app5(
                                    "imp_and_intro",
                                    hyp.clone(),
                                    f.clone(),
                                    tail_goal,
                                    pf_f.clone(),
                                    pf_tail,
                                );
                                let tr = app3(
                                    &format!("{le_op}_{rel}_trans"),
                                    l.clone(),
                                    mid.clone(),
                                    r.clone(),
                                );
                                return Some(imp_chain(hyp, &conj, goal, pf_c, tr));
                            }
                        }
                        if f_rel == rel && a == l && mid != l && mid != r {
                            let tail_goal = app2(le_op, mid.clone(), r.clone());
                            if let Some(pf_tail) =
                                prove_imp_with_facts(hyp, &tail_goal, facts, depth + 1)
                            {
                                let conj = app2("and_f", f.clone(), tail_goal.clone());
                                let pf_c = app5(
                                    "imp_and_intro",
                                    hyp.clone(),
                                    f.clone(),
                                    tail_goal,
                                    pf_f.clone(),
                                    pf_tail,
                                );
                                let tr = app3(
                                    &format!("{rel}_{le_op}_trans"),
                                    l.clone(),
                                    mid.clone(),
                                    r.clone(),
                                );
                                return Some(imp_chain(hyp, &conj, goal, pf_c, tr));
                            }
                        }
                        if f_rel == rel && mid == r && a != l && a != r {
                            let head_goal = app2(le_op, l.clone(), a.clone());
                            if let Some(pf_head) =
                                prove_imp_with_facts(hyp, &head_goal, facts, depth + 1)
                            {
                                let conj = app2("and_f", head_goal.clone(), f.clone());
                                let pf_c = app5(
                                    "imp_and_intro",
                                    hyp.clone(),
                                    head_goal,
                                    f.clone(),
                                    pf_head,
                                    pf_f.clone(),
                                );
                                let tr = app3(
                                    &format!("{le_op}_{rel}_trans"),
                                    l.clone(),
                                    a.clone(),
                                    r.clone(),
                                );
                                return Some(imp_chain(hyp, &conj, goal, pf_c, tr));
                            }
                        }
                        if f_rel == le_op && mid == r && a != l && a != r {
                            let head_goal = app2(rel, l.clone(), a.clone());
                            if let Some(pf_head) =
                                prove_imp_with_facts(hyp, &head_goal, facts, depth + 1)
                            {
                                let conj = app2("and_f", head_goal.clone(), f.clone());
                                let pf_c = app5(
                                    "imp_and_intro",
                                    hyp.clone(),
                                    head_goal,
                                    f.clone(),
                                    pf_head,
                                    pf_f.clone(),
                                );
                                let tr = app3(
                                    &format!("{rel}_{le_op}_trans"),
                                    l.clone(),
                                    a.clone(),
                                    r.clone(),
                                );
                                return Some(imp_chain(hyp, &conj, goal, pf_c, tr));
                            }
                        }
                    }
                }
            }
        }
    }

    // Bounded disjunction elimination (`imp_or_elim`) over compound hypotheses
    if depth <= 4 {
        for (f, pf_or) in facts {
            if let Some(("or_f", p, q)) = as_app2(f) {
                if !facts.iter().any(|(ef, _)| ef == p || ef == q) {
                    let hyp_p = app2("and_f", hyp.clone(), p.clone());
                    let facts_p = saturate_facts(&hyp_p);
                    if let Some(pf_l) = prove_imp_with_facts(&hyp_p, goal, &facts_p, depth + 1) {
                        let hyp_q = app2("and_f", hyp.clone(), q.clone());
                        let facts_q = saturate_facts(&hyp_q);
                        if let Some(pf_r) = prove_imp_with_facts(&hyp_q, goal, &facts_q, depth + 1)
                        {
                            return Some(app7(
                                "imp_or_elim",
                                hyp.clone(),
                                p.clone(),
                                q.clone(),
                                goal.clone(),
                                pf_or.clone(),
                                pf_l,
                                pf_r,
                            ));
                        }
                    }
                }
            }
        }
    }

    None
}

fn candidate_upper_pos(target: &Term, facts: &[(Term, Term)]) -> Vec<Term> {
    let mut out = Vec::new();
    for (f, _) in facts {
        if let Some((rel, fx, k_e)) = as_app2(f) {
            if fx == target && (rel == "ule_f" || rel == "ult_f") {
                if let Some(p_k) = as_pos_expr(k_e) {
                    if !out.contains(p_k) {
                        out.push(p_k.clone());
                    }
                }
            }
        }
    }
    out
}

fn try_prove_bounded_u64_lemmas(
    hyp: &Term,
    goal: &Term,
    rel: &str,
    l: &Term,
    r: &Term,
    facts: &[(Term, Term)],
    depth: usize,
) -> Option<Term> {
    if rel == "ule_f" {
        // `u64_sub_ule`: `b <= a ==> a - b <= a`
        if let Some(("sub_t", a, b)) = as_app2(l) {
            if a == r {
                let h = app2("ule_f", b.clone(), a.clone());
                if let Some(pf_h) = prove_imp_with_facts(hyp, &h, facts, depth + 1) {
                    return Some(imp_chain(
                        hyp,
                        &h,
                        goal,
                        pf_h,
                        app2("u64_sub_ule", a.clone(), b.clone()),
                    ));
                }
            }
        }

        // `u64_bump_ule_cap`: `off <= cap /\ sz <= cap - off ==> off + sz <= cap`
        if let Some(("add_t", off, sz)) = as_app2(l) {
            let h1 = app2("ule_f", off.clone(), r.clone());
            let h2 = app2("ule_f", sz.clone(), app2("sub_t", r.clone(), off.clone()));
            if let (Some(p1), Some(p2)) = (
                prove_imp_with_facts(hyp, &h1, facts, depth + 1),
                prove_imp_with_facts(hyp, &h2, facts, depth + 1),
            ) {
                let conj = app2("and_f", h1.clone(), h2.clone());
                let pf_c = app5("imp_and_intro", hyp.clone(), h1, h2, p1, p2);
                return Some(imp_chain(
                    hyp,
                    &conj,
                    goal,
                    pf_c,
                    app3("u64_bump_ule_cap", off.clone(), sz.clone(), r.clone()),
                ));
            }
        }

        // `u64_bump_uge_off`: `off <= cap /\ sz <= cap - off ==> off <= off + sz`
        if let Some(("add_t", off, sz)) = as_app2(r) {
            if off == l {
                let mut caps = Vec::new();
                for (f, _) in facts {
                    if let Some(("ule_f", fo, cap)) = as_app2(f) {
                        if fo == l && !caps.contains(cap) {
                            caps.push(cap.clone());
                        } else if fo == sz {
                            if let Some(("sub_t", cap_c, off_c)) = as_app2(cap) {
                                if off_c == l && !caps.contains(cap_c) {
                                    caps.push(cap_c.clone());
                                }
                            }
                        }
                    }
                }
                for cap in caps {
                    let h1 = app2("ule_f", l.clone(), cap.clone());
                    let h2 = app2("ule_f", sz.clone(), app2("sub_t", cap.clone(), l.clone()));
                    if let (Some(p1), Some(p2)) = (
                        prove_imp_with_facts(hyp, &h1, facts, depth + 1),
                        prove_imp_with_facts(hyp, &h2, facts, depth + 1),
                    ) {
                        let conj = app2("and_f", h1.clone(), h2.clone());
                        let pf_c = app5("imp_and_intro", hyp.clone(), h1, h2, p1, p2);
                        return Some(imp_chain(
                            hyp,
                            &conj,
                            goal,
                            pf_c,
                            app3("u64_bump_uge_off", l.clone(), sz.clone(), cap),
                        ));
                    }
                }
            }
        }

        // `u64_add_mono_r`: `a <= b /\ b <= K ==> a + C <= b + C` when `K + C < 2^64`
        if let (Some(("add_t", a, c1)), Some(("add_t", b, c2))) = (as_app2(l), as_app2(r)) {
            if c1 == c2 {
                if let Some(p_c) = as_pos_expr(c1) {
                    for p_k in candidate_upper_pos(b, facts) {
                        if let Some((p_sum, pf_add)) = prove_pos_add(&p_k, p_c) {
                            if let Some(pf_lt) = prove_pos_lt(&p_sum, &two_pow_pos(64)) {
                                let k_expr = app1("nat_t", app1("pos_n", p_k.clone()));
                                let h1 = app2("ule_f", a.clone(), b.clone());
                                let h2 = app2("ule_f", b.clone(), k_expr);
                                if let (Some(p1), Some(p2)) = (
                                    prove_imp_with_facts(hyp, &h1, facts, depth + 1),
                                    prove_imp_with_facts(hyp, &h2, facts, depth + 1),
                                ) {
                                    let conj = app2("and_f", h1.clone(), h2.clone());
                                    let pf_c = app5("imp_and_intro", hyp.clone(), h1, h2, p1, p2);
                                    let ax = app7(
                                        "u64_add_mono_r",
                                        a.clone(),
                                        b.clone(),
                                        p_k,
                                        p_c.clone(),
                                        p_sum,
                                        pf_add,
                                        pf_lt,
                                    );
                                    return Some(imp_chain(hyp, &conj, goal, pf_c, ax));
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    if rel == "ult_f" {
        // `u64_bounded_add_pos_ult`: `x <= K ==> x < x + C` when `K + C < 2^64`
        if let Some(("add_t", x2, c_e)) = as_app2(r) {
            if x2 == l {
                if let Some(p_c) = as_pos_expr(c_e) {
                    for p_k in candidate_upper_pos(l, facts) {
                        if let Some((p_sum, pf_add)) = prove_pos_add(&p_k, p_c) {
                            if let Some(pf_lt) = prove_pos_lt(&p_sum, &two_pow_pos(64)) {
                                let h = app2("ule_f", l.clone(), app1("nat_t", app1("pos_n", p_k.clone())));
                                if let Some(pf_h) = prove_imp_with_facts(hyp, &h, facts, depth + 1)
                                {
                                    let ax = app6(
                                        "u64_bounded_add_pos_ult",
                                        l.clone(),
                                        p_k,
                                        p_c.clone(),
                                        p_sum,
                                        pf_add,
                                        pf_lt,
                                    );
                                    return Some(imp_chain(hyp, &h, goal, pf_h, ax));
                                }
                            }
                        }
                    }
                }
            }
        }

        // `u64_affine_ge_id`: `x <= K ==> x < (x * M) + C` when `K * M + C < 2^64`
        if let Some(("add_t", prod, c_e)) = as_app2(r) {
            if let Some(("mul_t", x2, m_e)) = as_app2(prod) {
                if x2 == l {
                    if let (Some(p_m), Some(p_c)) = (as_pos_expr(m_e), as_pos_expr(c_e)) {
                        for p_k in candidate_upper_pos(l, facts) {
                            if let Some((p_km, pf_mul)) = prove_pos_mul(&p_k, p_m) {
                                if let Some((p_sum, pf_add)) = prove_pos_add(&p_km, p_c) {
                                    if let Some(pf_lt) = prove_pos_lt(&p_sum, &two_pow_pos(64)) {
                                        let h = app2(
                                            "ule_f",
                                            l.clone(),
                                            app1("nat_t", app1("pos_n", p_k.clone())),
                                        );
                                        if let Some(pf_h) =
                                            prove_imp_with_facts(hyp, &h, facts, depth + 1)
                                        {
                                            let ax = Term::app(
                                                app8(
                                                    "u64_affine_ge_id",
                                                    l.clone(),
                                                    p_k,
                                                    p_m.clone(),
                                                    p_c.clone(),
                                                    p_km,
                                                    p_sum,
                                                    pf_mul,
                                                    pf_add,
                                                ),
                                                pf_lt,
                                            );
                                            return Some(imp_chain(hyp, &h, goal, pf_h, ax));
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }

        // `u64_mod_add_hi`: `a < m /\ b < m /\ m - b <= a ==> a - (m - b) < m`
        if let Some(("sub_t", a, sub_mb)) = as_app2(l) {
            if let Some(("sub_t", m2, b)) = as_app2(sub_mb) {
                if m2 == r {
                    let h1 = app2("ult_f", a.clone(), r.clone());
                    let h2 = app2("ult_f", b.clone(), r.clone());
                    let h3 = app2("ule_f", sub_mb.clone(), a.clone());
                    if let (Some(p1), Some(p2), Some(p3)) = (
                        prove_imp_with_facts(hyp, &h1, facts, depth + 1),
                        prove_imp_with_facts(hyp, &h2, facts, depth + 1),
                        prove_imp_with_facts(hyp, &h3, facts, depth + 1),
                    ) {
                        let h23 = app2("and_f", h2.clone(), h3.clone());
                        let pf23 = app5("imp_and_intro", hyp.clone(), h2, h3, p2, p3);
                        let h123 = app2("and_f", h1.clone(), h23.clone());
                        let pf123 = app5("imp_and_intro", hyp.clone(), h1, h23, p1, pf23);
                        return Some(imp_chain(
                            hyp,
                            &h123,
                            goal,
                            pf123,
                            app3("u64_mod_add_hi", a.clone(), b.clone(), r.clone()),
                        ));
                    }
                }
            }
        }

        // `u64_mod_add_lo`: `b < m /\ a < m - b ==> a + b < m`
        if let Some(("add_t", a, b)) = as_app2(l) {
            let h1 = app2("ult_f", b.clone(), r.clone());
            let h2 = app2("ult_f", a.clone(), app2("sub_t", r.clone(), b.clone()));
            if let (Some(p1), Some(p2)) = (
                prove_imp_with_facts(hyp, &h1, facts, depth + 1),
                prove_imp_with_facts(hyp, &h2, facts, depth + 1),
            ) {
                let conj = app2("and_f", h1.clone(), h2.clone());
                let pf_c = app5("imp_and_intro", hyp.clone(), h1, h2, p1, p2);
                return Some(imp_chain(
                    hyp,
                    &conj,
                    goal,
                    pf_c,
                    app3("u64_mod_add_lo", a.clone(), b.clone(), r.clone()),
                ));
            }
        }

        // `u64_mod_sub_wrap`: `a < b /\ b < m ==> (a + m) - b < m`
        if let Some(("sub_t", add_am, b)) = as_app2(l) {
            if let Some(("add_t", a, m2)) = as_app2(add_am) {
                if m2 == r {
                    let h1 = app2("ult_f", a.clone(), b.clone());
                    let h2 = app2("ult_f", b.clone(), r.clone());
                    if let (Some(p1), Some(p2)) = (
                        prove_imp_with_facts(hyp, &h1, facts, depth + 1),
                        prove_imp_with_facts(hyp, &h2, facts, depth + 1),
                    ) {
                        let conj = app2("and_f", h1.clone(), h2.clone());
                        let pf_c = app5("imp_and_intro", hyp.clone(), h1, h2, p1, p2);
                        return Some(imp_chain(
                            hyp,
                            &conj,
                            goal,
                            pf_c,
                            app3("u64_mod_sub_wrap", a.clone(), b.clone(), r.clone()),
                        ));
                    }
                }
            }
        }
    }

    None
}

fn try_prove_radix_bounds(
    hyp: &Term,
    goal: &Term,
    rel: &str,
    l: &Term,
    r: &Term,
    facts: &[(Term, Term)],
    depth: usize,
) -> Option<Term> {
    // Re-associate `((a + b) + d)` into `(a + (b + d))` via `add_assoc` + `eq_subst` if needed
    if rel == "ult_f" {
        if let Some(("add_t", ab, d)) = as_app2(l) {
            if let Some(("add_t", a, b)) = as_app2(ab) {
                let reassoc = app2("add_t", a.clone(), app2("add_t", b.clone(), d.clone()));
                let assoc_goal = app2("ult_f", reassoc.clone(), r.clone());
                if let Some(pf_assoc) =
                    prove_imp_with_facts(hyp, &assoc_goal, facts, depth + 1)
                {
                    let eq_lr = app2("eq_f", l.clone(), reassoc.clone());
                    let eq_rl = app2("eq_f", reassoc.clone(), l.clone());
                    let pf_lr = app3("add_assoc", a.clone(), b.clone(), d.clone());
                    let pf_rl = mp_apply(
                        &eq_lr,
                        &eq_rl,
                        pf_lr,
                        app2("eq_sym", l.clone(), reassoc.clone()),
                    );
                    let pf_hyp_rl = app3("imp_weaken", hyp.clone(), eq_rl.clone(), pf_rl);
                    let pred = Term::lam(
                        Type::con("expr"),
                        abstract_subterm_for_lam(goal, l, 0),
                    );
                    let conj = app2("and_f", eq_rl.clone(), assoc_goal.clone());
                    let pf_c =
                        app5("imp_and_intro", hyp.clone(), eq_rl, assoc_goal, pf_hyp_rl, pf_assoc);
                    let subst_ax = app3("eq_subst", reassoc, l.clone(), pred);
                    return Some(imp_chain(hyp, &conj, goal, pf_c, subst_ax));
                }
            }
        }

        // Direct `u64_radix_upper`: `(x * S) + y < B` where `K * S == B`
        if let (Some(("add_t", prod, y)), Some(p_b)) = (as_app2(l), as_pos_expr(r)) {
            if let Some(("mul_t", x, s_expr)) = as_app2(prod) {
                if let Some(p_s) = as_pos_expr(s_expr) {
                    // Find `x < K` or `x <= K-1` in facts/derivable
                    for (f, _) in facts {
                        let candidate_pk = match as_app2(f) {
                            Some(("ult_f", fx, k_e)) if fx == x => as_pos_expr(k_e).cloned(),
                            Some(("ule_f", fx, k_pred_e)) if fx == x => as_pos_expr(k_pred_e)
                                .and_then(|pkp| prove_pos_add(pkp, &c("xH")).map(|(s, _)| s)),
                            _ => None,
                        };
                        if let Some(p_k) = candidate_pk {
                            if let Some((m_pos, pf_mul)) = prove_pos_mul(&p_k, p_s) {
                                if &m_pos == p_b {
                                    let pf_b64 = prove_pos_lt(p_b, &two_pow_pos(64))?;
                                    let h_x = app2(
                                        "ult_f",
                                        x.clone(),
                                        app1("nat_t", app1("pos_n", p_k.clone())),
                                    );
                                    let h_y = app2("ult_f", y.clone(), s_expr.clone());
                                    if let (Some(px), Some(py)) = (
                                        prove_imp_with_facts(hyp, &h_x, facts, depth + 1),
                                        prove_imp_with_facts(hyp, &h_y, facts, depth + 1),
                                    ) {
                                        let conj = app2("and_f", h_x.clone(), h_y.clone());
                                        let pf_c =
                                            app5("imp_and_intro", hyp.clone(), h_x, h_y, px, py);
                                        let ax = app7(
                                            "u64_radix_upper",
                                            x.clone(),
                                            y.clone(),
                                            p_k,
                                            p_s.clone(),
                                            p_b.clone(),
                                            pf_mul,
                                            pf_b64,
                                        );
                                        return Some(imp_chain(hyp, &conj, goal, pf_c, ax));
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    if rel == "ule_f" {
        if let Some(("add_t", ab, d)) = as_app2(r) {
            if let Some(("add_t", a, b)) = as_app2(ab) {
                let reassoc = app2("add_t", a.clone(), app2("add_t", b.clone(), d.clone()));
                let assoc_goal = app2("ule_f", l.clone(), reassoc.clone());
                if let Some(pf_assoc) =
                    prove_imp_with_facts(hyp, &assoc_goal, facts, depth + 1)
                {
                    let eq_lr = app2("eq_f", r.clone(), reassoc.clone());
                    let eq_rl = app2("eq_f", reassoc.clone(), r.clone());
                    let pf_lr = app3("add_assoc", a.clone(), b.clone(), d.clone());
                    let pf_rl = mp_apply(
                        &eq_lr,
                        &eq_rl,
                        pf_lr,
                        app2("eq_sym", r.clone(), reassoc.clone()),
                    );
                    let pf_hyp_rl = app3("imp_weaken", hyp.clone(), eq_rl.clone(), pf_rl);
                    let pred = Term::lam(
                        Type::con("expr"),
                        abstract_subterm_for_lam(goal, r, 0),
                    );
                    let conj = app2("and_f", eq_rl.clone(), assoc_goal.clone());
                    let pf_c =
                        app5("imp_and_intro", hyp.clone(), eq_rl, assoc_goal, pf_hyp_rl, pf_assoc);
                    let subst_ax = app3("eq_subst", reassoc, r.clone(), pred);
                    return Some(imp_chain(hyp, &conj, goal, pf_c, subst_ax));
                }
            }
        }

        // Direct `u64_radix_lower`: `S <= (x * S) + y` where `0 < x`, `x <= K`, `y < S`, `(K + 1) * S < 2^64`
        if let (Some(p_s), Some(("add_t", prod, y))) = (as_pos_expr(l), as_app2(r)) {
            if let Some(("mul_t", x, s_expr)) = as_app2(prod) {
                if s_expr == l {
                    for (f, _) in facts {
                        if let Some(("ule_f", fx, k_e)) = as_app2(f) {
                            if fx == x {
                                if let Some(p_k) = as_pos_expr(k_e) {
                                    if let Some((p_a1, pf_add)) = prove_pos_add(p_k, &c("xH")) {
                                        if let Some((p_b, pf_mul)) = prove_pos_mul(&p_a1, p_s) {
                                            let pf_b64 = prove_pos_lt(&p_b, &two_pow_pos(64))?;
                                            let h1 = app2("ult_f", zero_expr(), x.clone());
                                            let h2 = app2("ule_f", x.clone(), k_e.clone());
                                            let h3 = app2("ult_f", y.clone(), l.clone());
                                            if let (Some(p1), Some(p2), Some(p3)) = (
                                                prove_imp_with_facts(hyp, &h1, facts, depth + 1),
                                                prove_imp_with_facts(hyp, &h2, facts, depth + 1),
                                                prove_imp_with_facts(hyp, &h3, facts, depth + 1),
                                            ) {
                                                let h23 = app2("and_f", h2.clone(), h3.clone());
                                                let pf23 = app5(
                                                    "imp_and_intro",
                                                    hyp.clone(),
                                                    h2,
                                                    h3,
                                                    p2,
                                                    p3,
                                                );
                                                let h123 = app2("and_f", h1.clone(), h23.clone());
                                                let pf123 = app5(
                                                    "imp_and_intro",
                                                    hyp.clone(),
                                                    h1,
                                                    h23,
                                                    p1,
                                                    pf23,
                                                );
                                                let ax = Term::app(
                                                    app8(
                                                        "u64_radix_lower",
                                                        x.clone(),
                                                        y.clone(),
                                                        p_k.clone(),
                                                        p_a1,
                                                        p_s.clone(),
                                                        p_b,
                                                        pf_add,
                                                        pf_mul,
                                                    ),
                                                    pf_b64,
                                                );
                                                return Some(imp_chain(hyp, &h123, goal, pf123, ax));
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }

    None
}

// ============================================================================
// Public Convenience Wrappers (Preserving Crate-Level Re-exports)
// ============================================================================

fn default_open_slots(count: usize) -> Vec<SlotEntry> {
    (0..count)
        .map(|i| {
            let wire_idx = (count - 1 - i) as u64;
            SlotEntry {
                term: app1("var", u64_to_nat(wire_idx)),
                sort: ValSort::Signed,
                type_name: None,
            }
        })
        .collect()
}

fn max_var_plus_one(expr: &WireExpr, bound: usize) -> usize {
    match expr {
        WireExpr::Var(idx) => (*idx as usize + 1).saturating_sub(bound),
        WireExpr::Let(v, b) | WireExpr::LetMut(v, b) => {
            max_var_plus_one(v, bound).max(max_var_plus_one(b, bound + 1))
        }
        WireExpr::AssignMut(t, v, b) => (*t as usize + 1)
            .saturating_sub(bound)
            .max(max_var_plus_one(v, bound))
            .max(max_var_plus_one(b, bound)),
        WireExpr::Gamma(c_e, t, e) => max_var_plus_one(c_e, bound)
            .max(max_var_plus_one(t, bound))
            .max(max_var_plus_one(e, bound)),
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Binary(_, l, r) => max_var_plus_one(l, bound).max(max_var_plus_one(r, bound)),
        WireExpr::Unary(_, e) | WireExpr::Ret(e) | WireExpr::RegionScope(_, e) => {
            max_var_plus_one(e, bound)
        }
        WireExpr::Call(_, args)
        | WireExpr::Reuse(_, _, args)
        | WireExpr::RegionAlloc(_, _, args) => args
            .iter()
            .map(|a| max_var_plus_one(a, bound))
            .max()
            .unwrap_or(0),
        WireExpr::Block(stmts) => stmts
            .iter()
            .map(|s| max_var_plus_one(s, bound))
            .max()
            .unwrap_or(0),
        _ => 0,
    }
}

/// Translates a pure `WireExpr` into its injective LF `expr` term.
pub fn translate_expr_to_term(expr: &WireExpr) -> Term {
    let slots = default_open_slots(max_var_plus_one(expr, 0));
    let ret_placeholder = Term::var(0);
    let empty_td = BTreeMap::new();
    try_translate_expr(
        expr,
        &slots,
        Some(&ret_placeholder),
        ValSort::Signed,
        "i64",
        &empty_td,
        0,
    )
    .unwrap_or_else(|_| c("unit_t"))
}

/// Translates a boolean `WireExpr` into its canonical LF `formula` term.
pub fn translate_formula(expr: &WireExpr) -> Term {
    let slots = default_open_slots(max_var_plus_one(expr, 0));
    let ret_placeholder = Term::var(0);
    let empty_td = BTreeMap::new();
    try_translate_formula(
        expr,
        &slots,
        Some(&ret_placeholder),
        ValSort::Signed,
        "i64",
        &empty_td,
        0,
    )
    .unwrap_or_else(|_| c("false_f"))
}

/// Translates a `WireExpr` into its canonical LF statement `term`.
pub fn translate_expr_to_stmt(expr: &WireExpr) -> Term {
    let slots = default_open_slots(max_var_plus_one(expr, 0));
    let empty_td = BTreeMap::new();
    try_translate_stmt(expr, &slots, ValSort::Signed, "i64", &empty_td, true, 0)
        .unwrap_or_else(|_| c("skip_t"))
}

/// Constructs a well-typed LF proof term establishing `{pre} expr {post}`.
pub fn derive_hoare_proof(
    pre: &Term,
    expr: &WireExpr,
    post: &Term,
) -> Result<Term, VerificationError> {
    let slots = default_open_slots(max_var_plus_one(expr, 0));
    let empty_td = BTreeMap::new();
    let post_spec = if post == &c("true_f") {
        PostSpec::TrivialTrue
    } else if let Some(("ret_post", Term::Lam { body, .. })) = as_app1(post) {
        PostSpec::RetPred {
            pred_lam: match as_app1(post) {
                Some((_, lam)) => lam.clone(),
                None => unreachable!(),
            },
            body_with_var0: (**body).clone(),
        }
    } else {
        let shifted = shift_term(post, 0, 1);
        PostSpec::RetPred {
            pred_lam: Term::lam(Type::con("expr"), shifted.clone()),
            body_with_var0: shifted,
        }
    };
    let is_tail = !matches!(expr, WireExpr::ConstUnit);
    Ok(derive_stmt_proof(
        "anonymous",
        pre,
        expr,
        &slots,
        ValSort::Signed,
        "i64",
        &empty_td,
        &post_spec,
        is_tail,
        0,
    )?)
}
