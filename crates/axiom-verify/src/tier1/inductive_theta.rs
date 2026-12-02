#![forbid(unsafe_code)]

//! AXIOM v3.0 Pillar 1A: `O(1)` Inductive Hoare `Theta` Loop Invariant Verifier.
//!
//! Lifts the bounded `THETA_UNROLL_BOUND = 32` ceiling so open-world engine loops
//! over arbitrary runtime counts `N` (`10,000,000+` vertices/entities) prove in
//! `O(1)` Z3 time (`< 100 ms`, zero loop unrolling) using exact finite machine sorts
//! (`BitVec(8..64)`, `SignedBitVec(8..64)`, `Float32`, `Float64` — NEVER unbounded `Int`).

use super::counterexample::format_expr_to_string;
use super::smt::{SmtModel, SmtVerdict, Z3ProcessDriver};
use super::vcgen::{
    collect_formula_uf_decls, emit_smtlib2_query, infer_term_sort, parse_axiom_type_sort,
    serialize_formula, DijkstraWpEngine, SmtLogic, SmtSort, SymFormula, SymTerm, VcError,
    VerificationCondition,
};
use crate::error::{
    VerificationError, ERR_BUFFER_OUT_OF_BOUNDS, ERR_FLOAT_NAN_OR_INF,
    ERR_LOOP_INVARIANT_VIOLATION, ERR_NON_TERMINATING_PURE_FN, ERR_POSTCONDITION_VIOLATION,
    ERR_VACUOUS_PRECONDITION,
};
use axiom_codec::wire::ast::{WireExpr, WireFunc};
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::time::Instant;

/// Single loop-carried state variable in an inductive `Theta` region.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InductiveStateVar {
    pub name: String,
    pub ty: String,
    pub init: WireExpr,
    pub step: WireExpr,
}

impl InductiveStateVar {
    pub fn new(
        name: impl Into<String>,
        ty: impl Into<String>,
        init: WireExpr,
        step: WireExpr,
    ) -> Self {
        Self {
            name: name.into(),
            ty: ty.into(),
            init,
            step,
        }
    }
}

/// Complete specification for an `O(1)` inductive Hoare `Theta` loop proof.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InductiveLoopSpec {
    pub name: String,
    pub params: Vec<(String, String)>,
    pub state_vars: Vec<InductiveStateVar>,
    pub preconditions: Vec<WireExpr>,
    pub cond: WireExpr,
    pub invariants: Vec<WireExpr>,
    pub ranking_measure: Option<WireExpr>,
    pub postconditions: Vec<WireExpr>,
}

/// Structured verification report for an `O(1)` inductive `Theta` loop obligation suite.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InductiveLoopReport {
    pub is_verified: bool,
    pub synthesized_invariants: Vec<WireExpr>,
    pub non_vacuity_sat: bool,
    pub initiation_unsat: bool,
    pub consecution_unsat: bool,
    pub termination_unsat: bool,
    pub postcondition_unsat: bool,
    pub failed_obligation: Option<String>,
    pub counterexample: Option<SmtModel>,
    pub elapsed_us: u64,
}

impl InductiveLoopReport {
    /// Returns the standardized AXIOM diagnostic code (`ERR_*`) if an obligation failed.
    pub fn error_code(&self) -> Option<&'static str> {
        let failed = self.failed_obligation.as_deref()?;
        if failed.contains(ERR_VACUOUS_PRECONDITION) {
            Some(ERR_VACUOUS_PRECONDITION)
        } else if failed.contains(ERR_BUFFER_OUT_OF_BOUNDS) {
            Some(ERR_BUFFER_OUT_OF_BOUNDS)
        } else if failed.contains(ERR_FLOAT_NAN_OR_INF) {
            Some(ERR_FLOAT_NAN_OR_INF)
        } else if failed.contains(ERR_LOOP_INVARIANT_VIOLATION) {
            Some(ERR_LOOP_INVARIANT_VIOLATION)
        } else if failed.contains(ERR_NON_TERMINATING_PURE_FN) {
            Some(ERR_NON_TERMINATING_PURE_FN)
        } else if failed.contains(ERR_POSTCONDITION_VIOLATION) {
            Some(ERR_POSTCONDITION_VIOLATION)
        } else {
            None
        }
    }

    /// Converts a failed `InductiveLoopReport` into its typed `VerificationError`.
    pub fn to_verification_error(&self, loop_name: &str) -> Option<VerificationError> {
        if self.is_verified {
            return None;
        }
        let failed = self
            .failed_obligation
            .clone()
            .unwrap_or_else(|| "unknown_obligation".into());
        let cex_json = self
            .counterexample
            .as_ref()
            .and_then(|m| serde_json::to_value(&m.assignments).ok())
            .unwrap_or(serde_json::Value::Null);

        match self.error_code() {
            Some(ERR_VACUOUS_PRECONDITION) => Some(VerificationError::VacuousPrecondition {
                function_name: loop_name.to_string(),
                reason: failed,
            }),
            Some(ERR_BUFFER_OUT_OF_BOUNDS) => Some(VerificationError::BufferOutOfBounds {
                function_name: loop_name.to_string(),
                violated_clause: failed,
                counterexample_model: cex_json,
            }),
            Some(ERR_FLOAT_NAN_OR_INF) => Some(VerificationError::FloatNanOrInf {
                function_name: loop_name.to_string(),
                violated_clause: failed,
                counterexample_model: cex_json,
            }),
            Some(ERR_LOOP_INVARIANT_VIOLATION) => Some(VerificationError::LoopInvariantViolation {
                function_name: loop_name.to_string(),
                invariant_clause: failed.clone(),
                message: format!(
                    "Inductive Theta invariant failed in '{loop_name}': {failed} (model: {cex_json})"
                ),
            }),
            Some(ERR_NON_TERMINATING_PURE_FN) => Some(VerificationError::NonTerminatingPureFn {
                function_name: loop_name.to_string(),
                call_site: format!("{loop_name}::theta"),
                ranking_metric: "ranking_measure".into(),
                counterexample_inputs: Some(cex_json),
                message: format!("Inductive Theta termination failed in '{loop_name}': {failed}"),
                actionable_guidance:
                    "Ensure loop step strictly decreases the 64-bit ranking measure without unsigned wraparound"
                        .into(),
            }),
            _ => Some(VerificationError::PostconditionViolation {
                function_name: loop_name.to_string(),
                violated_clause_index: 0,
                violated_clause: failed,
                counterexample_model: cex_json,
            }),
        }
    }

    /// Consumes the report, returning `Ok(self)` if verified or `Err(VerificationError)` if refuted.
    pub fn into_result(self, loop_name: &str) -> Result<Self, VerificationError> {
        if let Some(err) = self.to_verification_error(loop_name) {
            Err(err)
        } else {
            Ok(self)
        }
    }
}

/// Maps an AXIOM type string to an exact finite machine `SmtSort` (NEVER `SmtSort::Int`).
pub(crate) fn exact_machine_sort_for_type(ty: &str) -> SmtSort {
    let base = ty.split('@').next().unwrap_or(ty).trim();
    let (sort, _) = parse_axiom_type_sort(base, true);
    match sort {
        SmtSort::Int => SmtSort::SignedBitVec(64),
        other => other,
    }
}

pub(crate) fn fp_is_finite_sym_formula(term: SymTerm) -> SymFormula {
    let is_nan = SymFormula::Eq(
        SymTerm::FuncApp("__fp_is_nan".into(), vec![term.clone()], SmtSort::Bool),
        SymTerm::ConstBool(true),
    );
    let is_inf = SymFormula::Eq(
        SymTerm::FuncApp("__fp_is_infinite".into(), vec![term], SmtSort::Bool),
        SymTerm::ConstBool(true),
    );
    SymFormula::Not(Box::new(is_nan)).and(SymFormula::Not(Box::new(is_inf)))
}

/// Replaces any residual `SymTerm::ConstInt` with exact finite bitvector constants so
/// generated SMT-LIB2 obligations never reference unbounded mathematical `Int`.
pub(crate) fn enforce_finite_machine_term(t: &SymTerm, hint: Option<SmtSort>) -> SymTerm {
    let inferred = infer_term_sort(t).or(hint);
    match t {
        SymTerm::ConstInt(n) => match inferred {
            Some(SmtSort::BitVec(w)) => SymTerm::ConstBv(mask_bv(*n as u64, w), w),
            Some(SmtSort::SignedBitVec(w)) => SymTerm::SignedConstBv(mask_bv(*n as u64, w), w),
            Some(SmtSort::Float32) => {
                let bits = (*n as f32).to_bits();
                SymTerm::FuncApp(format!("__fp32_const:{bits:08x}"), Vec::new(), SmtSort::Float32)
            }
            Some(SmtSort::Float64) => {
                let bits = (*n as f64).to_bits();
                SymTerm::FuncApp(format!("__fp64_const:{bits:016x}"), Vec::new(), SmtSort::Float64)
            }
            _ => SymTerm::SignedConstBv(*n as u64, 64),
        },
        SymTerm::Var(name, SmtSort::Int) => {
            SymTerm::Var(name.clone(), SmtSort::SignedBitVec(64))
        }
        SymTerm::Add(l, r) => {
            let sub = infer_term_sort(l).or_else(|| infer_term_sort(r)).or(inferred);
            SymTerm::Add(
                Box::new(enforce_finite_machine_term(l, sub)),
                Box::new(enforce_finite_machine_term(r, sub)),
            )
        }
        SymTerm::Sub(l, r) => {
            let sub = infer_term_sort(l).or_else(|| infer_term_sort(r)).or(inferred);
            SymTerm::Sub(
                Box::new(enforce_finite_machine_term(l, sub)),
                Box::new(enforce_finite_machine_term(r, sub)),
            )
        }
        SymTerm::Mul(l, r) => {
            let sub = infer_term_sort(l).or_else(|| infer_term_sort(r)).or(inferred);
            SymTerm::Mul(
                Box::new(enforce_finite_machine_term(l, sub)),
                Box::new(enforce_finite_machine_term(r, sub)),
            )
        }
        SymTerm::Div(l, r) => {
            let sub = infer_term_sort(l).or_else(|| infer_term_sort(r)).or(inferred);
            SymTerm::Div(
                Box::new(enforce_finite_machine_term(l, sub)),
                Box::new(enforce_finite_machine_term(r, sub)),
            )
        }
        SymTerm::Mod(l, r) => {
            let sub = infer_term_sort(l).or_else(|| infer_term_sort(r)).or(inferred);
            SymTerm::Mod(
                Box::new(enforce_finite_machine_term(l, sub)),
                Box::new(enforce_finite_machine_term(r, sub)),
            )
        }
        SymTerm::BitAnd(l, r) => {
            let sub = infer_term_sort(l).or_else(|| infer_term_sort(r)).or(inferred);
            SymTerm::BitAnd(
                Box::new(enforce_finite_machine_term(l, sub)),
                Box::new(enforce_finite_machine_term(r, sub)),
            )
        }
        SymTerm::BitOr(l, r) => {
            let sub = infer_term_sort(l).or_else(|| infer_term_sort(r)).or(inferred);
            SymTerm::BitOr(
                Box::new(enforce_finite_machine_term(l, sub)),
                Box::new(enforce_finite_machine_term(r, sub)),
            )
        }
        SymTerm::BitXor(l, r) => {
            let sub = infer_term_sort(l).or_else(|| infer_term_sort(r)).or(inferred);
            SymTerm::BitXor(
                Box::new(enforce_finite_machine_term(l, sub)),
                Box::new(enforce_finite_machine_term(r, sub)),
            )
        }
        SymTerm::Shl(l, r) => {
            let sub = infer_term_sort(l).or_else(|| infer_term_sort(r)).or(inferred);
            SymTerm::Shl(
                Box::new(enforce_finite_machine_term(l, sub)),
                Box::new(enforce_finite_machine_term(r, sub)),
            )
        }
        SymTerm::Shr(l, r) => {
            let sub = infer_term_sort(l).or_else(|| infer_term_sort(r)).or(inferred);
            SymTerm::Shr(
                Box::new(enforce_finite_machine_term(l, sub)),
                Box::new(enforce_finite_machine_term(r, sub)),
            )
        }
        SymTerm::Neg(e) => {
            if let SymTerm::ConstInt(n) = e.as_ref() {
                let neg_i128 = 0i128.wrapping_sub(*n as i128);
                let neg_u64 = neg_i128 as u64;
                match inferred {
                    Some(SmtSort::BitVec(w)) => return SymTerm::ConstBv(mask_bv(neg_u64, w), w),
                    Some(SmtSort::SignedBitVec(w)) => {
                        return SymTerm::SignedConstBv(mask_bv(neg_u64, w), w)
                    }
                    Some(SmtSort::Float32) => {
                        let bits = (neg_i128 as f32).to_bits();
                        return SymTerm::FuncApp(
                            format!("__fp32_const:{bits:08x}"),
                            Vec::new(),
                            SmtSort::Float32,
                        );
                    }
                    Some(SmtSort::Float64) => {
                        let bits = (neg_i128 as f64).to_bits();
                        return SymTerm::FuncApp(
                            format!("__fp64_const:{bits:016x}"),
                            Vec::new(),
                            SmtSort::Float64,
                        );
                    }
                    _ => return SymTerm::SignedConstBv(neg_u64, 64),
                }
            }
            SymTerm::Neg(Box::new(enforce_finite_machine_term(e, inferred)))
        }
        SymTerm::BitNot(e) => SymTerm::BitNot(Box::new(enforce_finite_machine_term(e, inferred))),
        SymTerm::Ite(c, t1, t2) => {
            let sub = infer_term_sort(t1).or_else(|| infer_term_sort(t2)).or(inferred);
            SymTerm::Ite(
                Box::new(enforce_finite_machine_formula(c)),
                Box::new(enforce_finite_machine_term(t1, sub)),
                Box::new(enforce_finite_machine_term(t2, sub)),
            )
        }
        SymTerm::FuncApp(name, args, ret_sort) => {
            let clean_ret = if *ret_sort == SmtSort::Int {
                SmtSort::SignedBitVec(64)
            } else {
                *ret_sort
            };
            let clean_args = args
                .iter()
                .map(|a| enforce_finite_machine_term(a, None))
                .collect();
            SymTerm::FuncApp(name.clone(), clean_args, clean_ret)
        }
        other => other.clone(),
    }
}

pub(crate) fn enforce_finite_machine_formula(f: &SymFormula) -> SymFormula {
    match f {
        SymFormula::True => SymFormula::True,
        SymFormula::False => SymFormula::False,
        SymFormula::Eq(l, r) => {
            let sub = infer_term_sort(l).or_else(|| infer_term_sort(r));
            SymFormula::Eq(
                enforce_finite_machine_term(l, sub),
                enforce_finite_machine_term(r, sub),
            )
        }
        SymFormula::Neq(l, r) => {
            let sub = infer_term_sort(l).or_else(|| infer_term_sort(r));
            SymFormula::Neq(
                enforce_finite_machine_term(l, sub),
                enforce_finite_machine_term(r, sub),
            )
        }
        SymFormula::Lt(l, r) => {
            let sub = infer_term_sort(l).or_else(|| infer_term_sort(r));
            SymFormula::Lt(
                enforce_finite_machine_term(l, sub),
                enforce_finite_machine_term(r, sub),
            )
        }
        SymFormula::Le(l, r) => {
            let sub = infer_term_sort(l).or_else(|| infer_term_sort(r));
            SymFormula::Le(
                enforce_finite_machine_term(l, sub),
                enforce_finite_machine_term(r, sub),
            )
        }
        SymFormula::Gt(l, r) => {
            let sub = infer_term_sort(l).or_else(|| infer_term_sort(r));
            SymFormula::Gt(
                enforce_finite_machine_term(l, sub),
                enforce_finite_machine_term(r, sub),
            )
        }
        SymFormula::Ge(l, r) => {
            let sub = infer_term_sort(l).or_else(|| infer_term_sort(r));
            SymFormula::Ge(
                enforce_finite_machine_term(l, sub),
                enforce_finite_machine_term(r, sub),
            )
        }
        SymFormula::Not(inner) => SymFormula::Not(Box::new(enforce_finite_machine_formula(inner))),
        SymFormula::And(cs) => {
            SymFormula::And(cs.iter().map(enforce_finite_machine_formula).collect())
        }
        SymFormula::Or(cs) => {
            SymFormula::Or(cs.iter().map(enforce_finite_machine_formula).collect())
        }
        SymFormula::Implies(p, q) => SymFormula::Implies(
            Box::new(enforce_finite_machine_formula(p)),
            Box::new(enforce_finite_machine_formula(q)),
        ),
    }
}

#[inline]
fn mask_bv(val: u64, width: u32) -> u64 {
    if width >= 64 {
        val
    } else if width == 0 {
        0
    } else {
        val & ((1u64 << width) - 1)
    }
}

/// Rewrites `WireExpr::FreeVar(name)` references into de Bruijn `WireExpr::Var(idx)`
/// over `env_names` (`[oldest .. newest]`), preserving inner `Let`/`LetMut` binder offsets.
pub(crate) fn bind_free_vars_to_debruijn(
    expr: &WireExpr,
    env_names: &[String],
    inner_depth: usize,
) -> WireExpr {
    match expr {
        WireExpr::FreeVar(name) => {
            if let Some(pos) = env_names.iter().rposition(|n| n == name) {
                let debruijn_idx = (env_names.len() - 1 - pos) + inner_depth;
                WireExpr::Var(debruijn_idx as u32)
            } else {
                expr.clone()
            }
        }
        WireExpr::Add(l, r) => WireExpr::Add(
            Box::new(bind_free_vars_to_debruijn(l, env_names, inner_depth)),
            Box::new(bind_free_vars_to_debruijn(r, env_names, inner_depth)),
        ),
        WireExpr::Sub(l, r) => WireExpr::Sub(
            Box::new(bind_free_vars_to_debruijn(l, env_names, inner_depth)),
            Box::new(bind_free_vars_to_debruijn(r, env_names, inner_depth)),
        ),
        WireExpr::Mul(l, r) => WireExpr::Mul(
            Box::new(bind_free_vars_to_debruijn(l, env_names, inner_depth)),
            Box::new(bind_free_vars_to_debruijn(r, env_names, inner_depth)),
        ),
        WireExpr::Le(l, r) => WireExpr::Le(
            Box::new(bind_free_vars_to_debruijn(l, env_names, inner_depth)),
            Box::new(bind_free_vars_to_debruijn(r, env_names, inner_depth)),
        ),
        WireExpr::Eq(l, r) => WireExpr::Eq(
            Box::new(bind_free_vars_to_debruijn(l, env_names, inner_depth)),
            Box::new(bind_free_vars_to_debruijn(r, env_names, inner_depth)),
        ),
        WireExpr::Binary(op, l, r) => WireExpr::Binary(
            op.clone(),
            Box::new(bind_free_vars_to_debruijn(l, env_names, inner_depth)),
            Box::new(bind_free_vars_to_debruijn(r, env_names, inner_depth)),
        ),
        WireExpr::Unary(op, inner) => WireExpr::Unary(
            op.clone(),
            Box::new(bind_free_vars_to_debruijn(inner, env_names, inner_depth)),
        ),
        WireExpr::Gamma(c, t, e) => WireExpr::Gamma(
            Box::new(bind_free_vars_to_debruijn(c, env_names, inner_depth)),
            Box::new(bind_free_vars_to_debruijn(t, env_names, inner_depth)),
            Box::new(bind_free_vars_to_debruijn(e, env_names, inner_depth)),
        ),
        WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
            let bv = Box::new(bind_free_vars_to_debruijn(val, env_names, inner_depth));
            let bb = Box::new(bind_free_vars_to_debruijn(body, env_names, inner_depth + 1));
            if matches!(expr, WireExpr::LetMut(_, _)) {
                WireExpr::LetMut(bv, bb)
            } else {
                WireExpr::Let(bv, bb)
            }
        }
        WireExpr::AssignMut(target, val, body) => WireExpr::AssignMut(
            *target,
            Box::new(bind_free_vars_to_debruijn(val, env_names, inner_depth)),
            Box::new(bind_free_vars_to_debruijn(body, env_names, inner_depth)),
        ),
        WireExpr::Block(stmts) => WireExpr::Block(
            stmts
                .iter()
                .map(|s| bind_free_vars_to_debruijn(s, env_names, inner_depth))
                .collect(),
        ),
        WireExpr::Ret(inner) => WireExpr::Ret(Box::new(bind_free_vars_to_debruijn(
            inner,
            env_names,
            inner_depth,
        ))),
        WireExpr::Call(callee, args) => WireExpr::Call(
            callee.clone(),
            args.iter()
                .map(|a| bind_free_vars_to_debruijn(a, env_names, inner_depth))
                .collect(),
        ),
        WireExpr::FieldAccess(inner, field) => WireExpr::FieldAccess(
            Box::new(bind_free_vars_to_debruijn(inner, env_names, inner_depth)),
            field.clone(),
        ),
        WireExpr::RegionScope(r, inner) => WireExpr::RegionScope(
            r.clone(),
            Box::new(bind_free_vars_to_debruijn(inner, env_names, inner_depth)),
        ),
        WireExpr::RegionAlloc(r, ctor, args) => WireExpr::RegionAlloc(
            r.clone(),
            ctor.clone(),
            args.iter()
                .map(|a| bind_free_vars_to_debruijn(a, env_names, inner_depth))
                .collect(),
        ),
        WireExpr::Reuse(slot, ctor, args) => WireExpr::Reuse(
            *slot,
            ctor.clone(),
            args.iter()
                .map(|a| bind_free_vars_to_debruijn(a, env_names, inner_depth))
                .collect(),
        ),
        WireExpr::DialectOp {
            dialect,
            op,
            args,
            attrs,
        } => WireExpr::DialectOp {
            dialect: dialect.clone(),
            op: op.clone(),
            args: args
                .iter()
                .map(|a| bind_free_vars_to_debruijn(a, env_names, inner_depth))
                .collect(),
            attrs: attrs.clone(),
        },
        other => other.clone(),
    }
}

/// Shifts free de Bruijn `Var(idx)` indices with `idx >= cutoff` by `delta`.
pub(crate) fn shift_debruijn_vars(expr: &WireExpr, cutoff: u32, delta: u32) -> WireExpr {
    if delta == 0 {
        return expr.clone();
    }
    match expr {
        WireExpr::Var(idx) => {
            if *idx >= cutoff {
                WireExpr::Var(*idx + delta)
            } else {
                WireExpr::Var(*idx)
            }
        }
        WireExpr::Add(l, r) => WireExpr::Add(
            Box::new(shift_debruijn_vars(l, cutoff, delta)),
            Box::new(shift_debruijn_vars(r, cutoff, delta)),
        ),
        WireExpr::Sub(l, r) => WireExpr::Sub(
            Box::new(shift_debruijn_vars(l, cutoff, delta)),
            Box::new(shift_debruijn_vars(r, cutoff, delta)),
        ),
        WireExpr::Mul(l, r) => WireExpr::Mul(
            Box::new(shift_debruijn_vars(l, cutoff, delta)),
            Box::new(shift_debruijn_vars(r, cutoff, delta)),
        ),
        WireExpr::Le(l, r) => WireExpr::Le(
            Box::new(shift_debruijn_vars(l, cutoff, delta)),
            Box::new(shift_debruijn_vars(r, cutoff, delta)),
        ),
        WireExpr::Eq(l, r) => WireExpr::Eq(
            Box::new(shift_debruijn_vars(l, cutoff, delta)),
            Box::new(shift_debruijn_vars(r, cutoff, delta)),
        ),
        WireExpr::Binary(op, l, r) => WireExpr::Binary(
            op.clone(),
            Box::new(shift_debruijn_vars(l, cutoff, delta)),
            Box::new(shift_debruijn_vars(r, cutoff, delta)),
        ),
        WireExpr::Unary(op, e) => {
            WireExpr::Unary(op.clone(), Box::new(shift_debruijn_vars(e, cutoff, delta)))
        }
        WireExpr::Gamma(c, t, e) => WireExpr::Gamma(
            Box::new(shift_debruijn_vars(c, cutoff, delta)),
            Box::new(shift_debruijn_vars(t, cutoff, delta)),
            Box::new(shift_debruijn_vars(e, cutoff, delta)),
        ),
        WireExpr::Let(v, b) => WireExpr::Let(
            Box::new(shift_debruijn_vars(v, cutoff, delta)),
            Box::new(shift_debruijn_vars(b, cutoff + 1, delta)),
        ),
        WireExpr::LetMut(v, b) => WireExpr::LetMut(
            Box::new(shift_debruijn_vars(v, cutoff, delta)),
            Box::new(shift_debruijn_vars(b, cutoff + 1, delta)),
        ),
        WireExpr::AssignMut(target, v, b) => {
            let new_target = if *target >= cutoff {
                *target + delta
            } else {
                *target
            };
            WireExpr::AssignMut(
                new_target,
                Box::new(shift_debruijn_vars(v, cutoff, delta)),
                Box::new(shift_debruijn_vars(b, cutoff, delta)),
            )
        }
        WireExpr::Block(stmts) => WireExpr::Block(
            stmts
                .iter()
                .map(|s| shift_debruijn_vars(s, cutoff, delta))
                .collect(),
        ),
        WireExpr::Ret(e) => WireExpr::Ret(Box::new(shift_debruijn_vars(e, cutoff, delta))),
        WireExpr::Call(callee, args) => WireExpr::Call(
            callee.clone(),
            args.iter()
                .map(|a| shift_debruijn_vars(a, cutoff, delta))
                .collect(),
        ),
        WireExpr::FieldAccess(e, f) => {
            WireExpr::FieldAccess(Box::new(shift_debruijn_vars(e, cutoff, delta)), f.clone())
        }
        WireExpr::RegionScope(r, e) => {
            WireExpr::RegionScope(r.clone(), Box::new(shift_debruijn_vars(e, cutoff, delta)))
        }
        WireExpr::RegionAlloc(r, c, args) => WireExpr::RegionAlloc(
            r.clone(),
            c.clone(),
            args.iter()
                .map(|a| shift_debruijn_vars(a, cutoff, delta))
                .collect(),
        ),
        WireExpr::Reuse(slot, c, args) => WireExpr::Reuse(
            if *slot >= cutoff { *slot + delta } else { *slot },
            c.clone(),
            args.iter()
                .map(|a| shift_debruijn_vars(a, cutoff, delta))
                .collect(),
        ),
        WireExpr::DialectOp {
            dialect,
            op,
            args,
            attrs,
        } => {
            if dialect == "core" && op == "theta" && args.len() >= 2 {
                let k = args.len() - 2;
                let mut new_args = Vec::with_capacity(args.len());
                for ie in &args[..k] {
                    new_args.push(shift_debruijn_vars(ie, cutoff, delta));
                }
                let inner_cut = cutoff + (k as u32);
                new_args.push(shift_debruijn_vars(&args[k], inner_cut, delta));
                new_args.push(shift_debruijn_vars(&args[k + 1], inner_cut, delta));
                WireExpr::DialectOp {
                    dialect: dialect.clone(),
                    op: op.clone(),
                    args: new_args,
                    attrs: attrs.clone(),
                }
            } else {
                WireExpr::DialectOp {
                    dialect: dialect.clone(),
                    op: op.clone(),
                    args: args
                        .iter()
                        .map(|a| shift_debruijn_vars(a, cutoff, delta))
                        .collect(),
                    attrs: attrs.clone(),
                }
            }
        }
        other => other.clone(),
    }
}

fn replace_free_var_expr(expr: &WireExpr, target_name: &str, replacement: &WireExpr) -> WireExpr {
    match expr {
        WireExpr::FreeVar(n) if n == target_name => replacement.clone(),
        WireExpr::Add(l, r) => WireExpr::Add(
            Box::new(replace_free_var_expr(l, target_name, replacement)),
            Box::new(replace_free_var_expr(r, target_name, replacement)),
        ),
        WireExpr::Sub(l, r) => WireExpr::Sub(
            Box::new(replace_free_var_expr(l, target_name, replacement)),
            Box::new(replace_free_var_expr(r, target_name, replacement)),
        ),
        WireExpr::Mul(l, r) => WireExpr::Mul(
            Box::new(replace_free_var_expr(l, target_name, replacement)),
            Box::new(replace_free_var_expr(r, target_name, replacement)),
        ),
        WireExpr::Le(l, r) => WireExpr::Le(
            Box::new(replace_free_var_expr(l, target_name, replacement)),
            Box::new(replace_free_var_expr(r, target_name, replacement)),
        ),
        WireExpr::Eq(l, r) => WireExpr::Eq(
            Box::new(replace_free_var_expr(l, target_name, replacement)),
            Box::new(replace_free_var_expr(r, target_name, replacement)),
        ),
        WireExpr::Binary(op, l, r) => WireExpr::Binary(
            op.clone(),
            Box::new(replace_free_var_expr(l, target_name, replacement)),
            Box::new(replace_free_var_expr(r, target_name, replacement)),
        ),
        WireExpr::Unary(op, e) => WireExpr::Unary(
            op.clone(),
            Box::new(replace_free_var_expr(e, target_name, replacement)),
        ),
        WireExpr::Gamma(c, t, e) => WireExpr::Gamma(
            Box::new(replace_free_var_expr(c, target_name, replacement)),
            Box::new(replace_free_var_expr(t, target_name, replacement)),
            Box::new(replace_free_var_expr(e, target_name, replacement)),
        ),
        WireExpr::Let(v, b) => {
            let shifted_rep = shift_debruijn_vars(replacement, 0, 1);
            WireExpr::Let(
                Box::new(replace_free_var_expr(v, target_name, replacement)),
                Box::new(replace_free_var_expr(b, target_name, &shifted_rep)),
            )
        }
        WireExpr::LetMut(v, b) => {
            let shifted_rep = shift_debruijn_vars(replacement, 0, 1);
            WireExpr::LetMut(
                Box::new(replace_free_var_expr(v, target_name, replacement)),
                Box::new(replace_free_var_expr(b, target_name, &shifted_rep)),
            )
        }
        WireExpr::Call(callee, args) => WireExpr::Call(
            callee.clone(),
            args.iter()
                .map(|a| replace_free_var_expr(a, target_name, replacement))
                .collect(),
        ),
        WireExpr::Block(stmts) => WireExpr::Block(
            stmts
                .iter()
                .map(|s| replace_free_var_expr(s, target_name, replacement))
                .collect(),
        ),
        WireExpr::FieldAccess(e, f) => WireExpr::FieldAccess(
            Box::new(replace_free_var_expr(e, target_name, replacement)),
            f.clone(),
        ),
        other => other.clone(),
    }
}

fn extract_positive_const_u64(expr: &WireExpr) -> Option<u64> {
    match expr {
        WireExpr::ConstU64(n) if *n >= 1 => Some(*n),
        WireExpr::ConstI64(n) if *n >= 1 => Some(*n as u64),
        _ => None,
    }
}

fn extract_nonneg_const_u64(expr: &WireExpr) -> Option<u64> {
    match expr {
        WireExpr::ConstU64(n) => Some(*n),
        WireExpr::ConstI64(n) if *n >= 0 => Some(*n as u64),
        _ => None,
    }
}

fn expr_matches_state_var(
    expr: &WireExpr,
    state_idx: usize,
    total_params: usize,
    total_state: usize,
    state_name: &str,
) -> bool {
    let expected_debruijn = (total_state - 1 - state_idx) as u32;
    let _ = total_params;
    match expr {
        WireExpr::FreeVar(n) => n == state_name,
        WireExpr::Var(idx) => *idx == expected_debruijn,
        _ => false,
    }
}

fn expr_mentions_any_state_var(
    expr: &WireExpr,
    total_state: usize,
    state_names: &BTreeSet<String>,
    inner_depth: u32,
) -> bool {
    match expr {
        WireExpr::FreeVar(n) => state_names.contains(n),
        WireExpr::Var(idx) => {
            *idx >= inner_depth && (*idx - inner_depth) < (total_state as u32)
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => {
            expr_mentions_any_state_var(l, total_state, state_names, inner_depth)
                || expr_mentions_any_state_var(r, total_state, state_names, inner_depth)
        }
        WireExpr::Unary(_, e)
        | WireExpr::Ret(e)
        | WireExpr::RegionScope(_, e)
        | WireExpr::FieldAccess(e, _) => {
            expr_mentions_any_state_var(e, total_state, state_names, inner_depth)
        }
        WireExpr::Gamma(c, t, e) => {
            expr_mentions_any_state_var(c, total_state, state_names, inner_depth)
                || expr_mentions_any_state_var(t, total_state, state_names, inner_depth)
                || expr_mentions_any_state_var(e, total_state, state_names, inner_depth)
        }
        WireExpr::Let(v, b) | WireExpr::LetMut(v, b) => {
            expr_mentions_any_state_var(v, total_state, state_names, inner_depth)
                || expr_mentions_any_state_var(b, total_state, state_names, inner_depth + 1)
        }
        WireExpr::AssignMut(_, v, b) => {
            expr_mentions_any_state_var(v, total_state, state_names, inner_depth)
                || expr_mentions_any_state_var(b, total_state, state_names, inner_depth)
        }
        WireExpr::Call(_, args)
        | WireExpr::Block(args)
        | WireExpr::RegionAlloc(_, _, args)
        | WireExpr::Reuse(_, _, args)
        | WireExpr::DialectOp { args, .. } => args
            .iter()
            .any(|a| expr_mentions_any_state_var(a, total_state, state_names, inner_depth)),
        _ => false,
    }
}

fn make_const_for_type(val: u64, ty: &str) -> WireExpr {
    let sort = exact_machine_sort_for_type(ty);
    if sort.is_signed_bv() && val <= (i64::MAX as u64) {
        WireExpr::ConstI64(val as i64)
    } else {
        WireExpr::ConstU64(val)
    }
}

fn preconditions_imply_stride_alignment(preconditions: &[WireExpr], stride: u64) -> bool {
    if stride <= 1 {
        return true;
    }
    preconditions.iter().any(|p| expr_checks_mod_alignment(p, stride))
}

fn expr_checks_mod_alignment(expr: &WireExpr, stride: u64) -> bool {
    match expr {
        WireExpr::Eq(l, r) => {
            is_mod_or_mask_zero(l, r, stride) || is_mod_or_mask_zero(r, l, stride)
        }
        WireExpr::Binary(op, l, r) if op == "==" => {
            is_mod_or_mask_zero(l, r, stride) || is_mod_or_mask_zero(r, l, stride)
        }
        WireExpr::Binary(op, l, r) if op == "&&" || op == "and" => {
            expr_checks_mod_alignment(l, stride) || expr_checks_mod_alignment(r, stride)
        }
        _ => false,
    }
}

fn is_mod_or_mask_zero(lhs: &WireExpr, rhs: &WireExpr, stride: u64) -> bool {
    if extract_nonneg_const_u64(rhs) != Some(0) {
        return false;
    }
    match lhs {
        WireExpr::Binary(op, _, r) if op == "%" || op == "mod" => {
            extract_positive_const_u64(r) == Some(stride)
        }
        WireExpr::Binary(op, _, r) if op == "&" && stride.is_power_of_two() => {
            extract_nonneg_const_u64(r) == Some(stride - 1)
        }
        _ => false,
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum GuardKind {
    StrictLt,
    InclusiveLe,
    NotEqual,
    CountDownGt,
}

/// Automatically synthesizes linear range/accumulator invariants and a well-founded
/// ranking measure (`n - i`) when `spec.invariants` is empty.
///
/// Supports bounded counter guards (`i < n`, `n > i`, `i <= n`, `i != n`, `i > low`)
/// with monotonic positive/negative constant strides (`i + stride` / `i - 1`) and
/// relational linear/monotonic accumulators.
pub fn synthesize_linear_loop_invariants(
    spec: &InductiveLoopSpec,
) -> (Vec<WireExpr>, Option<WireExpr>) {
    let p_len = spec.params.len();
    let s_len = spec.state_vars.len();
    if s_len == 0 {
        return (Vec::new(), None);
    }

    let state_names: BTreeSet<String> = spec.state_vars.iter().map(|sv| sv.name.clone()).collect();

    // Locate the primary progressing loop counter state variable.
    let mut detected: Option<(usize, u64, GuardKind, WireExpr)> = None;
    for (idx, sv) in spec.state_vars.iter().enumerate() {
        let sort = exact_machine_sort_for_type(&sv.ty);
        if !sort.is_bv_sort() {
            continue;
        }

        // Check monotonic positive step `i + stride` or `stride + i`
        let pos_stride = match &sv.step {
            WireExpr::Add(l, r) => {
                if expr_matches_state_var(l, idx, p_len, s_len, &sv.name) {
                    extract_positive_const_u64(r)
                } else if expr_matches_state_var(r, idx, p_len, s_len, &sv.name) {
                    extract_positive_const_u64(l)
                } else {
                    None
                }
            }
            WireExpr::Binary(op, l, r) if op == "+" => {
                if expr_matches_state_var(l, idx, p_len, s_len, &sv.name) {
                    extract_positive_const_u64(r)
                } else if expr_matches_state_var(r, idx, p_len, s_len, &sv.name) {
                    extract_positive_const_u64(l)
                } else {
                    None
                }
            }
            _ => None,
        };

        if let Some(stride) = pos_stride {
            if let Some((kind, bound)) =
                extract_upper_guard_for_counter(&spec.cond, idx, p_len, s_len, &sv.name, &state_names)
            {
                detected = Some((idx, stride, kind, bound));
                break;
            }
        }

        // Check unit count-down step `i - 1`
        let neg_one = match &sv.step {
            WireExpr::Sub(l, r)
                if expr_matches_state_var(l, idx, p_len, s_len, &sv.name)
                    && extract_positive_const_u64(r) == Some(1) =>
            {
                true
            }
            WireExpr::Binary(op, l, r)
                if op == "-"
                    && expr_matches_state_var(l, idx, p_len, s_len, &sv.name)
                    && extract_positive_const_u64(r) == Some(1) =>
            {
                true
            }
            _ => false,
        };
        if neg_one {
            if let Some(low_bound) =
                extract_lower_guard_for_counter(&spec.cond, idx, p_len, s_len, &sv.name, &state_names)
            {
                detected = Some((idx, 1, GuardKind::CountDownGt, low_bound));
                break;
            }
        }
    }

    let Some((c_idx, stride, guard_kind, bound_in_state_scope)) = detected else {
        // Fallback: check binary-search interval-halving guard `lo < hi` over two state variables
        fn find_state_lt_pair(
            cond: &WireExpr,
            p_len: usize,
            s_len: usize,
            spec: &InductiveLoopSpec,
        ) -> Option<(usize, usize)> {
            match cond {
                WireExpr::Binary(op, l, r) => match op.as_str() {
                    "<" => {
                        let li = (0..s_len).find(|&i| {
                            expr_matches_state_var(l, i, p_len, s_len, &spec.state_vars[i].name)
                        })?;
                        let ri = (0..s_len).find(|&i| {
                            expr_matches_state_var(r, i, p_len, s_len, &spec.state_vars[i].name)
                        })?;
                        (li != ri).then_some((li, ri))
                    }
                    ">" => {
                        let ri = (0..s_len).find(|&i| {
                            expr_matches_state_var(l, i, p_len, s_len, &spec.state_vars[i].name)
                        })?;
                        let li = (0..s_len).find(|&i| {
                            expr_matches_state_var(r, i, p_len, s_len, &spec.state_vars[i].name)
                        })?;
                        (li != ri).then_some((li, ri))
                    }
                    "&&" | "and" => find_state_lt_pair(l, p_len, s_len, spec)
                        .or_else(|| find_state_lt_pair(r, p_len, s_len, spec)),
                    _ => None,
                },
                _ => None,
            }
        }
        if let Some((lo_i, hi_i)) = find_state_lt_pair(&spec.cond, p_len, s_len, spec) {
            let lo_ref = WireExpr::FreeVar(spec.state_vars[lo_i].name.clone());
            let hi_ref = WireExpr::FreeVar(spec.state_vars[hi_i].name.clone());
            let lo_init_s = shift_debruijn_vars(&spec.state_vars[lo_i].init, 0, s_len as u32);
            let hi_init_s = shift_debruijn_vars(&spec.state_vars[hi_i].init, 0, s_len as u32);
            let in_range = WireExpr::Binary(
                "&&".into(),
                Box::new(WireExpr::Le(
                    Box::new(lo_init_s.clone()),
                    Box::new(lo_ref.clone()),
                )),
                Box::new(WireExpr::Binary(
                    "&&".into(),
                    Box::new(WireExpr::Le(
                        Box::new(lo_ref.clone()),
                        Box::new(hi_ref.clone()),
                    )),
                    Box::new(WireExpr::Le(
                        Box::new(hi_ref.clone()),
                        Box::new(hi_init_s.clone()),
                    )),
                )),
            );
            let inv_nonempty = WireExpr::Binary(
                "=>".into(),
                Box::new(WireExpr::Le(
                    Box::new(lo_init_s.clone()),
                    Box::new(hi_init_s.clone()),
                )),
                Box::new(in_range),
            );
            let inv_empty = WireExpr::Binary(
                "=>".into(),
                Box::new(WireExpr::Binary(
                    "<".into(),
                    Box::new(hi_init_s.clone()),
                    Box::new(lo_init_s.clone()),
                )),
                Box::new(WireExpr::Binary(
                    "&&".into(),
                    Box::new(WireExpr::Eq(Box::new(lo_ref.clone()), Box::new(lo_init_s))),
                    Box::new(WireExpr::Eq(Box::new(hi_ref.clone()), Box::new(hi_init_s))),
                )),
            );
            return (
                vec![inv_nonempty, inv_empty],
                Some(WireExpr::Sub(Box::new(hi_ref), Box::new(lo_ref))),
            );
        }
        return (Vec::new(), None);
    };

    let c_sv = &spec.state_vars[c_idx];
    let c_ref = WireExpr::FreeVar(c_sv.name.clone());
    // Shift de Bruijn indices in `init` by `s_len` so `init` is valid in `[params..., state_vars...]`.
    let c_init_in_state = shift_debruijn_vars(&c_sv.init, 0, s_len as u32);
    let c_sort = exact_machine_sort_for_type(&c_sv.ty);

    let mut invs = Vec::new();
    let ranking = match guard_kind {
        GuardKind::CountDownGt => {
            // (low <= init => (low <= i && i <= init)) && (init < low => i == init)
            let range_active = WireExpr::Binary(
                "&&".into(),
                Box::new(WireExpr::Le(
                    Box::new(bound_in_state_scope.clone()),
                    Box::new(c_ref.clone()),
                )),
                Box::new(WireExpr::Le(
                    Box::new(c_ref.clone()),
                    Box::new(c_init_in_state.clone()),
                )),
            );
            let imp_active = WireExpr::Binary(
                "=>".into(),
                Box::new(WireExpr::Le(
                    Box::new(bound_in_state_scope.clone()),
                    Box::new(c_init_in_state.clone()),
                )),
                Box::new(range_active),
            );
            let imp_empty = WireExpr::Binary(
                "=>".into(),
                Box::new(WireExpr::Binary(
                    "<".into(),
                    Box::new(c_init_in_state.clone()),
                    Box::new(bound_in_state_scope.clone()),
                )),
                Box::new(WireExpr::Eq(Box::new(c_ref.clone()), Box::new(c_init_in_state.clone()))),
            );
            invs.push(imp_active);
            invs.push(imp_empty);
            Some(WireExpr::Sub(
                Box::new(c_ref.clone()),
                Box::new(bound_in_state_scope.clone()),
            ))
        }
        GuardKind::NotEqual => {
            invs.push(WireExpr::Le(
                Box::new(c_init_in_state.clone()),
                Box::new(c_ref.clone()),
            ));
            Some(WireExpr::Sub(
                Box::new(bound_in_state_scope.clone()),
                Box::new(c_ref.clone()),
            ))
        }
        GuardKind::StrictLt | GuardKind::InclusiveLe => {
            let aligned = preconditions_imply_stride_alignment(&spec.preconditions, stride);
            let eff_upper = if guard_kind == GuardKind::InclusiveLe {
                WireExpr::Add(
                    Box::new(bound_in_state_scope.clone()),
                    Box::new(make_const_for_type(stride, &c_sv.ty)),
                )
            } else if stride == 1 || aligned {
                bound_in_state_scope.clone()
            } else {
                WireExpr::Add(
                    Box::new(bound_in_state_scope.clone()),
                    Box::new(make_const_for_type(stride - 1, &c_sv.ty)),
                )
            };

            let init_is_zero = extract_nonneg_const_u64(&c_sv.init) == Some(0);
            if init_is_zero && !c_sort.is_signed_bv() {
                invs.push(WireExpr::Le(
                    Box::new(c_init_in_state.clone()),
                    Box::new(c_ref.clone()),
                ));
                invs.push(WireExpr::Le(
                    Box::new(c_ref.clone()),
                    Box::new(eff_upper.clone()),
                ));
            } else {
                let in_bounds = WireExpr::Binary(
                    "&&".into(),
                    Box::new(WireExpr::Le(
                        Box::new(c_init_in_state.clone()),
                        Box::new(c_ref.clone()),
                    )),
                    Box::new(WireExpr::Le(
                        Box::new(c_ref.clone()),
                        Box::new(eff_upper.clone()),
                    )),
                );
                invs.push(WireExpr::Binary(
                    "=>".into(),
                    Box::new(WireExpr::Le(
                        Box::new(c_init_in_state.clone()),
                        Box::new(eff_upper.clone()),
                    )),
                    Box::new(in_bounds),
                ));
                invs.push(WireExpr::Binary(
                    "=>".into(),
                    Box::new(WireExpr::Binary(
                        "<".into(),
                        Box::new(eff_upper),
                        Box::new(c_init_in_state.clone()),
                    )),
                    Box::new(WireExpr::Eq(
                        Box::new(c_ref.clone()),
                        Box::new(c_init_in_state.clone()),
                    )),
                ));
            }

            if stride > 1 && aligned && guard_kind == GuardKind::StrictLt {
                let delta = WireExpr::Sub(Box::new(c_ref.clone()), Box::new(c_init_in_state.clone()));
                let rem = WireExpr::Binary(
                    "%".into(),
                    Box::new(delta),
                    Box::new(make_const_for_type(stride, &c_sv.ty)),
                );
                invs.push(WireExpr::Eq(
                    Box::new(rem),
                    Box::new(make_const_for_type(0, &c_sv.ty)),
                ));
            }

            let rank_expr = if guard_kind == GuardKind::InclusiveLe {
                WireExpr::Sub(
                    Box::new(WireExpr::Add(
                        Box::new(bound_in_state_scope.clone()),
                        Box::new(make_const_for_type(1, &c_sv.ty)),
                    )),
                    Box::new(c_ref.clone()),
                )
            } else {
                WireExpr::Sub(
                    Box::new(bound_in_state_scope.clone()),
                    Box::new(c_ref.clone()),
                )
            };
            Some(rank_expr)
        }
    };

    // Synthesize relational invariants for auxiliary state variables / accumulators.
    if matches!(guard_kind, GuardKind::StrictLt | GuardKind::InclusiveLe) && stride == 1 {
        let delta_steps = WireExpr::Sub(Box::new(c_ref.clone()), Box::new(c_init_in_state.clone()));
        for (a_idx, a_sv) in spec.state_vars.iter().enumerate() {
            if a_idx == c_idx {
                continue;
            }
            let a_ref = WireExpr::FreeVar(a_sv.name.clone());
            let a_init = shift_debruijn_vars(&a_sv.init, 0, s_len as u32);
            let a_sort = exact_machine_sort_for_type(&a_sv.ty);

            if expr_matches_state_var(&a_sv.step, a_idx, p_len, s_len, &a_sv.name) {
                invs.push(WireExpr::Eq(Box::new(a_ref), Box::new(a_init)));
                continue;
            }

            if a_sort.is_float() {
                let is_const_zero_fp = |e: &WireExpr| match e {
                    WireExpr::ConstF64(b) => f64::from_bits(*b) == 0.0,
                    WireExpr::ConstI64(0) | WireExpr::ConstU64(0) => true,
                    _ => false,
                };
                let is_plus_zero_fp = match &a_sv.step {
                    WireExpr::Add(l, r) => {
                        (expr_matches_state_var(l, a_idx, p_len, s_len, &a_sv.name)
                            && is_const_zero_fp(r))
                            || (expr_matches_state_var(r, a_idx, p_len, s_len, &a_sv.name)
                                && is_const_zero_fp(l))
                    }
                    WireExpr::Binary(op, l, r) if op == "+" => {
                        (expr_matches_state_var(l, a_idx, p_len, s_len, &a_sv.name)
                            && is_const_zero_fp(r))
                            || (expr_matches_state_var(r, a_idx, p_len, s_len, &a_sv.name)
                                && is_const_zero_fp(l))
                    }
                    WireExpr::Sub(l, r) => {
                        expr_matches_state_var(l, a_idx, p_len, s_len, &a_sv.name)
                            && is_const_zero_fp(r)
                    }
                    WireExpr::Binary(op, l, r) if op == "-" => {
                        expr_matches_state_var(l, a_idx, p_len, s_len, &a_sv.name)
                            && is_const_zero_fp(r)
                    }
                    _ => false,
                };
                if is_plus_zero_fp {
                    invs.push(WireExpr::Eq(Box::new(a_ref), Box::new(a_init)));
                    continue;
                }
                if let Some(fp_invs) = synthesize_float_carrier_wire_invariants(
                    spec,
                    c_idx,
                    &guard_kind,
                    &bound_in_state_scope,
                    a_idx,
                    p_len,
                    s_len,
                ) {
                    invs.extend(fp_invs);
                }
                continue;
            }

            if a_sort != c_sort {
                continue;
            }

            // Constant-stride linear accumulator: `acc_next = acc + k` or `k + acc`
            let const_add = match &a_sv.step {
                WireExpr::Add(l, r) => {
                    if expr_matches_state_var(l, a_idx, p_len, s_len, &a_sv.name) {
                        extract_nonneg_const_u64(r)
                    } else if expr_matches_state_var(r, a_idx, p_len, s_len, &a_sv.name) {
                        extract_nonneg_const_u64(l)
                    } else {
                        None
                    }
                }
                WireExpr::Binary(op, l, r) if op == "+" => {
                    if expr_matches_state_var(l, a_idx, p_len, s_len, &a_sv.name) {
                        extract_nonneg_const_u64(r)
                    } else if expr_matches_state_var(r, a_idx, p_len, s_len, &a_sv.name) {
                        extract_nonneg_const_u64(l)
                    } else {
                        None
                    }
                }
                _ => None,
            };
            if let Some(k_val) = const_add {
                let scaled = if k_val == 1 {
                    delta_steps.clone()
                } else {
                    WireExpr::Mul(
                        Box::new(delta_steps.clone()),
                        Box::new(make_const_for_type(k_val, &a_sv.ty)),
                    )
                };
                invs.push(WireExpr::Eq(
                    Box::new(a_ref),
                    Box::new(WireExpr::Add(Box::new(a_init), Box::new(scaled))),
                ));
                continue;
            }

            // Constant-stride linear decrement: `acc_next = acc - k`
            let const_sub = match &a_sv.step {
                WireExpr::Sub(l, r)
                    if expr_matches_state_var(l, a_idx, p_len, s_len, &a_sv.name) =>
                {
                    extract_nonneg_const_u64(r)
                }
                WireExpr::Binary(op, l, r)
                    if op == "-"
                        && expr_matches_state_var(l, a_idx, p_len, s_len, &a_sv.name) =>
                {
                    extract_nonneg_const_u64(r)
                }
                _ => None,
            };
            if let Some(k_val) = const_sub {
                let scaled = if k_val == 1 {
                    delta_steps.clone()
                } else {
                    WireExpr::Mul(
                        Box::new(delta_steps.clone()),
                        Box::new(make_const_for_type(k_val, &a_sv.ty)),
                    )
                };
                invs.push(WireExpr::Eq(
                    Box::new(a_ref),
                    Box::new(WireExpr::Sub(Box::new(a_init), Box::new(scaled))),
                ));
                continue;
            }

            // Conditional filter counter: `if pred then acc + 1 else acc` (or swapped)
            if let WireExpr::Gamma(_, t_br, e_br) = &a_sv.step {
                let is_plus_one = |e: &WireExpr| match e {
                    WireExpr::Add(l, r) => {
                        (expr_matches_state_var(l, a_idx, p_len, s_len, &a_sv.name)
                            && extract_positive_const_u64(r) == Some(1))
                            || (expr_matches_state_var(r, a_idx, p_len, s_len, &a_sv.name)
                                && extract_positive_const_u64(l) == Some(1))
                    }
                    WireExpr::Binary(op, l, r) if op == "+" => {
                        (expr_matches_state_var(l, a_idx, p_len, s_len, &a_sv.name)
                            && extract_positive_const_u64(r) == Some(1))
                            || (expr_matches_state_var(r, a_idx, p_len, s_len, &a_sv.name)
                                && extract_positive_const_u64(l) == Some(1))
                    }
                    _ => false,
                };
                let is_self =
                    |e: &WireExpr| expr_matches_state_var(e, a_idx, p_len, s_len, &a_sv.name);
                if (is_plus_one(t_br) && is_self(e_br)) || (is_self(t_br) && is_plus_one(e_br)) {
                    invs.push(WireExpr::Le(Box::new(a_init.clone()), Box::new(a_ref.clone())));
                    invs.push(WireExpr::Le(
                        Box::new(a_ref),
                        Box::new(WireExpr::Add(
                            Box::new(a_init),
                            Box::new(delta_steps.clone()),
                        )),
                    ));
                }
            }
        }
    }

    (invs, ranking)
}

fn extract_upper_guard_for_counter(
    cond: &WireExpr,
    c_idx: usize,
    p_len: usize,
    s_len: usize,
    c_name: &str,
    state_names: &BTreeSet<String>,
) -> Option<(GuardKind, WireExpr)> {
    match cond {
        WireExpr::Le(l, r) => {
            if expr_matches_state_var(l, c_idx, p_len, s_len, c_name)
                && !expr_mentions_any_state_var(r, s_len, state_names, 0)
            {
                Some((GuardKind::InclusiveLe, r.as_ref().clone()))
            } else {
                None
            }
        }
        WireExpr::Binary(op, l, r) => match op.as_str() {
            "<" => {
                if expr_matches_state_var(l, c_idx, p_len, s_len, c_name)
                    && !expr_mentions_any_state_var(r, s_len, state_names, 0)
                {
                    Some((GuardKind::StrictLt, r.as_ref().clone()))
                } else {
                    None
                }
            }
            ">" => {
                if expr_matches_state_var(r, c_idx, p_len, s_len, c_name)
                    && !expr_mentions_any_state_var(l, s_len, state_names, 0)
                {
                    Some((GuardKind::StrictLt, l.as_ref().clone()))
                } else {
                    None
                }
            }
            "<=" => {
                if expr_matches_state_var(l, c_idx, p_len, s_len, c_name)
                    && !expr_mentions_any_state_var(r, s_len, state_names, 0)
                {
                    Some((GuardKind::InclusiveLe, r.as_ref().clone()))
                } else {
                    None
                }
            }
            ">=" => {
                if expr_matches_state_var(r, c_idx, p_len, s_len, c_name)
                    && !expr_mentions_any_state_var(l, s_len, state_names, 0)
                {
                    Some((GuardKind::InclusiveLe, l.as_ref().clone()))
                } else {
                    None
                }
            }
            "!=" => {
                if expr_matches_state_var(l, c_idx, p_len, s_len, c_name)
                    && !expr_mentions_any_state_var(r, s_len, state_names, 0)
                {
                    Some((GuardKind::NotEqual, r.as_ref().clone()))
                } else if expr_matches_state_var(r, c_idx, p_len, s_len, c_name)
                    && !expr_mentions_any_state_var(l, s_len, state_names, 0)
                {
                    Some((GuardKind::NotEqual, l.as_ref().clone()))
                } else {
                    None
                }
            }
            "&&" | "and" => {
                extract_upper_guard_for_counter(l, c_idx, p_len, s_len, c_name, state_names)
                    .or_else(|| {
                        extract_upper_guard_for_counter(r, c_idx, p_len, s_len, c_name, state_names)
                    })
            }
            _ => None,
        },
        _ => None,
    }
}

fn extract_lower_guard_for_counter(
    cond: &WireExpr,
    c_idx: usize,
    p_len: usize,
    s_len: usize,
    c_name: &str,
    state_names: &BTreeSet<String>,
) -> Option<WireExpr> {
    match cond {
        WireExpr::Binary(op, l, r) => match op.as_str() {
            ">" | "!=" => {
                if expr_matches_state_var(l, c_idx, p_len, s_len, c_name)
                    && !expr_mentions_any_state_var(r, s_len, state_names, 0)
                {
                    Some(r.as_ref().clone())
                } else {
                    None
                }
            }
            "<" => {
                if expr_matches_state_var(r, c_idx, p_len, s_len, c_name)
                    && !expr_mentions_any_state_var(l, s_len, state_names, 0)
                {
                    Some(l.as_ref().clone())
                } else {
                    None
                }
            }
            "&&" | "and" => {
                extract_lower_guard_for_counter(l, c_idx, p_len, s_len, c_name, state_names)
                    .or_else(|| {
                        extract_lower_guard_for_counter(r, c_idx, p_len, s_len, c_name, state_names)
                    })
            }
            _ => None,
        },
        _ => None,
    }
}

fn wire_const_f64(e: &WireExpr) -> Option<f64> {
    match e {
        WireExpr::ConstF64(b) => {
            let v = f64::from_bits(*b);
            v.is_finite().then_some(v)
        }
        WireExpr::ConstI64(n) => Some(*n as f64),
        WireExpr::ConstU64(u) => Some(*u as f64),
        WireExpr::Unary(op, inner) if op == "-" => wire_const_f64(inner).map(|v| -v),
        _ => None,
    }
}

fn wire_fp_half_bounds(
    e: &WireExpr,
    self_idx: usize,
    p_len: usize,
    s_len: usize,
    self_name: &str,
    self_box: Option<(f64, f64)>,
) -> (Option<f64>, Option<f64>) {
    if let Some(c) = wire_const_f64(e) {
        return (Some(c), Some(c));
    }
    if expr_matches_state_var(e, self_idx, p_len, s_len, self_name) {
        return match self_box {
            Some((l, h)) => (Some(l), Some(h)),
            None => (None, None),
        };
    }
    match e {
        WireExpr::Unary(op, inner) if op == "-" => {
            let (l, h) = wire_fp_half_bounds(inner, self_idx, p_len, s_len, self_name, self_box);
            (h.map(|v| -v), l.map(|v| -v))
        }
        WireExpr::Gamma(_, t1, t2) => {
            let (l1, h1) = wire_fp_half_bounds(t1, self_idx, p_len, s_len, self_name, self_box);
            let (l2, h2) = wire_fp_half_bounds(t2, self_idx, p_len, s_len, self_name, self_box);
            (
                l1.zip(l2).map(|(a, b)| a.min(b)),
                h1.zip(h2).map(|(a, b)| a.max(b)),
            )
        }
        WireExpr::Add(l, r) => {
            let (l1, h1) = wire_fp_half_bounds(l, self_idx, p_len, s_len, self_name, self_box);
            let (l2, h2) = wire_fp_half_bounds(r, self_idx, p_len, s_len, self_name, self_box);
            (
                l1.zip(l2).map(|(a, b)| a + b).filter(|v| v.is_finite() && v.abs() <= 1e30),
                h1.zip(h2).map(|(a, b)| a + b).filter(|v| v.is_finite() && v.abs() <= 1e30),
            )
        }
        WireExpr::Sub(l, r) => {
            let (l1, h1) = wire_fp_half_bounds(l, self_idx, p_len, s_len, self_name, self_box);
            let (l2, h2) = wire_fp_half_bounds(r, self_idx, p_len, s_len, self_name, self_box);
            (
                l1.zip(h2).map(|(a, b)| a - b).filter(|v| v.is_finite() && v.abs() <= 1e30),
                h1.zip(l2).map(|(a, b)| a - b).filter(|v| v.is_finite() && v.abs() <= 1e30),
            )
        }
        WireExpr::Mul(l, r) => {
            let (Some(l1), Some(h1)) =
                wire_fp_half_bounds(l, self_idx, p_len, s_len, self_name, self_box)
            else {
                return (None, None);
            };
            let (Some(l2), Some(h2)) =
                wire_fp_half_bounds(r, self_idx, p_len, s_len, self_name, self_box)
            else {
                return (None, None);
            };
            let p = [l1 * l2, l1 * h2, h1 * l2, h1 * h2];
            if p.iter().any(|v| !v.is_finite() || v.abs() > 1e30) {
                return (None, None);
            }
            (
                Some(p.iter().copied().fold(f64::INFINITY, f64::min)),
                Some(p.iter().copied().fold(f64::NEG_INFINITY, f64::max)),
            )
        }
        WireExpr::Binary(op, l, r) => match op.as_str() {
            "+" => wire_fp_half_bounds(
                &WireExpr::Add(l.clone(), r.clone()),
                self_idx,
                p_len,
                s_len,
                self_name,
                self_box,
            ),
            "-" => wire_fp_half_bounds(
                &WireExpr::Sub(l.clone(), r.clone()),
                self_idx,
                p_len,
                s_len,
                self_name,
                self_box,
            ),
            "*" => wire_fp_half_bounds(
                &WireExpr::Mul(l.clone(), r.clone()),
                self_idx,
                p_len,
                s_len,
                self_name,
                self_box,
            ),
            "/" | "div" => {
                let (Some(l1), Some(h1)) =
                    wire_fp_half_bounds(l, self_idx, p_len, s_len, self_name, self_box)
                else {
                    return (None, None);
                };
                let (Some(l2), Some(h2)) =
                    wire_fp_half_bounds(r, self_idx, p_len, s_len, self_name, self_box)
                else {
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
            _ => (None, None),
        },
        WireExpr::Call(callee, args) => match callee.as_str() {
            "min_f64" | "min_f32" if args.len() == 2 => {
                let (l1, h1) =
                    wire_fp_half_bounds(&args[0], self_idx, p_len, s_len, self_name, self_box);
                let (l2, h2) =
                    wire_fp_half_bounds(&args[1], self_idx, p_len, s_len, self_name, self_box);
                let lo = l1.zip(l2).map(|(a, b)| a.min(b));
                let hi = match (h1, h2) {
                    (Some(a), Some(b)) => Some(a.min(b)),
                    (Some(a), None) => Some(a),
                    (None, Some(b)) => Some(b),
                    (None, None) => None,
                };
                (lo, hi)
            }
            "max_f64" | "max_f32" if args.len() == 2 => {
                let (l1, h1) =
                    wire_fp_half_bounds(&args[0], self_idx, p_len, s_len, self_name, self_box);
                let (l2, h2) =
                    wire_fp_half_bounds(&args[1], self_idx, p_len, s_len, self_name, self_box);
                let lo = match (l1, l2) {
                    (Some(a), Some(b)) => Some(a.max(b)),
                    (Some(a), None) => Some(a),
                    (None, Some(b)) => Some(b),
                    (None, None) => None,
                };
                let hi = h1.zip(h2).map(|(a, b)| a.max(b));
                (lo, hi)
            }
            "abs_f64" | "abs_f32" if args.len() == 1 => {
                let (lo, hi) =
                    wire_fp_half_bounds(&args[0], self_idx, p_len, s_len, self_name, self_box);
                match (lo, hi) {
                    (Some(l), Some(h)) if l >= 0.0 => (Some(l), Some(h)),
                    (Some(l), Some(h)) if h <= 0.0 => (Some(-h), Some(-l)),
                    (Some(l), Some(h)) => (Some(0.0), Some((-l).max(h))),
                    _ => (Some(0.0), None),
                }
            }
            "sin_f64" | "sin_f32" | "cos_f64" | "cos_f32" => (Some(-1.0), Some(1.0)),
            "sqrt_f64" | "sqrt_f32" if args.len() == 1 => {
                let (_, hi) =
                    wire_fp_half_bounds(&args[0], self_idx, p_len, s_len, self_name, self_box);
                (Some(0.0), hi.filter(|&h| h >= 0.0).map(|h| h.sqrt() * 1.001))
            }
            "exp_f64" | "exp_f32" if args.len() == 1 => {
                let (_, hi) =
                    wire_fp_half_bounds(&args[0], self_idx, p_len, s_len, self_name, self_box);
                (
                    Some(0.0),
                    hi.and_then(|h| {
                        if h <= 0.0 {
                            Some(1.0)
                        } else if h <= 80.0 {
                            Some(h.exp() * 1.002)
                        } else {
                            None
                        }
                    }),
                )
            }
            _ => (None, None),
        },
        _ => (None, None),
    }
}

fn synthesize_float_carrier_wire_invariants(
    spec: &InductiveLoopSpec,
    c_idx: usize,
    guard_kind: &GuardKind,
    bound_expr: &WireExpr,
    a_idx: usize,
    p_len: usize,
    s_len: usize,
) -> Option<Vec<WireExpr>> {
    let a_sv = &spec.state_vars[a_idx];
    let i_const = wire_const_f64(&a_sv.init)?;
    let a_ref = WireExpr::FreeVar(a_sv.name.clone());

    // Collect constant float thresholds from init & step expressions for Cousot threshold widening
    fn collect_wire_fp_thresholds(e: &WireExpr, out: &mut Vec<f64>) {
        if let Some(c) = wire_const_f64(e) {
            if c.is_finite() && c.abs() <= 1e30 {
                out.push(c);
            }
        }
        match e {
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r)
            | WireExpr::Let(l, r)
            | WireExpr::LetMut(l, r)
            | WireExpr::AssignMut(_, l, r) => {
                collect_wire_fp_thresholds(l, out);
                collect_wire_fp_thresholds(r, out);
            }
            WireExpr::Gamma(c, t, f) => {
                collect_wire_fp_thresholds(c, out);
                collect_wire_fp_thresholds(t, out);
                collect_wire_fp_thresholds(f, out);
            }
            WireExpr::Unary(_, inner)
            | WireExpr::Ret(inner)
            | WireExpr::RegionScope(_, inner)
            | WireExpr::FieldAccess(inner, _) => collect_wire_fp_thresholds(inner, out),
            WireExpr::Call(_, args)
            | WireExpr::Block(args)
            | WireExpr::Reuse(_, _, args)
            | WireExpr::RegionAlloc(_, _, args)
            | WireExpr::DialectOp { args, .. } => {
                for a in args {
                    collect_wire_fp_thresholds(a, out);
                }
            }
            _ => {}
        }
    }

    let mut thresholds = Vec::new();
    for sv in &spec.state_vars {
        collect_wire_fp_thresholds(&sv.init, &mut thresholds);
        collect_wire_fp_thresholds(&sv.step, &mut thresholds);
    }
    thresholds.sort_by(|a, b| a.total_cmp(b));
    thresholds.dedup_by(|a, b| a.to_bits() == b.to_bits());

    // Try 4-round Kleene post-fixpoint box [lo, hi] with threshold widening
    let mut cur_lo = i_const;
    let mut cur_hi = i_const;
    for round in 0..4 {
        let (nl, nh) = wire_fp_half_bounds(
            &a_sv.step,
            a_idx,
            p_len,
            s_len,
            &a_sv.name,
            Some((cur_lo, cur_hi)),
        );
        if let (Some(l), Some(h)) = (nl, nh) {
            if l >= cur_lo && h <= cur_hi {
                return Some(vec![
                    WireExpr::Le(Box::new(WireExpr::ConstF64(cur_lo.to_bits())), Box::new(a_ref.clone())),
                    WireExpr::Le(Box::new(a_ref), Box::new(WireExpr::ConstF64(cur_hi.to_bits()))),
                ]);
            }
            if l.is_finite() && h.is_finite() && l.abs() <= 1e30 && h.abs() <= 1e30 {
                if round == 0 {
                    cur_lo = cur_lo.min(l);
                    cur_hi = cur_hi.max(h);
                } else {
                    if l < cur_lo {
                        cur_lo = thresholds
                            .iter()
                            .rev()
                            .copied()
                            .find(|&t| t <= l && t < cur_lo)
                            .unwrap_or(l);
                    }
                    if h > cur_hi {
                        cur_hi = thresholds
                            .iter()
                            .copied()
                            .find(|&t| t >= h && t > cur_hi)
                            .unwrap_or(h);
                    }
                }
            }
        }
    }
    if let (Some(l), Some(h)) = wire_fp_half_bounds(
        &a_sv.step,
        a_idx,
        p_len,
        s_len,
        &a_sv.name,
        Some((cur_lo, cur_hi)),
    ) {
        if l >= cur_lo && h <= cur_hi {
            return Some(vec![
                WireExpr::Le(Box::new(WireExpr::ConstF64(cur_lo.to_bits())), Box::new(a_ref.clone())),
                WireExpr::Le(Box::new(a_ref), Box::new(WireExpr::ConstF64(cur_hi.to_bits()))),
            ]);
        }
    }

    // Try bounded-step additive delta `a + d` over constant count-up counter `c < B`
    let c_sv = &spec.state_vars[c_idx];
    let c_init_u = extract_nonneg_const_u64(&c_sv.init)?;
    let b_u = extract_nonneg_const_u64(bound_expr)?;
    let budget = if *guard_kind == GuardKind::InclusiveLe {
        b_u.saturating_add(1).saturating_sub(c_init_u)
    } else {
        b_u.saturating_sub(c_init_u)
    };
    if budget > 1_000_000 || c_init_u != 0 {
        return None;
    }
    let extract_delta = |step_e: &WireExpr| -> Option<WireExpr> {
        match step_e {
            WireExpr::Add(l, r) if expr_matches_state_var(l, a_idx, p_len, s_len, &a_sv.name) => {
                Some(*r.clone())
            }
            WireExpr::Add(l, r) if expr_matches_state_var(r, a_idx, p_len, s_len, &a_sv.name) => {
                Some(*l.clone())
            }
            WireExpr::Binary(op, l, r)
                if op == "+" && expr_matches_state_var(l, a_idx, p_len, s_len, &a_sv.name) =>
            {
                Some(*r.clone())
            }
            WireExpr::Binary(op, l, r)
                if op == "+" && expr_matches_state_var(r, a_idx, p_len, s_len, &a_sv.name) =>
            {
                Some(*l.clone())
            }
            WireExpr::Gamma(_, t1, t2)
                if expr_matches_state_var(t1, a_idx, p_len, s_len, &a_sv.name) =>
            {
                match t2.as_ref() {
                    WireExpr::Add(l, r)
                        if expr_matches_state_var(l, a_idx, p_len, s_len, &a_sv.name) =>
                    {
                        Some(*r.clone())
                    }
                    WireExpr::Binary(op, l, r)
                        if op == "+"
                            && expr_matches_state_var(l, a_idx, p_len, s_len, &a_sv.name) =>
                    {
                        Some(*r.clone())
                    }
                    _ => None,
                }
            }
            _ => None,
        }
    };
    let delta_e = extract_delta(&a_sv.step)?;
    let (Some(d_lo), Some(d_hi)) =
        wire_fp_half_bounds(&delta_e, a_idx, p_len, s_len, &a_sv.name, None)
    else {
        return None;
    };
    if d_lo < 0.0 || d_hi < 0.0 {
        return None;
    }
    let slope = (d_hi * 256.0).ceil() / 256.0;
    let init_hi = (i_const * 256.0).ceil() / 256.0;
    let init_lo = (i_const * 256.0).floor() / 256.0;
    let c_as_fp = if a_sv.ty.trim() == "f32" {
        WireExpr::Call("u64_to_f32".into(), vec![WireExpr::FreeVar(c_sv.name.clone())])
    } else {
        WireExpr::FreeVar(c_sv.name.clone())
    };
    let ub = WireExpr::Add(
        Box::new(WireExpr::ConstF64(init_hi.to_bits())),
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::ConstF64(slope.to_bits())),
            Box::new(c_as_fp),
        )),
    );
    Some(vec![
        WireExpr::Le(
            Box::new(WireExpr::ConstF64(init_lo.to_bits())),
            Box::new(a_ref.clone()),
        ),
        WireExpr::Le(Box::new(a_ref), Box::new(ub)),
    ])
}

pub(crate) fn sanitize_smt_ident(raw: &str) -> String {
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
        "_v".to_string()
    } else {
        out
    }
}

pub(crate) fn build_sat_smt_script(
    logic: SmtLogic,
    declarations: &[(String, SmtSort)],
    assertion: &SymFormula,
) -> String {
    let uf_decls = collect_formula_uf_decls(assertion);
    let has_float = declarations
        .iter()
        .any(|(_, s)| s.is_float() || s.is_float_array())
        || uf_decls
            .values()
            .any(|(args, r)| r.is_float() || args.iter().any(SmtSort::is_float));
    let has_array = declarations.iter().any(|(_, s)| s.is_array_sort());
    let eff_logic = if has_float || logic == SmtLogic::All {
        SmtLogic::All
    } else if has_array || logic == SmtLogic::QfAufbv {
        SmtLogic::QfAufbv
    } else if !uf_decls.is_empty() {
        SmtLogic::QfUfbv
    } else {
        SmtLogic::QfBv
    };

    let mut script = String::with_capacity(512);
    script.push_str(&format!("(set-logic {})\n", eff_logic.smt_name()));
    for (name, sort) in declarations {
        script.push_str(&format!("(declare-const {name} {})\n", sort.smt_name()));
    }
    for (fn_name, (arg_sorts, ret_sort)) in &uf_decls {
        let params_str = arg_sorts
            .iter()
            .map(SmtSort::smt_name)
            .collect::<Vec<_>>()
            .join(" ");
        script.push_str(&format!(
            "(declare-fun {fn_name} ({params_str}) {})\n",
            ret_sort.smt_name()
        ));
    }
    crate::tier1::vcgen::emit_intrinsic_uf_ground_axioms(assertion, eff_logic, &uf_decls, &mut script);
    script.push_str("(assert ");
    serialize_formula(assertion, eff_logic, &mut script);
    script.push_str(")\n(check-sat)\n");
    script
}

pub(crate) fn build_validity_vc(
    func_name: &str,
    obligation_name: &str,
    clause_description: &str,
    declarations: &[(String, SmtSort)],
    premise: SymFormula,
    conclusion: SymFormula,
) -> VerificationCondition {
    let formula = enforce_finite_machine_formula(&premise.implies(conclusion));
    let mut referenced = BTreeSet::new();
    super::symbolic_slice::collect_formula_var_names(&formula, &mut referenced);
    let filtered_decls: Vec<(String, SmtSort)> = declarations
        .iter()
        .filter(|(n, s)| referenced.contains(n) || s.is_array_sort())
        .cloned()
        .collect();
    let uf_decls = collect_formula_uf_decls(&formula);
    let has_float = filtered_decls
        .iter()
        .any(|(_, s)| s.is_float() || s.is_float_array())
        || uf_decls
            .values()
            .any(|(args, r)| r.is_float() || args.iter().any(SmtSort::is_float));
    let has_array = filtered_decls.iter().any(|(_, s)| s.is_array_sort());
    let logic = if has_float {
        SmtLogic::All
    } else if has_array {
        SmtLogic::QfAufbv
    } else if !uf_decls.is_empty() {
        SmtLogic::QfUfbv
    } else {
        SmtLogic::QfBv
    };
    let smt_lib2 = emit_smtlib2_query(logic, &filtered_decls, &formula);
    let blake3_digest = *blake3::hash(smt_lib2.as_bytes()).as_bytes();
    VerificationCondition {
        func_name: func_name.to_string(),
        obligation_name: obligation_name.to_string(),
        clause_index: 0,
        clause_description: clause_description.to_string(),
        logic,
        declarations: filtered_decls,
        formula,
        smt_lib2,
        blake3_digest,
    }
}

fn vc_err_to_verify_err(e: VcError) -> VerificationError {
    VerificationError::SmtError {
        solver: "inductive_theta_vcgen".into(),
        details: e.to_string(),
    }
}

/// `O(1)` Inductive Hoare `Theta` Loop Verifier.
pub struct InductiveThetaVerifier;

impl InductiveThetaVerifier {
    /// Verifies all 5 inductive Hoare + termination obligations in `O(1)` Z3 time
    /// without loop unrolling, using exact finite machine bitvector/IEEE-754 sorts.
    pub fn verify(
        prover: &mut Z3ProcessDriver,
        spec: &InductiveLoopSpec,
    ) -> Result<InductiveLoopReport, VerificationError> {
        let start = Instant::now();
        let wp_engine = DijkstraWpEngine::new(true);

        if spec.state_vars.is_empty() {
            return Err(VerificationError::SmtError {
                solver: "inductive_theta".into(),
                details: format!(
                    "InductiveLoopSpec '{}' must declare at least one state variable",
                    spec.name
                ),
            });
        }

        // Synthesize invariants and ranking measure if omitted by the caller.
        let (synth_invs, synth_rank) = if spec.invariants.is_empty() || spec.ranking_measure.is_none()
        {
            synthesize_linear_loop_invariants(spec)
        } else {
            (Vec::new(), None)
        };

        let synthesized_invariants = if spec.invariants.is_empty() {
            synth_invs.clone()
        } else {
            Vec::new()
        };
        let effective_invariants: &[WireExpr] = if spec.invariants.is_empty() {
            &synthesized_invariants
        } else {
            &spec.invariants
        };
        let effective_ranking: Option<&WireExpr> =
            spec.ranking_measure.as_ref().or(synth_rank.as_ref());

        // 1. Build parameter declarations (`Pre` / `init` scope).
        let mut used_smt_names = BTreeSet::new();
        let mut param_decls: Vec<(String, SmtSort)> = Vec::with_capacity(spec.params.len());
        let mut param_names: Vec<String> = Vec::with_capacity(spec.params.len());
        let mut param_terms: Vec<SymTerm> = Vec::with_capacity(spec.params.len());

        for (p_idx, (raw_pname, pty)) in spec.params.iter().enumerate() {
            if let Some((_is_mut, elem_ty, arr_sort)) =
                crate::tier1::vcgen::parse_slice_param_type(pty)
            {
                let arr_name = format!("arr__param_{p_idx}");
                let len_name = format!("len__param_{p_idx}");
                used_smt_names.insert(arr_name.clone());
                used_smt_names.insert(len_name.clone());
                param_decls.push((arr_name.clone(), arr_sort));
                param_decls.push((len_name.clone(), SmtSort::BitVec(64)));
                param_names.push(raw_pname.clone());
                param_terms.push(SymTerm::FuncApp(
                    format!(
                        "{}{p_idx}__{elem_ty}",
                        crate::tier1::vcgen::SLICE_TAG_PREFIX
                    ),
                    vec![
                        SymTerm::Var(arr_name, arr_sort),
                        SymTerm::Var(len_name, SmtSort::BitVec(64)),
                    ],
                    SmtSort::BitVec(64),
                ));
                continue;
            }
            let sort = exact_machine_sort_for_type(pty);
            let mut smt_name = sanitize_smt_ident(raw_pname);
            if used_smt_names.contains(&smt_name) {
                smt_name = format!("{smt_name}_p{}", param_decls.len());
            }
            used_smt_names.insert(smt_name.clone());
            param_decls.push((smt_name.clone(), sort));
            param_names.push(raw_pname.clone());
            param_terms.push(SymTerm::Var(smt_name, sort));
        }

        // 2. Build state variable declarations (`state` scope = `[params..., state_vars...]`).
        let mut state_decls: Vec<(String, SmtSort)> = param_decls.clone();
        let mut state_scope_names: Vec<String> = param_names.clone();
        let mut arb_state_terms: Vec<SymTerm> = param_terms.clone();
        let mut state_sorts: Vec<SmtSort> = Vec::with_capacity(spec.state_vars.len());

        for (s_idx, sv) in spec.state_vars.iter().enumerate() {
            let sort = exact_machine_sort_for_type(&sv.ty);
            let mut smt_name = sanitize_smt_ident(&sv.name);
            if used_smt_names.contains(&smt_name) {
                smt_name = format!("__state_{smt_name}_{s_idx}");
            }
            used_smt_names.insert(smt_name.clone());
            state_decls.push((smt_name.clone(), sort));
            state_scope_names.push(sv.name.clone());
            arb_state_terms.push(SymTerm::Var(smt_name, sort));
            state_sorts.push(sort);
        }

        // 3. Lower `Pre` over `params` (including slice length bounds & IEEE-754 finiteness on float parameters).
        let mut pre_formula = DijkstraWpEngine::slice_length_bounds_formula(&param_decls);
        for (pname, psort) in &param_decls {
            if psort.is_float() {
                pre_formula =
                    pre_formula.and(fp_is_finite_sym_formula(SymTerm::Var(pname.clone(), *psort)));
            }
        }
        for pre_expr in &spec.preconditions {
            let bound_pre = bind_free_vars_to_debruijn(pre_expr, &param_names, 0);
            let f = wp_engine
                .sym_expr_to_formula(&bound_pre, &param_terms, None)
                .map_err(vc_err_to_verify_err)?;
            pre_formula = pre_formula.and(enforce_finite_machine_formula(&f));
        }

        // 4. Lower `init` state vector over `params`.
        let mut init_state_terms: Vec<SymTerm> = param_terms.clone();
        for (sv, &sv_sort) in spec.state_vars.iter().zip(state_sorts.iter()) {
            let bound_init = bind_free_vars_to_debruijn(&sv.init, &param_names, 0);
            let raw_init = wp_engine
                .sym_expr_to_term(&bound_init, &param_terms, Some(sv_sort))
                .map_err(vc_err_to_verify_err)?;
            init_state_terms.push(enforce_finite_machine_term(&raw_init, Some(sv_sort)));
        }

        // 5. Lower `Cond(arb_state)` and `step(arb_state)` over `[params..., arb_state...]`.
        let mut cond_aux_vcs = Vec::new();
        let mut step_aux_vcs = Vec::new();
        let bound_cond = bind_free_vars_to_debruijn(&spec.cond, &state_scope_names, 0);
        wp_engine
            .collect_formula_aux_obligations(&bound_cond, &arb_state_terms, &mut cond_aux_vcs)
            .map_err(vc_err_to_verify_err)?;
        let cond_arb = enforce_finite_machine_formula(
            &wp_engine
                .sym_expr_to_formula(&bound_cond, &arb_state_terms, None)
                .map_err(vc_err_to_verify_err)?,
        );

        let mut stepped_state_terms: Vec<SymTerm> = param_terms.clone();
        for (sv, &sv_sort) in spec.state_vars.iter().zip(state_sorts.iter()) {
            let bound_step = bind_free_vars_to_debruijn(&sv.step, &state_scope_names, 0);
            wp_engine
                .collect_term_aux_obligations(
                    &bound_step,
                    &arb_state_terms,
                    Some(sv_sort),
                    &mut step_aux_vcs,
                )
                .map_err(vc_err_to_verify_err)?;
            let raw_step = wp_engine
                .sym_expr_to_term(&bound_step, &arb_state_terms, Some(sv_sort))
                .map_err(vc_err_to_verify_err)?;
            stepped_state_terms.push(enforce_finite_machine_term(&raw_step, Some(sv_sort)));
        }

        // Helper to evaluate `Inv(target_env)`.
        let eval_inv_at = |target_env: &[SymTerm]| -> Result<SymFormula, VerificationError> {
            let mut inv_f = SymFormula::True;
            // Enforce IEEE-754 finiteness on float state variables across iterations.
            for (i, &sv_sort) in state_sorts.iter().enumerate() {
                if sv_sort.is_float() {
                    inv_f = inv_f.and(fp_is_finite_sym_formula(
                        target_env[param_terms.len() + i].clone(),
                    ));
                }
            }
            for inv_expr in effective_invariants {
                let bound_inv = bind_free_vars_to_debruijn(inv_expr, &state_scope_names, 0);
                let f = wp_engine
                    .sym_expr_to_formula(&bound_inv, target_env, None)
                    .map_err(vc_err_to_verify_err)?;
                inv_f = inv_f.and(enforce_finite_machine_formula(&f));
            }
            Ok(inv_f)
        };

        let inv_init = eval_inv_at(&init_state_terms)?;
        let inv_arb = eval_inv_at(&arb_state_terms)?;
        let inv_step = eval_inv_at(&stepped_state_terms)?;

        let mut report = InductiveLoopReport {
            is_verified: false,
            synthesized_invariants,
            non_vacuity_sat: false,
            initiation_unsat: false,
            consecution_unsat: false,
            termination_unsat: false,
            postcondition_unsat: false,
            failed_obligation: None,
            counterexample: None,
            elapsed_us: 0,
        };

        // =========================================================================
        // Obligation (a): Non-Vacuity — `Pre && Inv(init)` must be `SAT`.
        // =========================================================================
        let non_vac_formula = pre_formula.clone().and(inv_init.clone());
        let non_vac_verdict =
            super::symbolic_slice::check_conjunction_sat_partitioned(
                prover,
                &param_decls,
                &non_vac_formula,
            )?;

        match non_vac_verdict {
            SmtVerdict::Sat(_) => {
                report.non_vacuity_sat = true;
            }
            SmtVerdict::Unsat => {
                // Distinguish vacuous `Pre` (`UNSAT(Pre)`) from `Pre` being SAT while `Inv(init)` is false!
                let init_vc = build_validity_vc(
                    &spec.name,
                    "theta_initiation",
                    "initiation: Pre => Inv(init)",
                    &param_decls,
                    pre_formula.clone(),
                    inv_init.clone(),
                );
                let init_check =
                    prover
                        .verify(&init_vc)
                        .map_err(|e| VerificationError::SmtError {
                            solver: "z3".into(),
                            details: e.to_string(),
                        })?;
                if let SmtVerdict::Sat(cex_model) = init_check {
                    // `Pre` IS satisfiable (`cex_model` satisfies `Pre && !Inv(init)`), so Initiation failed!
                    report.non_vacuity_sat = true;
                    report.initiation_unsat = false;
                    report.failed_obligation = Some(format!(
                        "{ERR_LOOP_INVARIANT_VIOLATION}: initiation failed (Pre && !Inv(init) is SAT)"
                    ));
                    report.counterexample = Some(cex_model);
                    report.elapsed_us = start.elapsed().as_micros() as u64;
                    return Ok(report);
                }
                report.non_vacuity_sat = false;
                report.failed_obligation = Some(format!(
                    "{ERR_VACUOUS_PRECONDITION}: non_vacuity failed (Pre && Inv(init) is UNSAT)"
                ));
                report.elapsed_us = start.elapsed().as_micros() as u64;
                return Ok(report);
            }
            SmtVerdict::Unknown { reason } => {
                return Err(VerificationError::SmtError {
                    solver: "z3".into(),
                    details: format!("Z3 unknown on non-vacuity check: {reason}"),
                });
            }
        }

        // =========================================================================
        // Obligation (b): Initiation — `Pre && !Inv(init)` must be `UNSAT`.
        // =========================================================================
        let mut init_seed = BTreeSet::new();
        super::symbolic_slice::collect_formula_var_names(&inv_init, &mut init_seed);
        let pruned_init_pre =
            super::symbolic_slice::prune_premise_cone_of_influence(&pre_formula, &init_seed);
        let init_vc = build_validity_vc(
            &spec.name,
            "theta_initiation",
            "initiation: Pre => Inv(init)",
            &param_decls,
            pruned_init_pre,
            inv_init,
        );
        match prover
            .verify(&init_vc)
            .map_err(|e| VerificationError::SmtError {
                solver: "z3".into(),
                details: e.to_string(),
            })? {
            SmtVerdict::Unsat => {
                report.initiation_unsat = true;
            }
            SmtVerdict::Sat(model) => {
                report.initiation_unsat = false;
                report.failed_obligation = Some(format!(
                    "{ERR_LOOP_INVARIANT_VIOLATION}: initiation failed (Pre && !Inv(init) is SAT)"
                ));
                report.counterexample = Some(model);
                report.elapsed_us = start.elapsed().as_micros() as u64;
                return Ok(report);
            }
            SmtVerdict::Unknown { reason } => {
                return Err(VerificationError::SmtError {
                    solver: "z3".into(),
                    details: format!("Z3 unknown on initiation obligation: {reason}"),
                });
            }
        }

        // Discharge in-loop slice bounds & float finiteness obligations on `cond` and `step`
        let cond_guard_premise = pre_formula.clone().and(inv_arb.clone());
        let step_guard_premise = cond_guard_premise.clone().and(cond_arb.clone());
        for (aux_idx, (aux_desc, aux_f)) in cond_aux_vcs
            .into_iter()
            .map(|(d, f)| (d, (cond_guard_premise.clone(), f)))
            .chain(
                step_aux_vcs
                    .into_iter()
                    .map(|(d, f)| (d, (step_guard_premise.clone(), f))),
            )
            .enumerate()
        {
            let aux_vc = build_validity_vc(
                &spec.name,
                &format!("theta_aux_{aux_idx}"),
                &aux_desc,
                &state_decls,
                aux_f.0,
                crate::tier1::vcgen::attach_intrinsic_uf_axioms(aux_f.1),
            );
            match prover
                .verify(&aux_vc)
                .map_err(|e| VerificationError::SmtError {
                    solver: "z3".into(),
                    details: e.to_string(),
                })? {
                SmtVerdict::Unsat => {}
                SmtVerdict::Sat(model) => {
                    report.failed_obligation = Some(aux_desc);
                    report.counterexample = Some(model);
                    report.elapsed_us = start.elapsed().as_micros() as u64;
                    return Ok(report);
                }
                SmtVerdict::Unknown { reason } => {
                    return Err(VerificationError::SmtError {
                        solver: "z3".into(),
                        details: format!("Z3 unknown on loop auxiliary obligation: {reason}"),
                    });
                }
            }
        }

        // =========================================================================
        // Obligation (c): Consecution — `Pre && Inv(s) && Cond(s) && !Inv(step(s))` is `UNSAT`.
        // =========================================================================
        let mut consec_seed = BTreeSet::new();
        super::symbolic_slice::collect_formula_var_names(&inv_arb, &mut consec_seed);
        super::symbolic_slice::collect_formula_var_names(&cond_arb, &mut consec_seed);
        super::symbolic_slice::collect_formula_var_names(&inv_step, &mut consec_seed);
        let pruned_consec_pre =
            super::symbolic_slice::prune_premise_cone_of_influence(&pre_formula, &consec_seed);
        let consec_premise = pruned_consec_pre
            .and(inv_arb.clone())
            .and(cond_arb.clone());
        let active_premise = pre_formula
            .clone()
            .and(inv_arb.clone())
            .and(cond_arb.clone());
        let consec_vc = build_validity_vc(
            &spec.name,
            "theta_consecution",
            "consecution: (Pre && Inv && Cond) => Inv(step)",
            &state_decls,
            consec_premise,
            inv_step,
        );
        match prover
            .verify(&consec_vc)
            .map_err(|e| VerificationError::SmtError {
                solver: "z3".into(),
                details: e.to_string(),
            })? {
            SmtVerdict::Unsat => {
                report.consecution_unsat = true;
            }
            SmtVerdict::Sat(model) => {
                report.consecution_unsat = false;
                report.failed_obligation = Some(format!(
                    "{ERR_LOOP_INVARIANT_VIOLATION}: consecution failed (Inv && Cond && !Inv(step) is SAT)"
                ));
                report.counterexample = Some(model);
                report.elapsed_us = start.elapsed().as_micros() as u64;
                return Ok(report);
            }
            SmtVerdict::Unknown { reason } => {
                return Err(VerificationError::SmtError {
                    solver: "z3".into(),
                    details: format!("Z3 unknown on consecution obligation: {reason}"),
                });
            }
        }

        // =========================================================================
        // Obligation (d): Termination — well-founded 64-bit ranking decrease is `UNSAT`.
        // =========================================================================
        let Some(rank_expr) = effective_ranking else {
            // Only trivially 0-iteration loops (`Pre && Inv && Cond` is UNSAT) terminate without a ranking measure.
            let zero_iter_vc = build_validity_vc(
                &spec.name,
                "theta_zero_iter_termination",
                "termination without ranking measure",
                &state_decls,
                active_premise,
                SymFormula::False,
            );
            match prover
                .verify(&zero_iter_vc)
                .map_err(|e| VerificationError::SmtError {
                    solver: "z3".into(),
                    details: e.to_string(),
                })? {
                SmtVerdict::Unsat => {
                    report.termination_unsat = true;
                }
                SmtVerdict::Sat(model) => {
                    report.termination_unsat = false;
                    report.failed_obligation = Some(format!(
                        "{ERR_NON_TERMINATING_PURE_FN}: missing well-founded ranking measure"
                    ));
                    report.counterexample = Some(model);
                    report.elapsed_us = start.elapsed().as_micros() as u64;
                    return Ok(report);
                }
                SmtVerdict::Unknown { reason } => {
                    return Err(VerificationError::SmtError {
                        solver: "z3".into(),
                        details: format!("Z3 unknown on termination check: {reason}"),
                    });
                }
            }
            return Self::finish_postconditions(
                prover,
                &wp_engine,
                spec,
                &state_scope_names,
                &state_decls,
                &arb_state_terms,
                &pre_formula,
                &inv_arb,
                &cond_arb,
                report,
                start,
            );
        };

        let bound_rank = bind_free_vars_to_debruijn(rank_expr, &state_scope_names, 0);
        let raw_mu_curr = wp_engine
            .sym_expr_to_term(&bound_rank, &arb_state_terms, None)
            .map_err(vc_err_to_verify_err)?;
        let mu_curr = enforce_finite_machine_term(&raw_mu_curr, None);
        let mu_sort = infer_term_sort(&mu_curr).unwrap_or(SmtSort::BitVec(64));
        let raw_mu_next = wp_engine
            .sym_expr_to_term(&bound_rank, &stepped_state_terms, Some(mu_sort))
            .map_err(vc_err_to_verify_err)?;
        let mu_next = enforce_finite_machine_term(&raw_mu_next, Some(mu_sort));

        let decrease_formula = match mu_sort {
            SmtSort::BitVec(_) => SymFormula::Lt(mu_next, mu_curr),
            SmtSort::SignedBitVec(w) => {
                let zero = SymTerm::SignedConstBv(0, w);
                SymFormula::Ge(mu_curr.clone(), zero).and(SymFormula::Lt(mu_next, mu_curr))
            }
            other => {
                report.termination_unsat = false;
                report.failed_obligation = Some(format!(
                    "{ERR_NON_TERMINATING_PURE_FN}: ranking measure must have finite integer bitvector sort, found {}",
                    other.smt_name()
                ));
                report.elapsed_us = start.elapsed().as_micros() as u64;
                return Ok(report);
            }
        };

        let mut term_seed = BTreeSet::new();
        super::symbolic_slice::collect_formula_var_names(&inv_arb, &mut term_seed);
        super::symbolic_slice::collect_formula_var_names(&cond_arb, &mut term_seed);
        super::symbolic_slice::collect_formula_var_names(&decrease_formula, &mut term_seed);
        let term_premise =
            super::symbolic_slice::prune_premise_cone_of_influence(&pre_formula, &term_seed)
                .and(inv_arb.clone())
                .and(cond_arb.clone());

        let term_vc = build_validity_vc(
            &spec.name,
            "theta_termination",
            &format!(
                "termination: strict decrease of '{}'",
                format_expr_to_string(rank_expr)
            ),
            &state_decls,
            term_premise,
            decrease_formula,
        );
        match prover
            .verify(&term_vc)
            .map_err(|e| VerificationError::SmtError {
                solver: "z3".into(),
                details: e.to_string(),
            })? {
            SmtVerdict::Unsat => {
                report.termination_unsat = true;
            }
            SmtVerdict::Sat(model) => {
                report.termination_unsat = false;
                report.failed_obligation = Some(format!(
                    "{ERR_NON_TERMINATING_PURE_FN}: termination failed on ranking '{}' (possible u64 overshoot/wraparound)",
                    format_expr_to_string(rank_expr)
                ));
                report.counterexample = Some(model);
                report.elapsed_us = start.elapsed().as_micros() as u64;
                return Ok(report);
            }
            SmtVerdict::Unknown { reason } => {
                return Err(VerificationError::SmtError {
                    solver: "z3".into(),
                    details: format!("Z3 unknown on termination obligation: {reason}"),
                });
            }
        }

        Self::finish_postconditions(
            prover,
            &wp_engine,
            spec,
            &state_scope_names,
            &state_decls,
            &arb_state_terms,
            &pre_formula,
            &inv_arb,
            &cond_arb,
            report,
            start,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn finish_postconditions(
        prover: &mut Z3ProcessDriver,
        wp_engine: &DijkstraWpEngine,
        spec: &InductiveLoopSpec,
        state_scope_names: &[String],
        state_decls: &[(String, SmtSort)],
        arb_state_terms: &[SymTerm],
        pre_formula: &SymFormula,
        inv_arb: &SymFormula,
        cond_arb: &SymFormula,
        mut report: InductiveLoopReport,
        start: Instant,
    ) -> Result<InductiveLoopReport, VerificationError> {
        // =========================================================================
        // Obligation (e): Postcondition — `Pre && Inv(s) && !Cond(s) && !Post(s)` is `UNSAT`.
        // =========================================================================
        if spec.postconditions.is_empty() {
            report.postcondition_unsat = true;
            report.is_verified = true;
            report.elapsed_us = start.elapsed().as_micros() as u64;
            return Ok(report);
        }

        let last_state_name = &spec
            .state_vars
            .last()
            .expect("state_vars confirmed non-empty")
            .name;
        let last_state_sort = exact_machine_sort_for_type(
            &spec
                .state_vars
                .last()
                .expect("state_vars confirmed non-empty")
                .ty,
        );
        let ret_replacement = WireExpr::FreeVar(last_state_name.clone());
        let has_explicit_ret_var = state_scope_names.iter().any(|n| n == "ret");

        let mut post_conj = SymFormula::True;
        for post_expr in &spec.postconditions {
            let resolved_ret = if has_explicit_ret_var {
                post_expr.clone()
            } else {
                replace_free_var_expr(post_expr, "ret", &ret_replacement)
            };
            let bound_post = bind_free_vars_to_debruijn(&resolved_ret, state_scope_names, 0);
            let f = wp_engine
                .sym_expr_to_formula(&bound_post, arb_state_terms, Some(last_state_sort))
                .map_err(vc_err_to_verify_err)?;
            post_conj = post_conj.and(enforce_finite_machine_formula(&f));
        }

        let mut post_seed = BTreeSet::new();
        super::symbolic_slice::collect_formula_var_names(inv_arb, &mut post_seed);
        super::symbolic_slice::collect_formula_var_names(cond_arb, &mut post_seed);
        super::symbolic_slice::collect_formula_var_names(&post_conj, &mut post_seed);
        let exit_premise =
            super::symbolic_slice::prune_premise_cone_of_influence(pre_formula, &post_seed)
                .and(inv_arb.clone())
                .and(SymFormula::Not(Box::new(cond_arb.clone())));
        let post_vc = build_validity_vc(
            &spec.name,
            "theta_postcondition",
            "postcondition: (Pre && Inv && !Cond) => Post",
            state_decls,
            exit_premise,
            post_conj,
        );
        match prover
            .verify(&post_vc)
            .map_err(|e| VerificationError::SmtError {
                solver: "z3".into(),
                details: e.to_string(),
            })? {
            SmtVerdict::Unsat => {
                report.postcondition_unsat = true;
                report.is_verified = true;
                report.elapsed_us = start.elapsed().as_micros() as u64;
                Ok(report)
            }
            SmtVerdict::Sat(model) => {
                report.postcondition_unsat = false;
                report.failed_obligation = Some(format!(
                    "{ERR_POSTCONDITION_VIOLATION}: postcondition failed on loop exit (!Cond)"
                ));
                report.counterexample = Some(model);
                report.elapsed_us = start.elapsed().as_micros() as u64;
                Ok(report)
            }
            SmtVerdict::Unknown { reason } => Err(VerificationError::SmtError {
                solver: "z3".into(),
                details: format!("Z3 unknown on postcondition obligation: {reason}"),
            }),
        }
    }

    /// Strict variant of [`Self::verify`] that converts any failed obligation directly
    /// into its corresponding `Err(VerificationError)`.
    pub fn verify_strict(
        prover: &mut Z3ProcessDriver,
        spec: &InductiveLoopSpec,
    ) -> Result<InductiveLoopReport, VerificationError> {
        Self::verify(prover, spec)?.into_result(&spec.name)
    }

    /// Extracts the `core.theta` loop from `func.body`, constructs its `InductiveLoopSpec`
    /// with exact finite machine parameter/carrier sorts, and verifies it in `O(1)` Z3 time.
    pub fn verify_wire_theta_func(
        prover: &mut Z3ProcessDriver,
        func: &WireFunc,
        invariants: &[WireExpr],
        ranking: Option<&WireExpr>,
    ) -> Result<InductiveLoopReport, VerificationError> {
        let spec = extract_inductive_spec_from_wire_func(func, invariants, ranking)?;
        Self::verify(prover, &spec)
    }

    /// Strict variant of [`Self::verify_wire_theta_func`] returning `Err(VerificationError)`
    /// when any of the 5 Hoare/termination obligations is refuted.
    pub fn verify_wire_theta_func_strict(
        prover: &mut Z3ProcessDriver,
        func: &WireFunc,
        invariants: &[WireExpr],
        ranking: Option<&WireExpr>,
    ) -> Result<InductiveLoopReport, VerificationError> {
        Self::verify_wire_theta_func(prover, func, invariants, ranking)?.into_result(&func.name)
    }
}

fn collect_mutated_outer_slots(
    expr: &WireExpr,
    outer_len: usize,
    inner_binders: usize,
    out: &mut BTreeSet<usize>,
) {
    match expr {
        WireExpr::AssignMut(target, val, body) => {
            collect_mutated_outer_slots(val, outer_len, inner_binders, out);
            let t = *target as usize;
            let total = outer_len + inner_binders;
            if t >= inner_binders && t < total {
                out.insert(total - 1 - t);
            }
            collect_mutated_outer_slots(body, outer_len, inner_binders, out);
        }
        WireExpr::Let(v, b) | WireExpr::LetMut(v, b) => {
            collect_mutated_outer_slots(v, outer_len, inner_binders, out);
            collect_mutated_outer_slots(b, outer_len, inner_binders + 1, out);
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => {
            collect_mutated_outer_slots(l, outer_len, inner_binders, out);
            collect_mutated_outer_slots(r, outer_len, inner_binders, out);
        }
        WireExpr::Gamma(c, t, e) => {
            collect_mutated_outer_slots(c, outer_len, inner_binders, out);
            collect_mutated_outer_slots(t, outer_len, inner_binders, out);
            collect_mutated_outer_slots(e, outer_len, inner_binders, out);
        }
        WireExpr::Unary(_, e)
        | WireExpr::Ret(e)
        | WireExpr::RegionScope(_, e)
        | WireExpr::FieldAccess(e, _) => {
            collect_mutated_outer_slots(e, outer_len, inner_binders, out);
        }
        WireExpr::Block(stmts)
        | WireExpr::Call(_, stmts)
        | WireExpr::RegionAlloc(_, _, stmts)
        | WireExpr::Reuse(_, _, stmts)
        | WireExpr::DialectOp { args: stmts, .. } => {
            for s in stmts {
                collect_mutated_outer_slots(s, outer_len, inner_binders, out);
            }
        }
        _ => {}
    }
}

fn eval_symbolic_wire_expr(
    expr: &WireExpr,
    env: &[WireExpr],
    depth: usize,
) -> Result<(WireExpr, Vec<WireExpr>), VerificationError> {
    if depth > 256 {
        return Err(VerificationError::SmtError {
            solver: "inductive_theta".into(),
            details: "Recursion depth exceeded while normalizing WireFunc Theta region".into(),
        });
    }
    match expr {
        WireExpr::Var(idx) => {
            let u = *idx as usize;
            if u >= env.len() {
                return Err(VerificationError::SmtError {
                    solver: "inductive_theta".into(),
                    details: format!(
                        "Unbound de Bruijn Var({idx}) at stack depth {}",
                        env.len()
                    ),
                });
            }
            Ok((env[env.len() - 1 - u].clone(), env.to_vec()))
        }
        WireExpr::FreeVar(_)
        | WireExpr::ConstU64(_)
        | WireExpr::ConstI64(_)
        | WireExpr::ConstF64(_)
        | WireExpr::ConstBool(_)
        | WireExpr::ConstUnit
        | WireExpr::StringLit(_) => Ok((expr.clone(), env.to_vec())),
        WireExpr::Dup(_) | WireExpr::Drop(_) | WireExpr::DropReuse(_) => {
            Ok((WireExpr::ConstUnit, env.to_vec()))
        }
        WireExpr::Ret(inner) | WireExpr::RegionScope(_, inner) => {
            eval_symbolic_wire_expr(inner, env, depth + 1)
        }
        WireExpr::Add(l, r) => {
            let (vl, e1) = eval_symbolic_wire_expr(l, env, depth + 1)?;
            let (vr, e2) = eval_symbolic_wire_expr(r, &e1, depth + 1)?;
            Ok((WireExpr::Add(Box::new(vl), Box::new(vr)), e2))
        }
        WireExpr::Sub(l, r) => {
            let (vl, e1) = eval_symbolic_wire_expr(l, env, depth + 1)?;
            let (vr, e2) = eval_symbolic_wire_expr(r, &e1, depth + 1)?;
            Ok((WireExpr::Sub(Box::new(vl), Box::new(vr)), e2))
        }
        WireExpr::Mul(l, r) => {
            let (vl, e1) = eval_symbolic_wire_expr(l, env, depth + 1)?;
            let (vr, e2) = eval_symbolic_wire_expr(r, &e1, depth + 1)?;
            Ok((WireExpr::Mul(Box::new(vl), Box::new(vr)), e2))
        }
        WireExpr::Le(l, r) => {
            let (vl, e1) = eval_symbolic_wire_expr(l, env, depth + 1)?;
            let (vr, e2) = eval_symbolic_wire_expr(r, &e1, depth + 1)?;
            Ok((WireExpr::Le(Box::new(vl), Box::new(vr)), e2))
        }
        WireExpr::Eq(l, r) => {
            let (vl, e1) = eval_symbolic_wire_expr(l, env, depth + 1)?;
            let (vr, e2) = eval_symbolic_wire_expr(r, &e1, depth + 1)?;
            Ok((WireExpr::Eq(Box::new(vl), Box::new(vr)), e2))
        }
        WireExpr::Binary(op, l, r) => {
            let (vl, e1) = eval_symbolic_wire_expr(l, env, depth + 1)?;
            let (vr, e2) = eval_symbolic_wire_expr(r, &e1, depth + 1)?;
            Ok((WireExpr::Binary(op.clone(), Box::new(vl), Box::new(vr)), e2))
        }
        WireExpr::Unary(op, inner) => {
            let (vi, e1) = eval_symbolic_wire_expr(inner, env, depth + 1)?;
            Ok((WireExpr::Unary(op.clone(), Box::new(vi)), e1))
        }
        WireExpr::FieldAccess(inner, f) => {
            let (vi, e1) = eval_symbolic_wire_expr(inner, env, depth + 1)?;
            Ok((WireExpr::FieldAccess(Box::new(vi), f.clone()), e1))
        }
        WireExpr::Gamma(c, t, e) => {
            let (vc, ec) = eval_symbolic_wire_expr(c, env, depth + 1)?;
            let (vt, et) = eval_symbolic_wire_expr(t, &ec, depth + 1)?;
            let (ve, ee) = eval_symbolic_wire_expr(e, &ec, depth + 1)?;
            let merged_env: Vec<WireExpr> = et
                .into_iter()
                .zip(ee)
                .map(|(a, b)| {
                    if a == b {
                        a
                    } else {
                        WireExpr::Gamma(Box::new(vc.clone()), Box::new(a), Box::new(b))
                    }
                })
                .collect();
            let res = if vt == ve {
                vt
            } else {
                WireExpr::Gamma(Box::new(vc), Box::new(vt), Box::new(ve))
            };
            Ok((res, merged_env))
        }
        WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
            let (vv, mut e1) = eval_symbolic_wire_expr(val, env, depth + 1)?;
            let base_len = e1.len();
            e1.push(vv);
            let (vb, mut e2) = eval_symbolic_wire_expr(body, &e1, depth + 1)?;
            e2.truncate(base_len);
            Ok((vb, e2))
        }
        WireExpr::AssignMut(target, val, body) => {
            let (vv, mut e1) = eval_symbolic_wire_expr(val, env, depth + 1)?;
            let u = *target as usize;
            if u >= e1.len() {
                return Err(VerificationError::SmtError {
                    solver: "inductive_theta".into(),
                    details: format!(
                        "AssignMut({target}) out of bounds at stack depth {}",
                        e1.len()
                    ),
                });
            }
            let pos = e1.len() - 1 - u;
            e1[pos] = vv;
            eval_symbolic_wire_expr(body, &e1, depth + 1)
        }
        WireExpr::Block(stmts) => {
            let mut cur_e = env.to_vec();
            let mut last = WireExpr::ConstUnit;
            for s in stmts {
                if matches!(
                    s,
                    WireExpr::Dup(_) | WireExpr::Drop(_) | WireExpr::DropReuse(_) | WireExpr::ConstUnit
                ) {
                    continue;
                }
                let (vs, ne) = eval_symbolic_wire_expr(s, &cur_e, depth + 1)?;
                last = vs;
                cur_e = ne;
            }
            Ok((last, cur_e))
        }
        WireExpr::Call(callee, args) => {
            let mut cur_e = env.to_vec();
            let mut out_args = Vec::with_capacity(args.len());
            for a in args {
                let (va, ne) = eval_symbolic_wire_expr(a, &cur_e, depth + 1)?;
                out_args.push(va);
                cur_e = ne;
            }
            Ok((WireExpr::Call(callee.clone(), out_args), cur_e))
        }
        WireExpr::DialectOp {
            dialect,
            op,
            args,
            attrs,
        } => {
            let mut cur_e = env.to_vec();
            let mut out_args = Vec::with_capacity(args.len());
            for a in args {
                let (va, ne) = eval_symbolic_wire_expr(a, &cur_e, depth + 1)?;
                out_args.push(va);
                cur_e = ne;
            }
            Ok((
                WireExpr::DialectOp {
                    dialect: dialect.clone(),
                    op: op.clone(),
                    args: out_args,
                    attrs: attrs.clone(),
                },
                cur_e,
            ))
        }
        other => Ok((other.clone(), env.to_vec())),
    }
}

fn is_direct_theta_expr(expr: &WireExpr) -> Option<&[WireExpr]> {
    match expr {
        WireExpr::Ret(inner) | WireExpr::RegionScope(_, inner) => is_direct_theta_expr(inner),
        WireExpr::Block(stmts) => {
            let meaningful: Vec<&WireExpr> = stmts
                .iter()
                .filter(|s| {
                    !matches!(
                        s,
                        WireExpr::Dup(_) | WireExpr::Drop(_) | WireExpr::DropReuse(_) | WireExpr::ConstUnit
                    )
                })
                .collect();
            if meaningful.len() == 1 {
                is_direct_theta_expr(meaningful[0])
            } else {
                None
            }
        }
        WireExpr::DialectOp {
            dialect, op, args, ..
        } if dialect == "core" && op == "theta" => Some(args.as_slice()),
        _ => None,
    }
}

fn expr_contains_core_theta(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::DialectOp {
            dialect, op, args, ..
        } => (dialect == "core" && op == "theta") || args.iter().any(expr_contains_core_theta),
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r)
        | WireExpr::Let(l, r)
        | WireExpr::LetMut(l, r)
        | WireExpr::AssignMut(_, l, r) => {
            expr_contains_core_theta(l) || expr_contains_core_theta(r)
        }
        WireExpr::Gamma(c, t, e) => {
            expr_contains_core_theta(c)
                || expr_contains_core_theta(t)
                || expr_contains_core_theta(e)
        }
        WireExpr::Unary(_, e)
        | WireExpr::Ret(e)
        | WireExpr::RegionScope(_, e)
        | WireExpr::FieldAccess(e, _) => expr_contains_core_theta(e),
        WireExpr::Block(stmts)
        | WireExpr::Call(_, stmts)
        | WireExpr::RegionAlloc(_, _, stmts)
        | WireExpr::Reuse(_, _, stmts) => stmts.iter().any(expr_contains_core_theta),
        _ => false,
    }
}

type DescendedTheta<'a> = (&'a [WireExpr], Option<(&'a WireExpr, bool)>);

fn descend_to_theta<'a>(
    expr: &'a WireExpr,
    sym_stack: &mut Vec<WireExpr>,
) -> Result<Option<DescendedTheta<'a>>, VerificationError> {
    if let Some(theta_args) = is_direct_theta_expr(expr) {
        return Ok(Some((theta_args, None)));
    }
    match expr {
        WireExpr::Ret(inner) | WireExpr::RegionScope(_, inner) => {
            descend_to_theta(inner, sym_stack)
        }
        WireExpr::Block(stmts) => {
            let meaningful: Vec<&WireExpr> = stmts
                .iter()
                .filter(|s| {
                    !matches!(
                        s,
                        WireExpr::Dup(_) | WireExpr::Drop(_) | WireExpr::DropReuse(_) | WireExpr::ConstUnit
                    )
                })
                .collect();
            if meaningful.is_empty() {
                return Ok(None);
            }
            for idx in 0..meaningful.len() {
                let s = meaningful[idx];
                if idx + 1 == meaningful.len() {
                    return descend_to_theta(s, sym_stack);
                }
                if let Some(theta_args) = is_direct_theta_expr(s) {
                    return Ok(Some((
                        theta_args,
                        Some((meaningful[meaningful.len() - 1], false)),
                    )));
                }
                if expr_contains_core_theta(s) {
                    return Ok(None);
                }
                let (_, updated) = eval_symbolic_wire_expr(s, sym_stack, 0)?;
                *sym_stack = updated;
            }
            Ok(None)
        }
        WireExpr::Let(val, tail) | WireExpr::LetMut(val, tail) => {
            if let Some(theta_args) = is_direct_theta_expr(val) {
                return Ok(Some((theta_args, Some((tail.as_ref(), true)))));
            }
            if !expr_contains_core_theta(val) {
                let (v_eval, mut updated) = eval_symbolic_wire_expr(val, sym_stack, 0)?;
                updated.push(v_eval);
                *sym_stack = updated;
                return descend_to_theta(tail, sym_stack);
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

fn find_state_type_from_named_peers(
    expr: &WireExpr,
    state_name: &str,
    param_type_map: &std::collections::BTreeMap<String, String>,
) -> Option<String> {
    let peer_ty = |e: &WireExpr| -> Option<String> {
        match e {
            WireExpr::FreeVar(n) => param_type_map.get(n).cloned(),
            WireExpr::ConstU64(_) => Some("u64".into()),
            WireExpr::ConstF64(_) => Some("f64".into()),
            WireExpr::ConstBool(_) => Some("bool".into()),
            _ => None,
        }
    };
    match expr {
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => {
            if matches!(l.as_ref(), WireExpr::FreeVar(n) if n == state_name) {
                if let Some(t) = peer_ty(r) {
                    return Some(t);
                }
            }
            if matches!(r.as_ref(), WireExpr::FreeVar(n) if n == state_name) {
                if let Some(t) = peer_ty(l) {
                    return Some(t);
                }
            }
            find_state_type_from_named_peers(l, state_name, param_type_map)
                .or_else(|| find_state_type_from_named_peers(r, state_name, param_type_map))
        }
        WireExpr::Gamma(c, t, e) => {
            find_state_type_from_named_peers(c, state_name, param_type_map)
                .or_else(|| find_state_type_from_named_peers(t, state_name, param_type_map))
                .or_else(|| find_state_type_from_named_peers(e, state_name, param_type_map))
        }
        WireExpr::Unary(_, inner) | WireExpr::Ret(inner) => {
            find_state_type_from_named_peers(inner, state_name, param_type_map)
        }
        WireExpr::Call(callee, args) => {
            for (arg_i, a) in args.iter().enumerate() {
                if matches!(a, WireExpr::FreeVar(n) if n == state_name) {
                    match callee.as_str() {
                        "abs_f32" | "min_f32" | "max_f32" | "floor_f32" | "fma_f32"
                        | "sqrt_f32" | "rsqrt_f32" | "sin_f32" | "cos_f32" | "exp_f32"
                        | "f32_to_f64" | "f32_to_u32_sat" | "f32_to_u64_sat" | "f32_to_i64_sat"
                        | "pack_bgra8_f32" => return Some("f32".into()),
                        "abs_f64" | "min_f64" | "max_f64" | "floor_f64" | "fma_f64"
                        | "sqrt_f64" | "rsqrt_f64" | "sin_f64" | "cos_f64" | "exp_f64"
                        | "f64_to_f32" | "f64_to_u32_sat" | "f64_to_u64_sat" | "f64_to_i64_sat" => {
                            return Some("f64".into());
                        }
                        "slice_load_f32" | "slice_load_f64" | "u64_to_f32" | "u64_to_f64"
                        | "u64_to_u32" | "u64_to_i64"
                        | "mem_load_u64" | "mem_load_f64" | "mem_load_f32"
                        | "mem_load_u8" | "wasm_mem_load_u8" => {
                            return Some("u64".into());
                        }
                        "mem_store_f64" => {
                            return Some(if arg_i == 0 { "u64" } else { "f64" }.into());
                        }
                        "mem_store_f32" => {
                            return Some(if arg_i == 0 { "u64" } else { "f32" }.into());
                        }
                        "u32_to_f32" | "u32_to_f64" | "u32_to_u64" | "u32_to_i64" => {
                            return Some("u32".into());
                        }
                        "i64_to_f64" | "i64_to_f32" | "i64_to_i32" | "i64_to_u64" => {
                            return Some("i64".into());
                        }
                        "i32_to_i64" | "i32_to_f64" | "i32_to_f32" => {
                            return Some("i32".into());
                        }
                        _ => {}
                    }
                }
            }
            args.iter()
                .find_map(|a| find_state_type_from_named_peers(a, state_name, param_type_map))
        }
        WireExpr::Block(args) | WireExpr::DialectOp { args, .. } => args
            .iter()
            .find_map(|a| find_state_type_from_named_peers(a, state_name, param_type_map)),
        _ => None,
    }
}

fn expr_returns_f32_intrinsic(expr: &WireExpr) -> bool {
    match expr {
        WireExpr::Call(callee, _) => matches!(
            callee.as_str(),
            "abs_f32"
                | "min_f32"
                | "max_f32"
                | "floor_f32"
                | "fma_f32"
                | "sqrt_f32"
                | "rsqrt_f32"
                | "sin_f32"
                | "cos_f32"
                | "exp_f32"
                | "f64_to_f32"
                | "i64_to_f32"
                | "i32_to_f32"
                | "u32_to_f32"
                | "u64_to_f32"
                | "slice_load_f32"
                | "mem_load_f32"
                | "mem_store_f32"
        ),
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Binary(_, l, r) => expr_returns_f32_intrinsic(l) || expr_returns_f32_intrinsic(r),
        WireExpr::Unary(_, e) | WireExpr::Ret(e) | WireExpr::RegionScope(_, e) => {
            expr_returns_f32_intrinsic(e)
        }
        WireExpr::Gamma(_, t, e) => expr_returns_f32_intrinsic(t) || expr_returns_f32_intrinsic(e),
        _ => false,
    }
}

#[allow(clippy::too_many_arguments)]
fn infer_symbolic_state_type(
    state_name: &str,
    init_expr: &WireExpr,
    cond_expr: &WireExpr,
    step_expr: &WireExpr,
    post_exprs: &[WireExpr],
    exit_ret_expr: &WireExpr,
    param_types: &[String],
    param_type_map: &std::collections::BTreeMap<String, String>,
    ret_type: &str,
) -> String {
    let base_ret = ret_type.split('@').next().unwrap_or(ret_type).trim();
    match init_expr {
        WireExpr::ConstU64(_) => return "u64".to_string(),
        WireExpr::ConstF64(_) => {
            if expr_returns_f32_intrinsic(step_expr)
                || find_state_type_from_named_peers(step_expr, state_name, param_type_map)
                    .as_deref()
                    == Some("f32")
                || find_state_type_from_named_peers(cond_expr, state_name, param_type_map)
                    .as_deref()
                    == Some("f32")
                || (base_ret == "f32"
                    && matches!(exit_ret_expr, WireExpr::FreeVar(n) if n == state_name))
            {
                return "f32".to_string();
            }
            return "f64".to_string();
        }
        WireExpr::ConstBool(_) => return "bool".to_string(),
        WireExpr::FreeVar(n) => {
            if let Some(pty) = param_type_map.get(n) {
                return pty.clone();
            }
        }
        _ => {}
    }

    if let Some(inferred) = find_state_type_from_named_peers(cond_expr, state_name, param_type_map)
        .or_else(|| find_state_type_from_named_peers(step_expr, state_name, param_type_map))
        .or_else(|| {
            post_exprs
                .iter()
                .find_map(|p| find_state_type_from_named_peers(p, state_name, param_type_map))
        })
    {
        return inferred;
    }

    let base_ret = ret_type.split('@').next().unwrap_or(ret_type).trim();
    if base_ret != "unit" && matches!(exit_ret_expr, WireExpr::FreeVar(n) if n == state_name) {
        return base_ret.to_string();
    }

    if !param_types.is_empty()
        && param_types
            .iter()
            .all(|t| matches!(t.trim(), "u64" | "usize"))
    {
        "u64".to_string()
    } else {
        "i64".to_string()
    }
}

fn extract_inductive_spec_from_wire_func(
    func: &WireFunc,
    invariants: &[WireExpr],
    ranking: Option<&WireExpr>,
) -> Result<InductiveLoopSpec, VerificationError> {
    let params: Vec<(String, String)> = func
        .params
        .iter()
        .enumerate()
        .map(|(i, ty)| (format!("v_{}", i + 1), ty.clone()))
        .collect();
    let mut param_type_map = std::collections::BTreeMap::new();
    for (pname, pty) in &params {
        param_type_map.insert(pname.clone(), pty.clone());
    }

    let entry_stack: Vec<WireExpr> = params
        .iter()
        .map(|(pname, _)| WireExpr::FreeVar(pname.clone()))
        .collect();
    let mut sym_stack = entry_stack.clone();

    let Some((theta_args, post_tail)) = descend_to_theta(&func.body, &mut sym_stack)? else {
        return Err(VerificationError::SmtError {
            solver: "inductive_theta".into(),
            details: format!(
                "Function '{}' body does not contain a top-level core.theta loop region",
                func.name
            ),
        });
    };

    if theta_args.len() < 2 {
        return Err(VerificationError::SmtError {
            solver: "inductive_theta".into(),
            details: format!(
                "Function '{}' has malformed core.theta node (expected >= 2 args, found {})",
                func.name,
                theta_args.len()
            ),
        });
    }

    let k = theta_args.len() - 2;
    let raw_init_exprs = &theta_args[..k];
    let raw_cond_expr = &theta_args[k];
    let raw_step_expr = &theta_args[k + 1];

    let mut carrier_inits = Vec::with_capacity(k);
    for ie in raw_init_exprs {
        let (vi, next_s) = eval_symbolic_wire_expr(ie, &sym_stack, 0)?;
        carrier_inits.push(vi);
        sym_stack = next_s;
    }

    let outer_len = sym_stack.len();
    let mut mut_set = BTreeSet::new();
    collect_mutated_outer_slots(raw_step_expr, outer_len, k, &mut mut_set);
    let mut_positions: Vec<usize> = mut_set.into_iter().collect();

    if k == 0 && mut_positions.is_empty() {
        return Err(VerificationError::SmtError {
            solver: "inductive_theta".into(),
            details: format!(
                "Function '{}' core.theta loop has 0 state carriers",
                func.name
            ),
        });
    }

    let mut body_stack = sym_stack.clone();
    for (mi, &pos) in mut_positions.iter().enumerate() {
        body_stack[pos] = WireExpr::FreeVar(format!("m_{mi}"));
    }
    for ci in 0..k {
        body_stack.push(WireExpr::FreeVar(format!("c_{ci}")));
    }

    let (clean_cond, cond_stack) = eval_symbolic_wire_expr(raw_cond_expr, &body_stack, 0)?;
    let (step_ret, stepped_stack) = eval_symbolic_wire_expr(raw_step_expr, &cond_stack, 0)?;

    let carrier_steps: Vec<WireExpr> = match &step_ret {
        WireExpr::DialectOp {
            dialect: sd,
            op: sop,
            args: tuple_steps,
            ..
        } if sd == "core" && sop == "tuple" && tuple_steps.len() == k => tuple_steps.clone(),
        _ if k == 1 => vec![step_ret.clone()],
        _ if k == 0 => Vec::new(),
        _ => {
            let mut steps: Vec<WireExpr> =
                (0..k).map(|ci| WireExpr::FreeVar(format!("c_{ci}"))).collect();
            steps[k - 1] = step_ret.clone();
            steps
        }
    };

    let mut exit_stack = sym_stack.clone();
    for (mi, &pos) in mut_positions.iter().enumerate() {
        exit_stack[pos] = WireExpr::FreeVar(format!("m_{mi}"));
    }
    let theta_exit_val = if k > 0 {
        WireExpr::FreeVar(format!("c_{}", k - 1))
    } else {
        WireExpr::ConstUnit
    };
    let exit_ret_expr = if let Some((tail_expr, pushes_loop_binder)) = post_tail {
        if pushes_loop_binder {
            exit_stack.push(theta_exit_val);
        }
        let (ret_e, _) = eval_symbolic_wire_expr(tail_expr, &exit_stack, 0)?;
        ret_e
    } else {
        theta_exit_val
    };

    let preconditions: Vec<WireExpr> = func
        .requires
        .iter()
        .map(|req| eval_symbolic_wire_expr(req, &entry_stack, 0).map(|(e, _)| e))
        .collect::<Result<Vec<_>, _>>()?;

    let postconditions: Vec<WireExpr> = func
        .ensures
        .iter()
        .map(|ens| {
            let (eval_ens, _) = eval_symbolic_wire_expr(ens, &entry_stack, 0)?;
            Ok(replace_free_var_expr(&eval_ens, "ret", &exit_ret_expr))
        })
        .collect::<Result<Vec<_>, VerificationError>>()?;

    let mut state_vars = Vec::with_capacity(k + mut_positions.len());
    for ci in 0..k {
        let cname = format!("c_{ci}");
        let cty = infer_symbolic_state_type(
            &cname,
            &carrier_inits[ci],
            &clean_cond,
            &carrier_steps[ci],
            &postconditions,
            &exit_ret_expr,
            &func.params,
            &param_type_map,
            &func.ret_type,
        );
        state_vars.push(InductiveStateVar {
            name: cname,
            ty: cty,
            init: carrier_inits[ci].clone(),
            step: carrier_steps[ci].clone(),
        });
    }
    for (mi, &pos) in mut_positions.iter().enumerate() {
        let mname = format!("m_{mi}");
        let minit = sym_stack[pos].clone();
        let mstep = stepped_stack[pos].clone();
        let mty = infer_symbolic_state_type(
            &mname,
            &minit,
            &clean_cond,
            &mstep,
            &postconditions,
            &exit_ret_expr,
            &func.params,
            &param_type_map,
            &func.ret_type,
        );
        state_vars.push(InductiveStateVar {
            name: mname,
            ty: mty,
            init: minit,
            step: mstep,
        });
    }

    Ok(InductiveLoopSpec {
        name: func.name.clone(),
        params,
        state_vars,
        preconditions,
        cond: clean_cond,
        invariants: invariants.to_vec(),
        ranking_measure: ranking.cloned(),
        postconditions,
    })
}
