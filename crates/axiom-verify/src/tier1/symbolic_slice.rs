#![forbid(unsafe_code)]

//! AXIOM v3.0 Pillar 1B: Symbolic Multi-Gigabyte ECS Slice Arena Verifier.
//!
//! Lifts the fixed `LINEAR_MEM_MAX_WORDS = 65_536` (`512 KiB`) word-buffer ceiling so
//! parameterized GPU/host ECS Structure-of-Arrays (SoA) slices (`268,435,456` `f64`s = `2 GiB`,
//! `1,073,741,824` `f32`s = `4 GiB`, etc.) are proven safe in `O(1)` Z3 time (`< 100 ms`):
//! 1. Mutable Value Semantics (MVS) Exclusive Mutable Aliasing check
//! 2. Exact 128-bit widened `u64` byte-capacity non-overflow (`len_var * elem_bytes <= u64::MAX`)
//! 3. Symbolic `QF_AUFBV` / `QF_ABVFP` bounds safety (`Pre && PathGuard => bvult(index, len_var)`)
//! 4. IEEE-754 `NaN`/`Inf`-freedom (`ERR_FLOAT_NAN_OR_INF`) on `f32`/`f64` slice writes
//! 5. `verify_inductive_ecs_sweep`: composes `InductiveThetaVerifier` + `SymbolicSliceVerifier`

use super::counterexample::format_expr_to_string;
use super::inductive_theta::{
    bind_free_vars_to_debruijn, build_sat_smt_script, build_validity_vc,
    enforce_finite_machine_formula, enforce_finite_machine_term, exact_machine_sort_for_type,
    fp_is_finite_sym_formula, sanitize_smt_ident, InductiveLoopReport, InductiveLoopSpec,
    InductiveThetaVerifier,
};
use super::smt::{SmtModel, SmtValue, SmtVerdict, Z3ProcessDriver};
use super::vcgen::{
    collect_formula_uf_decls, serialize_formula, DijkstraWpEngine, SmtLogic, SmtSort, SymFormula,
    SymTerm, VcError,
};
use crate::error::{
    VerificationError, ERR_BUFFER_OUT_OF_BOUNDS, ERR_FLOAT_NAN_OR_INF, ERR_PRECONDITION_VIOLATION,
    ERR_VACUOUS_PRECONDITION,
};
use axiom_codec::wire::ast::WireExpr;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

/// Returns the canonical byte width for an AXIOM scalar element type.
pub fn elem_byte_width_for_type(elem_ty: &str) -> Option<u64> {
    match elem_ty.trim() {
        "u8" | "i8" | "bool" => Some(1),
        "u16" | "i16" => Some(2),
        "u32" | "i32" | "f32" => Some(4),
        "u64" | "i64" | "f64" | "usize" | "isize" => Some(8),
        _ => None,
    }
}

/// Parameterized multi-gigabyte ECS / GPU slice descriptor.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolicSliceBinding {
    pub slice_name: String,
    pub elem_ty: String,
    pub elem_bytes: u64,
    pub len_var: String,
    pub max_capacity_elements: u64,
    pub mutable: bool,
}

impl SymbolicSliceBinding {
    pub fn new(
        slice_name: impl Into<String>,
        elem_ty: impl Into<String>,
        elem_bytes: u64,
        len_var: impl Into<String>,
        max_capacity_elements: u64,
        mutable: bool,
    ) -> Self {
        Self {
            slice_name: slice_name.into(),
            elem_ty: elem_ty.into(),
            elem_bytes,
            len_var: len_var.into(),
            max_capacity_elements,
            mutable,
        }
    }

    pub fn read_only(
        slice_name: impl Into<String>,
        elem_ty: impl Into<String>,
        len_var: impl Into<String>,
        max_capacity_elements: u64,
    ) -> Self {
        let ty_s = elem_ty.into();
        let bytes = elem_byte_width_for_type(&ty_s).unwrap_or(8);
        Self::new(slice_name, ty_s, bytes, len_var, max_capacity_elements, false)
    }

    pub fn mutable(
        slice_name: impl Into<String>,
        elem_ty: impl Into<String>,
        len_var: impl Into<String>,
        max_capacity_elements: u64,
    ) -> Self {
        let ty_s = elem_ty.into();
        let bytes = elem_byte_width_for_type(&ty_s).unwrap_or(8);
        Self::new(slice_name, ty_s, bytes, len_var, max_capacity_elements, true)
    }
}

/// Symbolic read or write operation against a declared [`SymbolicSliceBinding`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolicSliceAccess {
    pub slice_name: String,
    pub index: WireExpr,
    pub path_guard: Option<WireExpr>,
    pub is_write: bool,
    pub write_val: Option<WireExpr>,
}

impl SymbolicSliceAccess {
    pub fn read(slice_name: impl Into<String>, index: WireExpr) -> Self {
        Self {
            slice_name: slice_name.into(),
            index,
            path_guard: None,
            is_write: false,
            write_val: None,
        }
    }

    pub fn write(slice_name: impl Into<String>, index: WireExpr, write_val: WireExpr) -> Self {
        Self {
            slice_name: slice_name.into(),
            index,
            path_guard: None,
            is_write: true,
            write_val: Some(write_val),
        }
    }

    pub fn with_guard(mut self, guard: WireExpr) -> Self {
        self.path_guard = Some(guard);
        self
    }
}

/// Complete specification for a parameterized multi-gigabyte ECS / SIMT slice kernel.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolicSliceKernelSpec {
    pub kernel_name: String,
    pub params: Vec<(String, String)>,
    pub slices: Vec<SymbolicSliceBinding>,
    /// Optional explicit backing-buffer mapping (`slice_name -> backing_buffer_id`) used to
    /// enforce MVS Exclusive Mutable Aliasing across distinct slice views.
    #[serde(default)]
    pub buffer_aliases: BTreeMap<String, String>,
    pub preconditions: Vec<WireExpr>,
    pub accesses: Vec<SymbolicSliceAccess>,
}

impl SymbolicSliceKernelSpec {
    pub fn new(
        kernel_name: impl Into<String>,
        params: Vec<(String, String)>,
        slices: Vec<SymbolicSliceBinding>,
        preconditions: Vec<WireExpr>,
        accesses: Vec<SymbolicSliceAccess>,
    ) -> Self {
        Self {
            kernel_name: kernel_name.into(),
            params,
            slices,
            buffer_aliases: BTreeMap::new(),
            preconditions,
            accesses,
        }
    }

    pub fn with_buffer_alias(
        mut self,
        slice_name: impl Into<String>,
        backing_buffer: impl Into<String>,
    ) -> Self {
        self.buffer_aliases
            .insert(slice_name.into(), backing_buffer.into());
        self
    }
}

/// Structured verification report for [`SymbolicSliceVerifier`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SymbolicSliceReport {
    pub kernel_name: String,
    pub is_verified: bool,
    pub mvs_exclusivity_ok: bool,
    pub non_vacuity_sat: bool,
    pub byte_size_no_overflow_unsat: bool,
    pub bounds_safety_unsat: bool,
    pub float_nan_inf_free_unsat: bool,
    pub checked_slices: usize,
    pub checked_accesses: usize,
    pub max_verified_slice_bytes: u64,
    pub failed_obligation: Option<String>,
    pub offending_slice: Option<String>,
    pub offending_access_index: Option<usize>,
    /// Concrete `(index_val, len_val)` extracted from the Z3 model when an OOB access is found.
    pub concrete_oob_witness: Option<(u64, u64)>,
    pub counterexample: Option<SmtModel>,
    pub elapsed_us: u64,
}

impl SymbolicSliceReport {
    /// Returns the standardized AXIOM diagnostic code (`ERR_*`) if verification failed.
    pub fn error_code(&self) -> Option<&'static str> {
        let failed = self.failed_obligation.as_deref()?;
        if failed.contains(ERR_VACUOUS_PRECONDITION) {
            Some(ERR_VACUOUS_PRECONDITION)
        } else if failed.contains(ERR_BUFFER_OUT_OF_BOUNDS) {
            Some(ERR_BUFFER_OUT_OF_BOUNDS)
        } else if failed.contains(ERR_FLOAT_NAN_OR_INF) {
            Some(ERR_FLOAT_NAN_OR_INF)
        } else {
            Some(ERR_PRECONDITION_VIOLATION)
        }
    }

    /// Converts a failed `SymbolicSliceReport` into its typed [`VerificationError`].
    pub fn to_verification_error(&self) -> Option<VerificationError> {
        if self.is_verified {
            return None;
        }
        let failed = self
            .failed_obligation
            .clone()
            .unwrap_or_else(|| "symbolic_slice_failure".into());
        let cex_json = self
            .counterexample
            .as_ref()
            .and_then(|m| serde_json::to_value(&m.assignments).ok())
            .unwrap_or(serde_json::Value::Null);

        match self.error_code() {
            Some(ERR_VACUOUS_PRECONDITION) => Some(VerificationError::VacuousPrecondition {
                function_name: self.kernel_name.clone(),
                reason: failed,
            }),
            Some(ERR_BUFFER_OUT_OF_BOUNDS) => Some(VerificationError::BufferOutOfBounds {
                function_name: self.kernel_name.clone(),
                violated_clause: failed,
                counterexample_model: cex_json,
            }),
            Some(ERR_FLOAT_NAN_OR_INF) => Some(VerificationError::FloatNanOrInf {
                function_name: self.kernel_name.clone(),
                violated_clause: failed,
                counterexample_model: cex_json,
            }),
            _ => Some(VerificationError::PreconditionViolation {
                function_name: self.kernel_name.clone(),
                clause: self
                    .offending_slice
                    .clone()
                    .unwrap_or_else(|| "mvs_exclusivity".into()),
                message: failed,
            }),
        }
    }

    /// Consumes the report, returning `Ok(self)` if verified or `Err(VerificationError)` if refuted.
    pub fn into_result(self) -> Result<Self, VerificationError> {
        if let Some(err) = self.to_verification_error() {
            Err(err)
        } else {
            Ok(self)
        }
    }
}

/// Combined specification for an `O(1)` inductive open-world ECS sweep over symbolic slices.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InductiveEcsSweepSpec {
    pub loop_spec: InductiveLoopSpec,
    pub slice_spec: SymbolicSliceKernelSpec,
}

/// Combined verification report for [`verify_inductive_ecs_sweep`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct InductiveEcsSweepReport {
    pub is_verified: bool,
    pub loop_report: InductiveLoopReport,
    pub slice_report: Option<SymbolicSliceReport>,
    pub total_elapsed_us: u64,
}

impl InductiveEcsSweepReport {
    pub fn into_result(self, sweep_name: &str) -> Result<Self, VerificationError> {
        if !self.loop_report.is_verified {
            if let Some(err) = self.loop_report.to_verification_error(sweep_name) {
                return Err(err);
            }
        }
        if let Some(ref sr) = self.slice_report {
            if !sr.is_verified {
                if let Some(err) = sr.to_verification_error() {
                    return Err(err);
                }
            }
        }
        Ok(self)
    }
}

fn vc_err_to_slice_err(e: VcError) -> VerificationError {
    VerificationError::SmtError {
        solver: "symbolic_slice_vcgen".into(),
        details: e.to_string(),
    }
}

fn extract_u64_from_model(model: &SmtModel, var_name: &str) -> Option<u64> {
    match model.assignments.get(var_name)? {
        SmtValue::BitVec { val, .. } => Some(*val),
        SmtValue::Int(n) => Some(*n as u64),
        _ => None,
    }
}

fn flatten_conjuncts<'a>(f: &'a SymFormula, out: &mut Vec<&'a SymFormula>) {
    match f {
        SymFormula::True => {}
        SymFormula::And(cs) => {
            for c in cs {
                flatten_conjuncts(c, out);
            }
        }
        other => out.push(other),
    }
}

/// Sound cone-of-influence pruning on a known-satisfiable `premise`: retains every
/// conjunct transitively sharing at least one variable with `seed_vars`.
pub(crate) fn prune_premise_cone_of_influence(
    satisfiable_premise: &SymFormula,
    seed_vars: &BTreeSet<String>,
) -> SymFormula {
    let mut clauses = Vec::new();
    flatten_conjuncts(satisfiable_premise, &mut clauses);
    let clause_vars: Vec<BTreeSet<String>> = clauses
        .iter()
        .map(|c| {
            let mut s = BTreeSet::new();
            collect_formula_var_names(c, &mut s);
            s
        })
        .collect();

    let mut active_vars = seed_vars.clone();
    let mut kept = vec![false; clauses.len()];
    loop {
        let mut changed = false;
        for (i, cv) in clause_vars.iter().enumerate() {
            if !kept[i] && (cv.is_empty() || cv.iter().any(|v| active_vars.contains(v))) {
                kept[i] = true;
                for v in cv {
                    if active_vars.insert(v.clone()) {
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut result = SymFormula::True;
    for (i, c) in clauses.into_iter().enumerate() {
        if kept[i] {
            result = result.and(c.clone());
        }
    }
    result
}

fn count_term_arith_ops(t: &SymTerm) -> usize {
    match t {
        SymTerm::Add(l, r) | SymTerm::Sub(l, r) | SymTerm::Mul(l, r) | SymTerm::Div(l, r) => {
            1 + count_term_arith_ops(l) + count_term_arith_ops(r)
        }
        SymTerm::Neg(e) | SymTerm::BitNot(e) => count_term_arith_ops(e),
        SymTerm::Ite(_, t1, t2) => 2 + count_term_arith_ops(t1) + count_term_arith_ops(t2),
        SymTerm::FuncApp(_, args, _) => args.iter().map(count_term_arith_ops).sum(),
        _ => 0,
    }
}

fn collect_divisors_and_muls<'a>(
    t: &'a SymTerm,
    divisors: &mut Vec<&'a SymTerm>,
    muls: &mut Vec<(&'a SymTerm, &'a SymTerm)>,
) {
    match t {
        SymTerm::Div(l, r) => {
            divisors.push(r.as_ref());
            collect_divisors_and_muls(l, divisors, muls);
            collect_divisors_and_muls(r, divisors, muls);
        }
        SymTerm::Mul(l, r) => {
            muls.push((l.as_ref(), r.as_ref()));
            collect_divisors_and_muls(l, divisors, muls);
            collect_divisors_and_muls(r, divisors, muls);
        }
        SymTerm::Add(l, r) | SymTerm::Sub(l, r) => {
            collect_divisors_and_muls(l, divisors, muls);
            collect_divisors_and_muls(r, divisors, muls);
        }
        SymTerm::Neg(e) => collect_divisors_and_muls(e, divisors, muls),
        SymTerm::Ite(_, t1, t2) => {
            collect_divisors_and_muls(t1, divisors, muls);
            collect_divisors_and_muls(t2, divisors, muls);
        }
        _ => {}
    }
}

fn fp_const_sym(val: f64, fp_sort: SmtSort) -> SymTerm {
    if fp_sort == SmtSort::Float32 {
        let bits = (val as f32).to_bits();
        SymTerm::FuncApp(format!("__fp32_const:{bits:08x}"), Vec::new(), SmtSort::Float32)
    } else {
        let bits = val.to_bits();
        SymTerm::FuncApp(format!("__fp64_const:{bits:016x}"), Vec::new(), SmtSort::Float64)
    }
}

/// Sound under-approximation hazard probes: checks whether Z3 immediately finds a
/// concrete `NaN`/`Inf` model at zero-divisor (`denom == 0.0`) or overflow thresholds
/// before launching full IEEE-754 significand bit-blasting.
fn probe_float_hazard_witness(
    prover: &mut Z3ProcessDriver,
    decls: &[(String, SmtSort)],
    premise: &SymFormula,
    conclusion: &SymFormula,
    val_term: &SymTerm,
    fp_sort: SmtSort,
) -> Result<Option<SmtVerdict>, VerificationError> {
    let mut divisors = Vec::new();
    let mut muls = Vec::new();
    collect_divisors_and_muls(val_term, &mut divisors, &mut muls);
    if divisors.is_empty() && muls.is_empty() {
        return Ok(None);
    }

    let neg_goal = SymFormula::Not(Box::new(conclusion.clone()));
    let zero_fp = fp_const_sym(0.0, fp_sort);

    for denom in divisors {
        let probe = premise
            .clone()
            .and(SymFormula::Eq(denom.clone(), zero_fp.clone()))
            .and(neg_goal.clone());
        let script = build_sat_smt_script(SmtLogic::All, decls, &probe);
        if let Ok(SmtVerdict::Sat(model)) = prover.check_sat_raw_script(&script) {
            return Ok(Some(SmtVerdict::Sat(model)));
        }
    }

    let ovf_thresh = if fp_sort == SmtSort::Float32 {
        fp_const_sym(1.0e20, SmtSort::Float32)
    } else {
        fp_const_sym(1.0e160, SmtSort::Float64)
    };
    for (lhs, rhs) in muls {
        let probe = premise
            .clone()
            .and(SymFormula::Ge(lhs.clone(), ovf_thresh.clone()))
            .and(SymFormula::Ge(rhs.clone(), ovf_thresh.clone()))
            .and(neg_goal.clone());
        let script = build_sat_smt_script(SmtLogic::All, decls, &probe);
        if let Ok(SmtVerdict::Sat(model)) = prover.check_sat_raw_script(&script) {
            return Ok(Some(SmtVerdict::Sat(model)));
        }
    }

    Ok(None)
}

const MAX_SLICE_CACHE_ENTRIES: usize = 4096;

fn certified_sat_component_cache() -> &'static std::sync::Mutex<BTreeSet<[u8; 32]>> {
    static CACHE: std::sync::OnceLock<std::sync::Mutex<BTreeSet<[u8; 32]>>> =
        std::sync::OnceLock::new();
    CACHE.get_or_init(|| std::sync::Mutex::new(BTreeSet::new()))
}

fn certified_unsat_fp_script_cache() -> &'static std::sync::Mutex<BTreeSet<[u8; 32]>> {
    static CACHE: std::sync::OnceLock<std::sync::Mutex<BTreeSet<[u8; 32]>>> =
        std::sync::OnceLock::new();
    CACHE.get_or_init(|| std::sync::Mutex::new(BTreeSet::new()))
}

/// Checks satisfiability of a conjunction by partitioning into variable-disjoint connected
/// components (preserving 100% logical equivalence when no uninterpreted functions appear)
/// and caching Z3-certified alpha-normalized component digests.
pub(crate) fn check_conjunction_sat_partitioned(
    prover: &mut Z3ProcessDriver,
    decls: &[(String, SmtSort)],
    conjunction: &SymFormula,
) -> Result<SmtVerdict, VerificationError> {
    if *conjunction == SymFormula::True {
        return Ok(SmtVerdict::Sat(SmtModel::default()));
    }
    if *conjunction == SymFormula::False {
        return Ok(SmtVerdict::Unsat);
    }

    let uf_decls = collect_formula_uf_decls(conjunction);
    if !uf_decls.is_empty() {
        let script = build_sat_smt_script(SmtLogic::QfBv, decls, conjunction);
        return prover
            .check_sat_raw_script(&script)
            .map_err(|e| VerificationError::SmtError {
                solver: "z3".into(),
                details: e.to_string(),
            });
    }

    let mut clauses = Vec::new();
    flatten_conjuncts(conjunction, &mut clauses);
    if clauses.is_empty() {
        return Ok(SmtVerdict::Sat(SmtModel::default()));
    }
    if clauses.iter().any(|c| **c == SymFormula::False) {
        return Ok(SmtVerdict::Unsat);
    }

    let clause_vars: Vec<BTreeSet<String>> = clauses
        .iter()
        .map(|c| {
            let mut s = BTreeSet::new();
            collect_formula_var_names(c, &mut s);
            s
        })
        .collect();

    let sort_lookup: BTreeMap<&str, SmtSort> =
        decls.iter().map(|(n, s)| (n.as_str(), *s)).collect();
    let mut visited = vec![false; clauses.len()];

    for start_idx in 0..clauses.len() {
        if visited[start_idx] {
            continue;
        }
        visited[start_idx] = true;
        let mut comp_indices = vec![start_idx];
        let mut comp_vars = clause_vars[start_idx].clone();

        if !comp_vars.is_empty() {
            loop {
                let mut added = false;
                for j in (start_idx + 1)..clauses.len() {
                    if !visited[j] && clause_vars[j].iter().any(|v| comp_vars.contains(v)) {
                        visited[j] = true;
                        comp_indices.push(j);
                        for v in &clause_vars[j] {
                            comp_vars.insert(v.clone());
                        }
                        added = true;
                    }
                }
                if !added {
                    break;
                }
            }
        }

        let mut comp_formula = SymFormula::True;
        for &ci in &comp_indices {
            comp_formula = comp_formula.and(clauses[ci].clone());
        }

        let mut seen_order = BTreeSet::new();
        let mut ordered_vars = Vec::new();
        collect_formula_vars_ordered(&comp_formula, &mut seen_order, &mut ordered_vars);

        let mut fwd_map = BTreeMap::new();
        let mut alpha_decls = Vec::with_capacity(ordered_vars.len());
        for (vi, orig_name) in ordered_vars.iter().enumerate() {
            if let Some(&vsort) = sort_lookup.get(orig_name.as_str()) {
                let alpha = format!("__nv_a{vi}");
                fwd_map.insert(orig_name.clone(), alpha.clone());
                alpha_decls.push((alpha, vsort));
            }
        }
        let alpha_comp = rename_vars_in_formula(&comp_formula, &fwd_map);
        let script = build_sat_smt_script(SmtLogic::QfBv, &alpha_decls, &alpha_comp);
        let digest = *blake3::hash(script.as_bytes()).as_bytes();

        let already_sat = certified_sat_component_cache()
            .lock()
            .map(|g| g.contains(&digest))
            .unwrap_or(false);
        if already_sat {
            continue;
        }

        let verdict =
            prover
                .check_sat_raw_script(&script)
                .map_err(|e| VerificationError::SmtError {
                    solver: "z3".into(),
                    details: e.to_string(),
                })?;
        match verdict {
            SmtVerdict::Sat(_) => {
                if let Ok(mut g) = certified_sat_component_cache().lock() {
                    if g.len() < MAX_SLICE_CACHE_ENTRIES {
                        g.insert(digest);
                    }
                }
            }
            other => return Ok(other),
        }
    }

    Ok(SmtVerdict::Sat(SmtModel::default()))
}

fn collect_term_vars_ordered(t: &SymTerm, seen: &mut BTreeSet<String>, order: &mut Vec<String>) {
    match t {
        SymTerm::Var(name, _) => {
            if seen.insert(name.clone()) {
                order.push(name.clone());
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
            collect_term_vars_ordered(l, seen, order);
            collect_term_vars_ordered(r, seen, order);
        }
        SymTerm::Neg(e) | SymTerm::BitNot(e) => collect_term_vars_ordered(e, seen, order),
        SymTerm::Ite(c, t1, t2) => {
            collect_formula_vars_ordered(c, seen, order);
            collect_term_vars_ordered(t1, seen, order);
            collect_term_vars_ordered(t2, seen, order);
        }
        SymTerm::FuncApp(_, args, _) => {
            for a in args {
                collect_term_vars_ordered(a, seen, order);
            }
        }
        _ => {}
    }
}

fn collect_formula_vars_ordered(
    f: &SymFormula,
    seen: &mut BTreeSet<String>,
    order: &mut Vec<String>,
) {
    match f {
        SymFormula::True | SymFormula::False => {}
        SymFormula::Eq(l, r)
        | SymFormula::Neq(l, r)
        | SymFormula::Lt(l, r)
        | SymFormula::Le(l, r)
        | SymFormula::Gt(l, r)
        | SymFormula::Ge(l, r) => {
            collect_term_vars_ordered(l, seen, order);
            collect_term_vars_ordered(r, seen, order);
        }
        SymFormula::Not(inner) => collect_formula_vars_ordered(inner, seen, order),
        SymFormula::And(cs) | SymFormula::Or(cs) => {
            for c in cs {
                collect_formula_vars_ordered(c, seen, order);
            }
        }
        SymFormula::Implies(p, q) => {
            collect_formula_vars_ordered(p, seen, order);
            collect_formula_vars_ordered(q, seen, order);
        }
    }
}

fn rename_vars_in_term(t: &SymTerm, map: &BTreeMap<String, String>) -> SymTerm {
    match t {
        SymTerm::Var(n, s) => {
            let target = map.get(n).cloned().unwrap_or_else(|| n.clone());
            SymTerm::Var(target, *s)
        }
        SymTerm::Add(l, r) => SymTerm::Add(
            Box::new(rename_vars_in_term(l, map)),
            Box::new(rename_vars_in_term(r, map)),
        ),
        SymTerm::Sub(l, r) => SymTerm::Sub(
            Box::new(rename_vars_in_term(l, map)),
            Box::new(rename_vars_in_term(r, map)),
        ),
        SymTerm::Mul(l, r) => SymTerm::Mul(
            Box::new(rename_vars_in_term(l, map)),
            Box::new(rename_vars_in_term(r, map)),
        ),
        SymTerm::Div(l, r) => SymTerm::Div(
            Box::new(rename_vars_in_term(l, map)),
            Box::new(rename_vars_in_term(r, map)),
        ),
        SymTerm::Mod(l, r) => SymTerm::Mod(
            Box::new(rename_vars_in_term(l, map)),
            Box::new(rename_vars_in_term(r, map)),
        ),
        SymTerm::BitAnd(l, r) => SymTerm::BitAnd(
            Box::new(rename_vars_in_term(l, map)),
            Box::new(rename_vars_in_term(r, map)),
        ),
        SymTerm::BitOr(l, r) => SymTerm::BitOr(
            Box::new(rename_vars_in_term(l, map)),
            Box::new(rename_vars_in_term(r, map)),
        ),
        SymTerm::BitXor(l, r) => SymTerm::BitXor(
            Box::new(rename_vars_in_term(l, map)),
            Box::new(rename_vars_in_term(r, map)),
        ),
        SymTerm::Shl(l, r) => SymTerm::Shl(
            Box::new(rename_vars_in_term(l, map)),
            Box::new(rename_vars_in_term(r, map)),
        ),
        SymTerm::Shr(l, r) => SymTerm::Shr(
            Box::new(rename_vars_in_term(l, map)),
            Box::new(rename_vars_in_term(r, map)),
        ),
        SymTerm::Neg(e) => SymTerm::Neg(Box::new(rename_vars_in_term(e, map))),
        SymTerm::BitNot(e) => SymTerm::BitNot(Box::new(rename_vars_in_term(e, map))),
        SymTerm::Ite(c, t1, t2) => SymTerm::Ite(
            Box::new(rename_vars_in_formula(c, map)),
            Box::new(rename_vars_in_term(t1, map)),
            Box::new(rename_vars_in_term(t2, map)),
        ),
        SymTerm::FuncApp(fn_name, args, rs) => SymTerm::FuncApp(
            fn_name.clone(),
            args.iter().map(|a| rename_vars_in_term(a, map)).collect(),
            *rs,
        ),
        other => other.clone(),
    }
}

fn rename_vars_in_formula(f: &SymFormula, map: &BTreeMap<String, String>) -> SymFormula {
    match f {
        SymFormula::True => SymFormula::True,
        SymFormula::False => SymFormula::False,
        SymFormula::Eq(l, r) => {
            SymFormula::Eq(rename_vars_in_term(l, map), rename_vars_in_term(r, map))
        }
        SymFormula::Neq(l, r) => {
            SymFormula::Neq(rename_vars_in_term(l, map), rename_vars_in_term(r, map))
        }
        SymFormula::Lt(l, r) => {
            SymFormula::Lt(rename_vars_in_term(l, map), rename_vars_in_term(r, map))
        }
        SymFormula::Le(l, r) => {
            SymFormula::Le(rename_vars_in_term(l, map), rename_vars_in_term(r, map))
        }
        SymFormula::Gt(l, r) => {
            SymFormula::Gt(rename_vars_in_term(l, map), rename_vars_in_term(r, map))
        }
        SymFormula::Ge(l, r) => {
            SymFormula::Ge(rename_vars_in_term(l, map), rename_vars_in_term(r, map))
        }
        SymFormula::Not(inner) => SymFormula::Not(Box::new(rename_vars_in_formula(inner, map))),
        SymFormula::And(cs) => {
            SymFormula::And(cs.iter().map(|c| rename_vars_in_formula(c, map)).collect())
        }
        SymFormula::Or(cs) => {
            SymFormula::Or(cs.iter().map(|c| rename_vars_in_formula(c, map)).collect())
        }
        SymFormula::Implies(p, q) => SymFormula::Implies(
            Box::new(rename_vars_in_formula(p, map)),
            Box::new(rename_vars_in_formula(q, map)),
        ),
    }
}

pub(crate) fn collect_formula_var_names(f: &SymFormula, out: &mut BTreeSet<String>) {
    match f {
        SymFormula::True | SymFormula::False => {}
        SymFormula::Eq(l, r)
        | SymFormula::Neq(l, r)
        | SymFormula::Lt(l, r)
        | SymFormula::Le(l, r)
        | SymFormula::Gt(l, r)
        | SymFormula::Ge(l, r) => {
            collect_term_var_names(l, out);
            collect_term_var_names(r, out);
        }
        SymFormula::Not(inner) => collect_formula_var_names(inner, out),
        SymFormula::And(cs) | SymFormula::Or(cs) => {
            for c in cs {
                collect_formula_var_names(c, out);
            }
        }
        SymFormula::Implies(p, q) => {
            collect_formula_var_names(p, out);
            collect_formula_var_names(q, out);
        }
    }
}

fn collect_term_var_names(t: &SymTerm, out: &mut BTreeSet<String>) {
    match t {
        SymTerm::Var(name, _) => {
            out.insert(name.clone());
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
            collect_term_var_names(l, out);
            collect_term_var_names(r, out);
        }
        SymTerm::Neg(e) | SymTerm::BitNot(e) => collect_term_var_names(e, out),
        SymTerm::Ite(c, t1, t2) => {
            collect_formula_var_names(c, out);
            collect_term_var_names(t1, out);
            collect_term_var_names(t2, out);
        }
        SymTerm::FuncApp(_, args, _) => {
            for a in args {
                collect_term_var_names(a, out);
            }
        }
        _ => {}
    }
}

/// Rewrites `slice_load(slice_ident, idx)` or `<slice_name>(idx)` calls in `WireExpr`
/// into typed uninterpreted element reads `__slice_elem_<slice_name>(idx)` so expressions
/// can reference symbolic slice elements alongside scalar parameters.
fn rewrite_slice_read_calls(
    expr: &WireExpr,
    slice_map: &BTreeMap<String, &SymbolicSliceBinding>,
) -> WireExpr {
    match expr {
        WireExpr::Call(callee, args) => {
            if callee == "slice_len" && args.len() == 1 {
                let target_slice = match &args[0] {
                    WireExpr::FreeVar(s) | WireExpr::StringLit(s) => Some(s.as_str()),
                    _ => None,
                };
                if let Some(sname) = target_slice {
                    if let Some(binding) = slice_map.get(sname) {
                        return WireExpr::FreeVar(binding.len_var.clone());
                    }
                }
            } else if matches!(
                callee.as_str(),
                "slice_load"
                    | "slice_get"
                    | "slice_get_u64"
                    | "slice_get_i64"
                    | "slice_get_f64"
                    | "slice_get_f32"
                    | "slice_get_u8"
            ) && args.len() == 2
            {
                let target_slice = match &args[0] {
                    WireExpr::FreeVar(s) | WireExpr::StringLit(s) => Some(s.as_str()),
                    _ => None,
                };
                if let Some(sname) = target_slice {
                    if slice_map.contains_key(sname) {
                        let clean_idx = rewrite_slice_read_calls(&args[1], slice_map);
                        return WireExpr::Call(
                            format!("__slice_elem_{}", sanitize_smt_ident(sname)),
                            vec![clean_idx],
                        );
                    }
                }
            } else if args.len() == 1 && slice_map.contains_key(callee.as_str()) {
                let clean_idx = rewrite_slice_read_calls(&args[0], slice_map);
                return WireExpr::Call(
                    format!("__slice_elem_{}", sanitize_smt_ident(callee)),
                    vec![clean_idx],
                );
            }
            WireExpr::Call(
                callee.clone(),
                args.iter()
                    .map(|a| rewrite_slice_read_calls(a, slice_map))
                    .collect(),
            )
        }
        WireExpr::Add(l, r) => WireExpr::Add(
            Box::new(rewrite_slice_read_calls(l, slice_map)),
            Box::new(rewrite_slice_read_calls(r, slice_map)),
        ),
        WireExpr::Sub(l, r) => WireExpr::Sub(
            Box::new(rewrite_slice_read_calls(l, slice_map)),
            Box::new(rewrite_slice_read_calls(r, slice_map)),
        ),
        WireExpr::Mul(l, r) => WireExpr::Mul(
            Box::new(rewrite_slice_read_calls(l, slice_map)),
            Box::new(rewrite_slice_read_calls(r, slice_map)),
        ),
        WireExpr::Le(l, r) => WireExpr::Le(
            Box::new(rewrite_slice_read_calls(l, slice_map)),
            Box::new(rewrite_slice_read_calls(r, slice_map)),
        ),
        WireExpr::Eq(l, r) => WireExpr::Eq(
            Box::new(rewrite_slice_read_calls(l, slice_map)),
            Box::new(rewrite_slice_read_calls(r, slice_map)),
        ),
        WireExpr::Binary(op, l, r) => WireExpr::Binary(
            op.clone(),
            Box::new(rewrite_slice_read_calls(l, slice_map)),
            Box::new(rewrite_slice_read_calls(r, slice_map)),
        ),
        WireExpr::Unary(op, e) => {
            WireExpr::Unary(op.clone(), Box::new(rewrite_slice_read_calls(e, slice_map)))
        }
        WireExpr::Gamma(c, t, e) => WireExpr::Gamma(
            Box::new(rewrite_slice_read_calls(c, slice_map)),
            Box::new(rewrite_slice_read_calls(t, slice_map)),
            Box::new(rewrite_slice_read_calls(e, slice_map)),
        ),
        WireExpr::Let(v, b) => WireExpr::Let(
            Box::new(rewrite_slice_read_calls(v, slice_map)),
            Box::new(rewrite_slice_read_calls(b, slice_map)),
        ),
        WireExpr::LetMut(v, b) => WireExpr::LetMut(
            Box::new(rewrite_slice_read_calls(v, slice_map)),
            Box::new(rewrite_slice_read_calls(b, slice_map)),
        ),
        WireExpr::Block(stmts) => WireExpr::Block(
            stmts
                .iter()
                .map(|s| rewrite_slice_read_calls(s, slice_map))
                .collect(),
        ),
        other => other.clone(),
    }
}

/// Symbolic Multi-Gigabyte ECS Slice Verifier.
pub struct SymbolicSliceVerifier;

impl SymbolicSliceVerifier {
    /// Verifies MVS Exclusive Mutable Aliasing, 64-bit byte-size non-overflow,
    /// symbolic `QF_AUFBV`/`QF_ABVFP` `O(1)` bounds safety (`bvult(index, len_var)`),
    /// and IEEE-754 `NaN`/`Inf`-freedom on `f32`/`f64` slice writes.
    pub fn verify(
        prover: &mut Z3ProcessDriver,
        spec: &SymbolicSliceKernelSpec,
    ) -> Result<SymbolicSliceReport, VerificationError> {
        let start = Instant::now();

        let mut report = SymbolicSliceReport {
            kernel_name: spec.kernel_name.clone(),
            is_verified: false,
            mvs_exclusivity_ok: false,
            non_vacuity_sat: false,
            byte_size_no_overflow_unsat: false,
            bounds_safety_unsat: false,
            float_nan_inf_free_unsat: false,
            checked_slices: spec.slices.len(),
            checked_accesses: spec.accesses.len(),
            max_verified_slice_bytes: 0,
            failed_obligation: None,
            offending_slice: None,
            offending_access_index: None,
            concrete_oob_witness: None,
            counterexample: None,
            elapsed_us: 0,
        };

        // =========================================================================
        // Step (a): MVS Exclusive Mutable Aliasing & Slice Descriptor Validation.
        // =========================================================================
        let mut slice_by_name: BTreeMap<String, &SymbolicSliceBinding> = BTreeMap::new();
        let mut backing_groups: BTreeMap<String, Vec<&SymbolicSliceBinding>> = BTreeMap::new();

        for binding in &spec.slices {
            if binding.elem_bytes == 0 {
                report.failed_obligation = Some(format!(
                    "MVS_INVALID_SLICE_LAYOUT: slice '{}' has elem_bytes == 0",
                    binding.slice_name
                ));
                report.offending_slice = Some(binding.slice_name.clone());
                report.elapsed_us = start.elapsed().as_micros() as u64;
                return Ok(report);
            }
            if let Some(expected_b) = elem_byte_width_for_type(&binding.elem_ty) {
                if binding.elem_bytes != expected_b {
                    report.failed_obligation = Some(format!(
                        "MVS_INVALID_SLICE_LAYOUT: slice '{}' of type '{}' must have elem_bytes == {}, found {}",
                        binding.slice_name, binding.elem_ty, expected_b, binding.elem_bytes
                    ));
                    report.offending_slice = Some(binding.slice_name.clone());
                    report.elapsed_us = start.elapsed().as_micros() as u64;
                    return Ok(report);
                }
            }
            if let Some(prev) = slice_by_name.insert(binding.slice_name.clone(), binding) {
                let reason = if prev.mutable || binding.mutable {
                    format!(
                        "MVS_EXCLUSIVE_MUTABLE_ALIASING: duplicate slice binding '{}' with mutable access violates Law of Exclusivity",
                        binding.slice_name
                    )
                } else {
                    format!(
                        "MVS_DUPLICATE_SLICE_NAME: duplicate slice binding '{}'",
                        binding.slice_name
                    )
                };
                report.failed_obligation = Some(reason);
                report.offending_slice = Some(binding.slice_name.clone());
                report.elapsed_us = start.elapsed().as_micros() as u64;
                return Ok(report);
            }

            let backing_id = spec
                .buffer_aliases
                .get(&binding.slice_name)
                .cloned()
                .unwrap_or_else(|| binding.slice_name.clone());
            backing_groups.entry(backing_id).or_default().push(binding);
        }

        for (backing_id, group) in &backing_groups {
            if group.len() > 1 && group.iter().any(|b| b.mutable) {
                let names: Vec<&str> = group.iter().map(|b| b.slice_name.as_str()).collect();
                let mut_count = group.iter().filter(|b| b.mutable).count();
                let kind = if mut_count >= 2 {
                    "duplicate mutable aliasing"
                } else {
                    "read+write aliasing"
                };
                report.failed_obligation = Some(format!(
                    "MVS_EXCLUSIVE_MUTABLE_ALIASING: {kind} across slice bindings {names:?} on backing buffer '{backing_id}'"
                ));
                report.offending_slice = Some(group[0].slice_name.clone());
                report.elapsed_us = start.elapsed().as_micros() as u64;
                return Ok(report);
            }
        }

        for (acc_idx, access) in spec.accesses.iter().enumerate() {
            let Some(binding) = slice_by_name.get(&access.slice_name) else {
                report.failed_obligation = Some(format!(
                    "MVS_UNKNOWN_SLICE: access #{acc_idx} references undeclared slice '{}'",
                    access.slice_name
                ));
                report.offending_slice = Some(access.slice_name.clone());
                report.offending_access_index = Some(acc_idx);
                report.elapsed_us = start.elapsed().as_micros() as u64;
                return Ok(report);
            };
            if access.is_write && !binding.mutable {
                report.failed_obligation = Some(format!(
                    "MVS_IMMUTABLE_SLICE_WRITE: access #{acc_idx} writes to immutable @borrow slice '{}'",
                    access.slice_name
                ));
                report.offending_slice = Some(access.slice_name.clone());
                report.offending_access_index = Some(acc_idx);
                report.elapsed_us = start.elapsed().as_micros() as u64;
                return Ok(report);
            }
            if access.is_write && access.write_val.is_none() {
                report.failed_obligation = Some(format!(
                    "MVS_MISSING_WRITE_VAL: write access #{acc_idx} on slice '{}' omits write_val",
                    access.slice_name
                ));
                report.offending_slice = Some(access.slice_name.clone());
                report.offending_access_index = Some(acc_idx);
                report.elapsed_us = start.elapsed().as_micros() as u64;
                return Ok(report);
            }
        }

        report.mvs_exclusivity_ok = true;

        // =========================================================================
        // Build symbolic environment (`params` + deduplicated `len_var`s).
        // =========================================================================
        let mut wp_engine = DijkstraWpEngine::new(true);
        // Register typed helper signatures for `__slice_elem_<slice>` reads.
        for binding in &spec.slices {
            let helper_name = format!("__slice_elem_{}", sanitize_smt_ident(&binding.slice_name));
            let helper_fn = axiom_codec::wire::ast::WireFunc::new(
                helper_name.clone(),
                vec!["u64".into()],
                binding.elem_ty.clone(),
                vec!["pure".into()],
                WireExpr::FreeVar("extern_import".into()),
            );
            wp_engine.callee_sigs.insert(helper_name, helper_fn);
        }

        let mut used_smt_names = BTreeSet::new();
        let mut decls: Vec<(String, SmtSort)> = Vec::new();
        let mut scope_names: Vec<String> = Vec::new();
        let mut scope_terms: Vec<SymTerm> = Vec::new();
        let mut smt_name_by_logical: BTreeMap<String, (String, SmtSort)> = BTreeMap::new();

        for (pname, pty) in &spec.params {
            if smt_name_by_logical.contains_key(pname) {
                continue;
            }
            let sort = exact_machine_sort_for_type(pty);
            let mut smt_name = sanitize_smt_ident(pname);
            if used_smt_names.contains(&smt_name) {
                smt_name = format!("{smt_name}_p{}", decls.len());
            }
            used_smt_names.insert(smt_name.clone());
            decls.push((smt_name.clone(), sort));
            scope_names.push(pname.clone());
            scope_terms.push(SymTerm::Var(smt_name.clone(), sort));
            smt_name_by_logical.insert(pname.clone(), (smt_name, sort));
        }

        for binding in &spec.slices {
            if let Some((_, existing_sort)) = smt_name_by_logical.get(&binding.len_var) {
                if *existing_sort != SmtSort::BitVec(64) {
                    return Err(VerificationError::SmtError {
                        solver: "symbolic_slice".into(),
                        details: format!(
                            "Slice '{}' len_var '{}' must have 64-bit unsigned type 'u64', found {}",
                            binding.slice_name,
                            binding.len_var,
                            existing_sort.smt_name()
                        ),
                    });
                }
            } else {
                let mut smt_name = sanitize_smt_ident(&binding.len_var);
                if used_smt_names.contains(&smt_name) {
                    smt_name = format!("{smt_name}_len{}", decls.len());
                }
                used_smt_names.insert(smt_name.clone());
                let sort = SmtSort::BitVec(64);
                decls.push((smt_name.clone(), sort));
                scope_names.push(binding.len_var.clone());
                scope_terms.push(SymTerm::Var(smt_name.clone(), sort));
                smt_name_by_logical.insert(binding.len_var.clone(), (smt_name, sort));
            }
        }

        // Conjoin preconditions + finite float parameter bounds + `len_var <= max_capacity_elements`.
        let mut base_pre = SymFormula::True;
        for (smt_name, sort) in &decls {
            if sort.is_float() {
                base_pre =
                    base_pre.and(fp_is_finite_sym_formula(SymTerm::Var(smt_name.clone(), *sort)));
            }
        }
        for binding in &spec.slices {
            let (len_smt, _) = &smt_name_by_logical[&binding.len_var];
            base_pre = base_pre.and(SymFormula::Le(
                SymTerm::Var(len_smt.clone(), SmtSort::BitVec(64)),
                SymTerm::ConstBv(binding.max_capacity_elements, 64),
            ));
        }
        for pre_expr in &spec.preconditions {
            let rewritten = rewrite_slice_read_calls(pre_expr, &slice_by_name);
            let bound = bind_free_vars_to_debruijn(&rewritten, &scope_names, 0);
            let f = wp_engine
                .sym_expr_to_formula(&bound, &scope_terms, None)
                .map_err(vc_err_to_slice_err)?;
            base_pre = base_pre.and(enforce_finite_machine_formula(&f));
        }

        // Check Non-Vacuity of `Pre && CapacityBounds` via variable-disjoint component partitioning.
        match check_conjunction_sat_partitioned(prover, &decls, &base_pre)? {
            SmtVerdict::Sat(_) => {
                report.non_vacuity_sat = true;
            }
            SmtVerdict::Unsat => {
                report.non_vacuity_sat = false;
                report.failed_obligation = Some(format!(
                    "{ERR_VACUOUS_PRECONDITION}: slice kernel '{}' preconditions are vacuous (UNSAT)",
                    spec.kernel_name
                ));
                report.elapsed_us = start.elapsed().as_micros() as u64;
                return Ok(report);
            }
            SmtVerdict::Unknown { reason } => {
                return Err(VerificationError::SmtError {
                    solver: "z3".into(),
                    details: format!("Z3 unknown on slice non-vacuity check: {reason}"),
                });
            }
        }

        // =========================================================================
        // Step (b): Prove 64-Bit Byte-Size Non-Overflow (`len_var * elem_bytes <= u64::MAX`).
        // Uses exact 128-bit zero-extended bitvector multiplication in Z3!
        // =========================================================================
        let mut max_bytes_verified = 0u64;
        let mut checked_len_byte_pairs: BTreeSet<(String, u64)> = BTreeSet::new();
        for binding in &spec.slices {
            let (len_smt, _) = &smt_name_by_logical[&binding.len_var];
            if !checked_len_byte_pairs.insert((len_smt.clone(), binding.elem_bytes)) {
                let cap_bytes = binding
                    .max_capacity_elements
                    .saturating_mul(binding.elem_bytes);
                max_bytes_verified = max_bytes_verified.max(cap_bytes);
                continue;
            }

            let mut seed = BTreeSet::new();
            seed.insert(len_smt.clone());
            let pruned_ovf_pre = prune_premise_cone_of_influence(&base_pre, &seed);
            let mut ovf_refs = BTreeSet::new();
            ovf_refs.insert(len_smt.clone());
            collect_formula_var_names(&pruned_ovf_pre, &mut ovf_refs);
            let ovf_decls: Vec<(String, SmtSort)> = decls
                .iter()
                .filter(|(n, _)| ovf_refs.contains(n))
                .cloned()
                .collect();
            let uf_in_ovf = collect_formula_uf_decls(&pruned_ovf_pre);
            let has_float_ovf = ovf_decls.iter().any(|(_, s)| s.is_float())
                || uf_in_ovf
                    .values()
                    .any(|(args, r)| r.is_float() || args.iter().any(SmtSort::is_float));
            let ovf_logic = if has_float_ovf {
                SmtLogic::All
            } else if !uf_in_ovf.is_empty() {
                SmtLogic::QfUfbv
            } else {
                SmtLogic::QfBv
            };

            let mut ovf_script = String::with_capacity(512);
            ovf_script.push_str(&format!("(set-logic {})\n", ovf_logic.smt_name()));
            for (dname, dsort) in &ovf_decls {
                ovf_script.push_str(&format!("(declare-const {dname} {})\n", dsort.smt_name()));
            }
            for (fn_name, (arg_sorts, ret_sort)) in &uf_in_ovf {
                let params_str = arg_sorts
                    .iter()
                    .map(SmtSort::smt_name)
                    .collect::<Vec<_>>()
                    .join(" ");
                ovf_script.push_str(&format!(
                    "(declare-fun {fn_name} ({params_str}) {})\n",
                    ret_sort.smt_name()
                ));
            }
            ovf_script.push_str("(assert ");
            serialize_formula(&pruned_ovf_pre, ovf_logic, &mut ovf_script);
            ovf_script.push_str(")\n");
            // Assert high 64 bits of 128-bit unsigned product `zero_ext(len_var) * zero_ext(elem_bytes)` != 0
            ovf_script.push_str(&format!(
                "(assert (not (= ((_ extract 127 64) (bvmul ((_ zero_extend 64) {len_smt}) ((_ zero_extend 64) (_ bv{} 64)))) #x0000000000000000)))\n(check-sat)\n",
                binding.elem_bytes
            ));

            match prover
                .check_sat_raw_script(&ovf_script)
                .map_err(|e| VerificationError::SmtError {
                    solver: "z3".into(),
                    details: e.to_string(),
                })? {
                SmtVerdict::Unsat => {
                    let cap_bytes = binding
                        .max_capacity_elements
                        .saturating_mul(binding.elem_bytes);
                    max_bytes_verified = max_bytes_verified.max(cap_bytes);
                }
                SmtVerdict::Sat(model) => {
                    report.byte_size_no_overflow_unsat = false;
                    report.failed_obligation = Some(format!(
                        "{ERR_BUFFER_OUT_OF_BOUNDS}: 64-bit byte-size overflow possible for slice '{}' ({} * {} > u64::MAX)",
                        binding.slice_name, binding.len_var, binding.elem_bytes
                    ));
                    report.offending_slice = Some(binding.slice_name.clone());
                    report.counterexample = Some(model);
                    report.elapsed_us = start.elapsed().as_micros() as u64;
                    return Ok(report);
                }
                SmtVerdict::Unknown { reason } => {
                    return Err(VerificationError::SmtError {
                        solver: "z3".into(),
                        details: format!("Z3 unknown on 64-bit byte-size overflow check: {reason}"),
                    });
                }
            }
        }
        report.byte_size_no_overflow_unsat = true;
        report.max_verified_slice_bytes = max_bytes_verified;

        // =========================================================================
        // Step (c) & Step (d): Per-Access `O(1)` Bounds Safety & Float `NaN`/`Inf` Freedom.
        // =========================================================================
        let mut proven_bounds_keys: std::collections::HashSet<(String, SymFormula, SymTerm)> =
            std::collections::HashSet::new();

        for (acc_idx, access) in spec.accesses.iter().enumerate() {
            let binding = slice_by_name[&access.slice_name];
            let (len_smt, _) = &smt_name_by_logical[&binding.len_var];

            let guard_formula = if let Some(ref g_expr) = access.path_guard {
                let rewritten_g = rewrite_slice_read_calls(g_expr, &slice_by_name);
                let bound_g = bind_free_vars_to_debruijn(&rewritten_g, &scope_names, 0);
                let gf = wp_engine
                    .sym_expr_to_formula(&bound_g, &scope_terms, None)
                    .map_err(vc_err_to_slice_err)?;
                enforce_finite_machine_formula(&gf)
            } else {
                SymFormula::True
            };

            let rewritten_idx = rewrite_slice_read_calls(&access.index, &slice_by_name);
            let bound_idx = bind_free_vars_to_debruijn(&rewritten_idx, &scope_names, 0);
            let raw_idx_term = wp_engine
                .sym_expr_to_term(&bound_idx, &scope_terms, Some(SmtSort::BitVec(64)))
                .map_err(vc_err_to_slice_err)?;
            let idx_term = enforce_finite_machine_term(&raw_idx_term, Some(SmtSort::BitVec(64)));

            let bounds_key = (len_smt.clone(), guard_formula.clone(), idx_term.clone());
            if !proven_bounds_keys.contains(&bounds_key) {
                // Introduce `__idx_witness` (`BitVec(64)`) == `idx_term` so Z3 counterexample models
                // directly report the exact evaluated 64-bit index alongside `len_var`!
                let witness_name = "__idx_witness".to_string();
                let witness_var = SymTerm::Var(witness_name.clone(), SmtSort::BitVec(64));
                let len_var_term = SymTerm::Var(len_smt.clone(), SmtSort::BitVec(64));

                let mut bounds_seed = BTreeSet::new();
                bounds_seed.insert(len_smt.clone());
                collect_formula_var_names(&guard_formula, &mut bounds_seed);
                collect_term_var_names(&idx_term, &mut bounds_seed);
                let pruned_bounds_pre = prune_premise_cone_of_influence(&base_pre, &bounds_seed);

                let bounds_premise = pruned_bounds_pre
                    .and(guard_formula.clone())
                    .and(SymFormula::Eq(witness_var.clone(), idx_term));
                let bounds_conclusion = SymFormula::Lt(witness_var, len_var_term);

                let mut referenced_vars = BTreeSet::new();
                collect_formula_var_names(&bounds_premise, &mut referenced_vars);
                collect_formula_var_names(&bounds_conclusion, &mut referenced_vars);

                let mut bounds_decls: Vec<(String, SmtSort)> = decls
                    .iter()
                    .filter(|(n, _)| referenced_vars.contains(n))
                    .cloned()
                    .collect();
                bounds_decls.push((witness_name.clone(), SmtSort::BitVec(64)));
                if !bounds_decls.iter().any(|(_, s)| s.is_float()) {
                    bounds_decls.push((
                        format!("__slice_{}", sanitize_smt_ident(&binding.slice_name)),
                        SmtSort::ArrayBv64,
                    ));
                }

                let bounds_vc = build_validity_vc(
                    &spec.kernel_name,
                    &format!("slice_bounds_{acc_idx}_{}", binding.slice_name),
                    &format!(
                        "{ERR_BUFFER_OUT_OF_BOUNDS}: bvult({}, {}) on slice '{}'",
                        format_expr_to_string(&access.index),
                        binding.len_var,
                        binding.slice_name
                    ),
                    &bounds_decls,
                    bounds_premise,
                    bounds_conclusion,
                );

                match prover
                    .verify(&bounds_vc)
                    .map_err(|e| VerificationError::SmtError {
                        solver: "z3".into(),
                        details: e.to_string(),
                    })? {
                    SmtVerdict::Unsat => {
                        proven_bounds_keys.insert(bounds_key);
                    }
                    SmtVerdict::Sat(model) => {
                        let idx_val = extract_u64_from_model(&model, &witness_name).unwrap_or(0);
                        let len_val = extract_u64_from_model(&model, len_smt).unwrap_or(0);
                        report.bounds_safety_unsat = false;
                        report.failed_obligation = Some(format!(
                            "{ERR_BUFFER_OUT_OF_BOUNDS}: access #{acc_idx} on slice '{}' index '{}' may exceed '{}' (witness: index={idx_val}, {}={len_val})",
                            binding.slice_name,
                            format_expr_to_string(&access.index),
                            binding.len_var,
                            binding.len_var
                        ));
                        report.offending_slice = Some(binding.slice_name.clone());
                        report.offending_access_index = Some(acc_idx);
                        report.concrete_oob_witness = Some((idx_val, len_val));
                        report.counterexample = Some(model);
                        report.elapsed_us = start.elapsed().as_micros() as u64;
                        return Ok(report);
                    }
                    SmtVerdict::Unknown { reason } => {
                        return Err(VerificationError::SmtError {
                            solver: "z3".into(),
                            details: format!(
                                "Z3 unknown on symbolic slice bounds check #{acc_idx}: {reason}"
                            ),
                        });
                    }
                }
            }

            // Step (d): Prove IEEE-754 `NaN`/`Inf`-freedom on `f32`/`f64` slice writes.
            let elem_sort = exact_machine_sort_for_type(&binding.elem_ty);
            if access.is_write && elem_sort.is_float() {
                let write_expr = access
                    .write_val
                    .as_ref()
                    .expect("write_val validated non-empty above");
                let rewritten_val = rewrite_slice_read_calls(write_expr, &slice_by_name);
                let bound_val = bind_free_vars_to_debruijn(&rewritten_val, &scope_names, 0);
                let raw_val_term = wp_engine
                    .sym_expr_to_term(&bound_val, &scope_terms, Some(elem_sort))
                    .map_err(vc_err_to_slice_err)?;
                let val_term = enforce_finite_machine_term(&raw_val_term, Some(elem_sort));

                let fp_conclusion = fp_is_finite_sym_formula(val_term.clone());
                let full_fp_premise = base_pre.clone().and(guard_formula.clone());
                let mut fp_seed = BTreeSet::new();
                collect_formula_var_names(&fp_conclusion, &mut fp_seed);
                let fp_premise = prune_premise_cone_of_influence(&full_fp_premise, &fp_seed);

                let mut fp_refs = BTreeSet::new();
                collect_formula_var_names(&fp_premise, &mut fp_refs);
                collect_formula_var_names(&fp_conclusion, &mut fp_refs);
                let fp_decls: Vec<(String, SmtSort)> = decls
                    .iter()
                    .filter(|(n, _)| fp_refs.contains(n))
                    .cloned()
                    .collect();

                let mut seen_order = BTreeSet::new();
                let mut ordered_vars = Vec::new();
                collect_formula_vars_ordered(&fp_conclusion, &mut seen_order, &mut ordered_vars);
                collect_formula_vars_ordered(&fp_premise, &mut seen_order, &mut ordered_vars);

                let sort_lookup: BTreeMap<&str, SmtSort> =
                    fp_decls.iter().map(|(n, s)| (n.as_str(), *s)).collect();
                let mut fwd_map = BTreeMap::new();
                let mut rev_map = BTreeMap::new();
                let mut alpha_decls = Vec::with_capacity(ordered_vars.len());
                for (vi, orig_name) in ordered_vars.iter().enumerate() {
                    if let Some(&vsort) = sort_lookup.get(orig_name.as_str()) {
                        let alpha = format!("__fp_a{vi}");
                        fwd_map.insert(orig_name.clone(), alpha.clone());
                        rev_map.insert(alpha.clone(), orig_name.clone());
                        alpha_decls.push((alpha, vsort));
                    }
                }

                let alpha_premise = rename_vars_in_formula(&fp_premise, &fwd_map);
                let alpha_conclusion = rename_vars_in_formula(&fp_conclusion, &fwd_map);
                let alpha_val = rename_vars_in_term(&val_term, &fwd_map);

                let negated_fp = alpha_premise
                    .clone()
                    .and(SymFormula::Not(Box::new(alpha_conclusion.clone())));
                let raw_fp_script =
                    build_sat_smt_script(SmtLogic::All, &alpha_decls, &negated_fp);
                let fp_digest = *blake3::hash(raw_fp_script.as_bytes()).as_bytes();
                let cached_unsat = certified_unsat_fp_script_cache()
                    .lock()
                    .map(|g| g.contains(&fp_digest))
                    .unwrap_or(false);

                let raw_verdict = if cached_unsat {
                    SmtVerdict::Unsat
                } else if let Some(sat_hit) = probe_float_hazard_witness(
                    prover,
                    &alpha_decls,
                    &alpha_premise,
                    &alpha_conclusion,
                    &alpha_val,
                    elem_sort,
                )? {
                    sat_hit
                } else {
                    let v = if count_term_arith_ops(&val_term) <= 1 {
                        prover.check_sat_raw_script(&raw_fp_script).map_err(|e| {
                            VerificationError::SmtError {
                                solver: "z3".into(),
                                details: e.to_string(),
                            }
                        })?
                    } else {
                        let alpha_vc = build_validity_vc(
                            "__alpha_slice_fp",
                            "__alpha_slice_fp_finite",
                            "IEEE-754 slice write finiteness",
                            &alpha_decls,
                            alpha_premise,
                            alpha_conclusion,
                        );
                        prover
                            .verify(&alpha_vc)
                            .map_err(|e| VerificationError::SmtError {
                                solver: "z3".into(),
                                details: e.to_string(),
                            })?
                    };
                    if matches!(v, SmtVerdict::Unsat) {
                        if let Ok(mut g) = certified_unsat_fp_script_cache().lock() {
                            if g.len() < MAX_SLICE_CACHE_ENTRIES {
                                g.insert(fp_digest);
                            }
                        }
                    }
                    v
                };

                let verdict = match raw_verdict {
                    SmtVerdict::Sat(alpha_model) => {
                        let mut orig_assigns = BTreeMap::new();
                        for (k, v) in alpha_model.assignments {
                            let orig_k = rev_map.get(&k).cloned().unwrap_or(k);
                            orig_assigns.insert(orig_k, v);
                        }
                        SmtVerdict::Sat(SmtModel {
                            assignments: orig_assigns,
                            raw_sexpr: alpha_model.raw_sexpr,
                        })
                    }
                    other => other,
                };

                match verdict {
                    SmtVerdict::Unsat => {}
                    SmtVerdict::Sat(model) => {
                        if guard_formula != SymFormula::True {
                            if let SmtVerdict::Unsat =
                                check_conjunction_sat_partitioned(prover, &decls, &full_fp_premise)?
                            {
                                continue;
                            }
                        }
                        report.bounds_safety_unsat = true;
                        report.float_nan_inf_free_unsat = false;
                        report.failed_obligation = Some(format!(
                            "{ERR_FLOAT_NAN_OR_INF}: write access #{acc_idx} on {} slice '{}' may produce IEEE-754 NaN or Infinity",
                            binding.elem_ty, binding.slice_name
                        ));
                        report.offending_slice = Some(binding.slice_name.clone());
                        report.offending_access_index = Some(acc_idx);
                        report.counterexample = Some(model);
                        report.elapsed_us = start.elapsed().as_micros() as u64;
                        return Ok(report);
                    }
                    SmtVerdict::Unknown { reason } => {
                        return Err(VerificationError::SmtError {
                            solver: "z3".into(),
                            details: format!(
                                "Z3 unknown on IEEE-754 slice write finiteness check #{acc_idx}: {reason}"
                            ),
                        });
                    }
                }
            }
        }

        report.bounds_safety_unsat = true;
        report.float_nan_inf_free_unsat = true;
        report.is_verified = true;
        report.elapsed_us = start.elapsed().as_micros() as u64;
        Ok(report)
    }

    /// Strict variant of [`Self::verify`] returning `Err(VerificationError)` if any
    /// MVS, overflow, bounds, or IEEE-754 finiteness obligation fails.
    pub fn verify_strict(
        prover: &mut Z3ProcessDriver,
        spec: &SymbolicSliceKernelSpec,
    ) -> Result<SymbolicSliceReport, VerificationError> {
        Self::verify(prover, spec)?.into_result()
    }

    /// Composes [`InductiveThetaVerifier`] + [`SymbolicSliceVerifier`] to prove a full
    /// `0..entity_count` open-world ECS kinematic sweep in `O(1)` Z3 time (`< 100 ms`).
    pub fn verify_inductive_ecs_sweep(
        prover: &mut Z3ProcessDriver,
        spec: &InductiveEcsSweepSpec,
    ) -> Result<InductiveEcsSweepReport, VerificationError> {
        verify_inductive_ecs_sweep(prover, spec)
    }
}

fn debruijn_to_free_vars(expr: &WireExpr, env_names: &[String], inner_depth: usize) -> WireExpr {
    match expr {
        WireExpr::Var(idx) => {
            let u = *idx as usize;
            if u >= inner_depth {
                let outer_off = u - inner_depth;
                if outer_off < env_names.len() {
                    let name = &env_names[env_names.len() - 1 - outer_off];
                    return WireExpr::FreeVar(name.clone());
                }
            }
            WireExpr::Var(*idx)
        }
        WireExpr::Add(l, r) => WireExpr::Add(
            Box::new(debruijn_to_free_vars(l, env_names, inner_depth)),
            Box::new(debruijn_to_free_vars(r, env_names, inner_depth)),
        ),
        WireExpr::Sub(l, r) => WireExpr::Sub(
            Box::new(debruijn_to_free_vars(l, env_names, inner_depth)),
            Box::new(debruijn_to_free_vars(r, env_names, inner_depth)),
        ),
        WireExpr::Mul(l, r) => WireExpr::Mul(
            Box::new(debruijn_to_free_vars(l, env_names, inner_depth)),
            Box::new(debruijn_to_free_vars(r, env_names, inner_depth)),
        ),
        WireExpr::Le(l, r) => WireExpr::Le(
            Box::new(debruijn_to_free_vars(l, env_names, inner_depth)),
            Box::new(debruijn_to_free_vars(r, env_names, inner_depth)),
        ),
        WireExpr::Eq(l, r) => WireExpr::Eq(
            Box::new(debruijn_to_free_vars(l, env_names, inner_depth)),
            Box::new(debruijn_to_free_vars(r, env_names, inner_depth)),
        ),
        WireExpr::Binary(op, l, r) => WireExpr::Binary(
            op.clone(),
            Box::new(debruijn_to_free_vars(l, env_names, inner_depth)),
            Box::new(debruijn_to_free_vars(r, env_names, inner_depth)),
        ),
        WireExpr::Unary(op, e) => {
            WireExpr::Unary(op.clone(), Box::new(debruijn_to_free_vars(e, env_names, inner_depth)))
        }
        WireExpr::Gamma(c, t, e) => WireExpr::Gamma(
            Box::new(debruijn_to_free_vars(c, env_names, inner_depth)),
            Box::new(debruijn_to_free_vars(t, env_names, inner_depth)),
            Box::new(debruijn_to_free_vars(e, env_names, inner_depth)),
        ),
        WireExpr::Let(v, b) => WireExpr::Let(
            Box::new(debruijn_to_free_vars(v, env_names, inner_depth)),
            Box::new(debruijn_to_free_vars(b, env_names, inner_depth + 1)),
        ),
        WireExpr::LetMut(v, b) => WireExpr::LetMut(
            Box::new(debruijn_to_free_vars(v, env_names, inner_depth)),
            Box::new(debruijn_to_free_vars(b, env_names, inner_depth + 1)),
        ),
        WireExpr::Call(callee, args) => WireExpr::Call(
            callee.clone(),
            args.iter()
                .map(|a| debruijn_to_free_vars(a, env_names, inner_depth))
                .collect(),
        ),
        WireExpr::Block(stmts) => WireExpr::Block(
            stmts
                .iter()
                .map(|s| debruijn_to_free_vars(s, env_names, inner_depth))
                .collect(),
        ),
        other => other.clone(),
    }
}

fn conjoin_wire_exprs(clauses: &[WireExpr]) -> Option<WireExpr> {
    let mut iter = clauses.iter();
    let first = iter.next()?.clone();
    Some(iter.fold(first, |acc, next| {
        WireExpr::Binary("&&".into(), Box::new(acc), Box::new(next.clone()))
    }))
}

/// Composes [`InductiveThetaVerifier`] + [`SymbolicSliceVerifier`] to prove a full
/// `0..entity_count` (`entity_count <= 268_435_456`, etc.) open-world ECS sweep in `< 100 ms`.
///
/// 1. Certifies the inductive `Theta` loop (non-vacuity, initiation, consecution, 64-bit
///    ranking termination, and exit postconditions).
/// 2. Propagates the certified loop invariants `Inv(state)` and active loop condition
///    `Cond(state)` into the path guards of all in-loop slice accesses, proving MVS
///    exclusivity, 64-bit byte-capacity non-overflow, `O(1)` symbolic bounds safety,
///    and IEEE-754 `NaN`/`Inf`-freedom across the entire multi-gigabyte SoA arena.
pub fn verify_inductive_ecs_sweep(
    prover: &mut Z3ProcessDriver,
    spec: &InductiveEcsSweepSpec,
) -> Result<InductiveEcsSweepReport, VerificationError> {
    let start = Instant::now();

    let loop_report = InductiveThetaVerifier::verify(prover, &spec.loop_spec)?;
    if !loop_report.is_verified {
        return Ok(InductiveEcsSweepReport {
            is_verified: false,
            loop_report,
            slice_report: None,
            total_elapsed_us: start.elapsed().as_micros() as u64,
        });
    }

    let loop_param_names: Vec<String> =
        spec.loop_spec.params.iter().map(|(n, _)| n.clone()).collect();
    let mut loop_state_names: Vec<String> = loop_param_names.clone();
    for sv in &spec.loop_spec.state_vars {
        loop_state_names.push(sv.name.clone());
    }

    // Merge parameters (`loop_spec.params` + `loop_spec.state_vars` + `slice_spec.params`).
    let mut merged_params: Vec<(String, String)> = Vec::new();
    let mut seen_params = BTreeSet::new();
    for (n, ty) in &spec.loop_spec.params {
        if seen_params.insert(n.clone()) {
            merged_params.push((n.clone(), ty.clone()));
        }
    }
    for sv in &spec.loop_spec.state_vars {
        if seen_params.insert(sv.name.clone()) {
            merged_params.push((sv.name.clone(), sv.ty.clone()));
        }
    }
    for (n, ty) in &spec.slice_spec.params {
        if seen_params.insert(n.clone()) {
            merged_params.push((n.clone(), ty.clone()));
        }
    }

    // Merge preconditions (normalizing any de Bruijn refs in `loop_spec.preconditions` to `FreeVar`).
    let mut merged_preconditions: Vec<WireExpr> = spec
        .loop_spec
        .preconditions
        .iter()
        .map(|p| debruijn_to_free_vars(p, &loop_param_names, 0))
        .collect();
    merged_preconditions.extend(spec.slice_spec.preconditions.iter().cloned());

    // Build active iteration guard `Inv(state) && Cond(state)` from the certified loop proof.
    let certified_invs: &[WireExpr] = if spec.loop_spec.invariants.is_empty() {
        &loop_report.synthesized_invariants
    } else {
        &spec.loop_spec.invariants
    };
    let mut active_clauses: Vec<WireExpr> = certified_invs
        .iter()
        .map(|inv| debruijn_to_free_vars(inv, &loop_state_names, 0))
        .collect();
    active_clauses.push(debruijn_to_free_vars(
        &spec.loop_spec.cond,
        &loop_state_names,
        0,
    ));
    let loop_active_guard = conjoin_wire_exprs(&active_clauses);

    let augmented_accesses: Vec<SymbolicSliceAccess> = spec
        .slice_spec
        .accesses
        .iter()
        .map(|acc| {
            let combined_guard = match (&loop_active_guard, &acc.path_guard) {
                (Some(lg), Some(ag)) => Some(WireExpr::Binary(
                    "&&".into(),
                    Box::new(lg.clone()),
                    Box::new(ag.clone()),
                )),
                (Some(lg), None) => Some(lg.clone()),
                (None, Some(ag)) => Some(ag.clone()),
                (None, None) => None,
            };
            SymbolicSliceAccess {
                slice_name: acc.slice_name.clone(),
                index: acc.index.clone(),
                path_guard: combined_guard,
                is_write: acc.is_write,
                write_val: acc.write_val.clone(),
            }
        })
        .collect();

    let augmented_slice_spec = SymbolicSliceKernelSpec {
        kernel_name: spec.slice_spec.kernel_name.clone(),
        params: merged_params,
        slices: spec.slice_spec.slices.clone(),
        buffer_aliases: spec.slice_spec.buffer_aliases.clone(),
        preconditions: merged_preconditions,
        accesses: augmented_accesses,
    };

    let slice_report = SymbolicSliceVerifier::verify(prover, &augmented_slice_spec)?;
    let is_verified = slice_report.is_verified;

    Ok(InductiveEcsSweepReport {
        is_verified,
        loop_report,
        slice_report: Some(slice_report),
        total_elapsed_us: start.elapsed().as_micros() as u64,
    })
}

// =============================================================================
// AXIOM v7.0: Symbolic `Vec<T>` `(arr, len, cap)` & `Str` `(bytes, len, utf8_valid)`
// `QF_AUFBV` State Builders & Axiom Verifier
// =============================================================================

/// Symbolic `QF_AUFBV` representation of an owned growable `Vec<T>` state `(arr, len, cap)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymbolicVecState {
    pub elem_ty: String,
    pub arr_sort: SmtSort,
    pub arr: SymTerm,
    pub len: SymTerm,
    pub cap: SymTerm,
}

impl SymbolicVecState {
    /// Creates an initial symbolic `Vec<T>` parameter state with invariants `len <= cap <= max_cap`.
    pub fn symbolic_param(
        name: &str,
        elem_ty: impl Into<String>,
        max_cap: u64,
        decls: &mut Vec<(String, SmtSort)>,
    ) -> (Self, SymFormula) {
        let et = elem_ty.into();
        let arr_sort = super::vcgen::vec_elem_array_sort(&et);
        let arr_name = format!("__svec_arr_{name}");
        let len_name = format!("__svec_len_{name}");
        let cap_name = format!("__svec_cap_{name}");
        decls.push((arr_name.clone(), arr_sort));
        decls.push((len_name.clone(), SmtSort::BitVec(64)));
        decls.push((cap_name.clone(), SmtSort::BitVec(64)));
        let arr = SymTerm::Var(arr_name, arr_sort);
        let len = SymTerm::Var(len_name, SmtSort::BitVec(64));
        let cap = SymTerm::Var(cap_name, SmtSort::BitVec(64));
        let inv = SymFormula::Le(
            SymTerm::FuncApp("__bv64_unsigned".into(), vec![len.clone()], SmtSort::BitVec(64)),
            cap.clone(),
        )
        .and(SymFormula::Le(
            SymTerm::FuncApp("__bv64_unsigned".into(), vec![cap.clone()], SmtSort::BitVec(64)),
            SymTerm::ConstBv(max_cap, 64),
        ));
        (
            Self {
                elem_ty: et,
                arr_sort,
                arr,
                len,
                cap,
            },
            inv,
        )
    }

    /// Axiom for `vec_new<T>(c)`: `len == 0 && cap == c`.
    pub fn vec_new(
        fresh_arr_name: &str,
        elem_ty: impl Into<String>,
        cap: SymTerm,
        decls: &mut Vec<(String, SmtSort)>,
    ) -> Self {
        let et = elem_ty.into();
        let arr_sort = super::vcgen::vec_elem_array_sort(&et);
        decls.push((fresh_arr_name.to_string(), arr_sort));
        Self {
            elem_ty: et,
            arr_sort,
            arr: SymTerm::Var(fresh_arr_name.to_string(), arr_sort),
            len: SymTerm::ConstBv(0, 64),
            cap,
        }
    }

    /// Axiom for `vec_push(v, x)`: `len' == len + 1 && arr'[len] == x && cap' >= len'` + frame preservation.
    pub fn vec_push(&self, elem: SymTerm) -> Self {
        let next_arr = SymTerm::FuncApp(
            "__smt_store".into(),
            vec![self.arr.clone(), self.len.clone(), elem],
            self.arr_sort,
        );
        let next_len = SymTerm::Add(
            Box::new(self.len.clone()),
            Box::new(SymTerm::ConstBv(1, 64)),
        );
        let has_room = SymFormula::Lt(
            SymTerm::FuncApp(
                "__bv64_unsigned".into(),
                vec![self.len.clone()],
                SmtSort::BitVec(64),
            ),
            self.cap.clone(),
        );
        let cap_zero = SymFormula::Eq(self.cap.clone(), SymTerm::ConstBv(0, 64));
        let doubled = SymTerm::Mul(
            Box::new(self.cap.clone()),
            Box::new(SymTerm::ConstBv(2, 64)),
        );
        let doubled_ok = SymFormula::Ge(
            SymTerm::FuncApp(
                "__bv64_unsigned".into(),
                vec![doubled.clone()],
                SmtSort::BitVec(64),
            ),
            next_len.clone(),
        );
        let grown = SymTerm::Ite(
            Box::new(cap_zero),
            Box::new(SymTerm::ConstBv(4, 64)),
            Box::new(SymTerm::Ite(
                Box::new(doubled_ok),
                Box::new(doubled),
                Box::new(next_len.clone()),
            )),
        );
        let next_cap = SymTerm::Ite(
            Box::new(has_room),
            Box::new(self.cap.clone()),
            Box::new(grown),
        );
        Self {
            elem_ty: self.elem_ty.clone(),
            arr_sort: self.arr_sort,
            arr: next_arr,
            len: next_len,
            cap: next_cap,
        }
    }

    /// Bounds obligation for `vec_get`/`vec_set`: `idx < len`.
    pub fn bounds_obligation(&self, idx: &SymTerm) -> SymFormula {
        SymFormula::Lt(
            SymTerm::FuncApp("__bv64_unsigned".into(), vec![idx.clone()], SmtSort::BitVec(64)),
            self.len.clone(),
        )
    }

    /// Axiom for `vec_get(v, idx)`: `select(arr, idx)`.
    pub fn vec_get(&self, idx: SymTerm) -> SymTerm {
        let elem_sort = self
            .arr_sort
            .array_elem_sort()
            .unwrap_or(SmtSort::BitVec(64));
        SymTerm::FuncApp("__smt_select".into(), vec![self.arr.clone(), idx], elem_sort)
    }

    /// Axiom for `vec_set(v, idx, elem)`: `arr' == store(arr, idx, elem) && len' == len && cap' == cap`.
    pub fn vec_set(&self, idx: SymTerm, elem: SymTerm) -> Self {
        Self {
            elem_ty: self.elem_ty.clone(),
            arr_sort: self.arr_sort,
            arr: SymTerm::FuncApp(
                "__smt_store".into(),
                vec![self.arr.clone(), idx, elem],
                self.arr_sort,
            ),
            len: self.len.clone(),
            cap: self.cap.clone(),
        }
    }

    /// Axiom for `vec_pop(v)`: returns `(next_vec, is_some, popped_elem)`.
    pub fn vec_pop(&self) -> (Self, SymFormula, SymTerm) {
        let is_some = SymFormula::Gt(
            SymTerm::FuncApp(
                "__bv64_unsigned".into(),
                vec![self.len.clone()],
                SmtSort::BitVec(64),
            ),
            SymTerm::ConstBv(0, 64),
        );
        let last_idx = SymTerm::Sub(
            Box::new(self.len.clone()),
            Box::new(SymTerm::ConstBv(1, 64)),
        );
        let next_len = SymTerm::Ite(
            Box::new(is_some.clone()),
            Box::new(last_idx.clone()),
            Box::new(SymTerm::ConstBv(0, 64)),
        );
        let popped = self.vec_get(last_idx);
        (
            Self {
                elem_ty: self.elem_ty.clone(),
                arr_sort: self.arr_sort,
                arr: self.arr.clone(),
                len: next_len,
                cap: self.cap.clone(),
            },
            is_some,
            popped,
        )
    }

    /// Axiom for `vec_clear(v)`: `len' == 0 && cap' == cap`.
    pub fn vec_clear(&self) -> Self {
        Self {
            elem_ty: self.elem_ty.clone(),
            arr_sort: self.arr_sort,
            arr: self.arr.clone(),
            len: SymTerm::ConstBv(0, 64),
            cap: self.cap.clone(),
        }
    }

    /// Axiom for `vec_reserve(v, extra)`: `cap' >= len + extra && cap' >= cap && len' == len`.
    pub fn vec_reserve(&self, extra: SymTerm) -> Self {
        let needed = SymTerm::Add(Box::new(self.len.clone()), Box::new(extra));
        let cap_ok = SymFormula::Ge(
            SymTerm::FuncApp(
                "__bv64_unsigned".into(),
                vec![self.cap.clone()],
                SmtSort::BitVec(64),
            ),
            needed.clone(),
        );
        Self {
            elem_ty: self.elem_ty.clone(),
            arr_sort: self.arr_sort,
            arr: self.arr.clone(),
            len: self.len.clone(),
            cap: SymTerm::Ite(
                Box::new(cap_ok),
                Box::new(self.cap.clone()),
                Box::new(needed),
            ),
        }
    }
}

/// Symbolic `QF_AUFBV` representation of a verified RFC-3629 UTF-8 `Str` state `(bytes, len, utf8_valid)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SymbolicStrState {
    pub bytes: SymTerm,
    pub len: SymTerm,
    pub utf8_valid: SymTerm,
}

impl SymbolicStrState {
    /// Creates an initial symbolic `Str` parameter state with `len <= max_bytes && utf8_valid == true`.
    pub fn symbolic_param(
        name: &str,
        max_bytes: u64,
        decls: &mut Vec<(String, SmtSort)>,
    ) -> (Self, SymFormula) {
        let b_name = format!("__sstr_bytes_{name}");
        let l_name = format!("__sstr_len_{name}");
        let v_name = format!("__sstr_valid_{name}");
        decls.push((b_name.clone(), SmtSort::ArrayBv(8)));
        decls.push((l_name.clone(), SmtSort::BitVec(64)));
        decls.push((v_name.clone(), SmtSort::Bool));
        let bytes = SymTerm::Var(b_name, SmtSort::ArrayBv(8));
        let len = SymTerm::Var(l_name, SmtSort::BitVec(64));
        let utf8_valid = SymTerm::Var(v_name, SmtSort::Bool);
        let inv = SymFormula::Le(
            SymTerm::FuncApp("__bv64_unsigned".into(), vec![len.clone()], SmtSort::BitVec(64)),
            SymTerm::ConstBv(max_bytes, 64),
        )
        .and(SymFormula::Eq(utf8_valid.clone(), SymTerm::ConstBool(true)));
        (
            Self {
                bytes,
                len,
                utf8_valid,
            },
            inv,
        )
    }

    /// Axiom for `str_concat(a, b)`: `len' == len(a) + len(b)` and `utf8_valid' == utf8_valid(a) && utf8_valid(b)`.
    pub fn str_concat(&self, other: &Self) -> Self {
        let new_len = SymTerm::Add(Box::new(self.len.clone()), Box::new(other.len.clone()));
        let new_bytes = SymTerm::FuncApp(
            "__axiom_str_concat_bytes".into(),
            vec![
                self.bytes.clone(),
                self.len.clone(),
                other.bytes.clone(),
                other.len.clone(),
            ],
            SmtSort::ArrayBv(8),
        );
        let new_valid = SymTerm::Ite(
            Box::new(SymFormula::Eq(
                self.utf8_valid.clone(),
                SymTerm::ConstBool(true),
            )),
            Box::new(other.utf8_valid.clone()),
            Box::new(SymTerm::ConstBool(false)),
        );
        Self {
            bytes: new_bytes,
            len: new_len,
            utf8_valid: new_valid,
        }
    }

    /// Bounds obligation for `str_slice(s, lo, hi)`: `lo <= hi && hi <= len`.
    pub fn slice_bounds_obligation(&self, lo: &SymTerm, hi: &SymTerm) -> SymFormula {
        SymFormula::Le(
            SymTerm::FuncApp("__bv64_unsigned".into(), vec![lo.clone()], SmtSort::BitVec(64)),
            hi.clone(),
        )
        .and(SymFormula::Le(
            SymTerm::FuncApp("__bv64_unsigned".into(), vec![hi.clone()], SmtSort::BitVec(64)),
            self.len.clone(),
        ))
    }

    /// Axiom for `str_slice(s, lo, hi)`: `len' == hi - lo` and `utf8_valid' == utf8_valid(s)`.
    pub fn str_slice(&self, lo: SymTerm, hi: SymTerm) -> Self {
        let new_len = SymTerm::Sub(Box::new(hi.clone()), Box::new(lo.clone()));
        let new_bytes = SymTerm::FuncApp(
            "__axiom_str_slice_bytes".into(),
            vec![self.bytes.clone(), lo, hi],
            SmtSort::ArrayBv(8),
        );
        Self {
            bytes: new_bytes,
            len: new_len,
            utf8_valid: self.utf8_valid.clone(),
        }
    }

    /// Bounds obligation for `str_byte_at(s, idx)`: `idx < len`.
    pub fn byte_bounds_obligation(&self, idx: &SymTerm) -> SymFormula {
        SymFormula::Lt(
            SymTerm::FuncApp("__bv64_unsigned".into(), vec![idx.clone()], SmtSort::BitVec(64)),
            self.len.clone(),
        )
    }

    /// Discharges `premise => conclusion` in Z3 `QF_AUFBV`, returning `Ok(true)` on `unsat`.
    pub fn check_validity(
        prover: &mut Z3ProcessDriver,
        name: &str,
        decls: &[(String, SmtSort)],
        premise: SymFormula,
        conclusion: SymFormula,
    ) -> Result<SmtVerdict, VerificationError> {
        let vc = build_validity_vc(name, name, name, decls, premise, conclusion);
        prover.verify(&vc).map_err(|e| VerificationError::SmtError {
            solver: "z3".into(),
            details: e.to_string(),
        })
    }
}
