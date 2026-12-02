#![forbid(unsafe_code)]

use super::counterexample::{
    coerce_bv_to_param_type, format_expr_to_string, ConcreteEvaluator, ConcreteVal,
    CounterexampleError, SmtCounterexample,
};
use super::smt::{SmtModel, SmtProver, SmtVerdict};
use super::vcgen::{compute_wp, DijkstraWpEngine, SymFormula};
use axiom_codec::wire::ast::{WireExpr, WireFunc};
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CegisConfig {
    pub max_iters: usize,
    pub timeout_ms: u64,
}

impl Default for CegisConfig {
    fn default() -> Self {
        Self {
            max_iters: 5,
            timeout_ms: 5000,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CegisResult {
    AlreadyVerified,
    Repaired {
        func: WireFunc,
        iterations: usize,
        counterexamples_cleared: usize,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CegisFailure {
    VacuousPrecondition {
        reason: String,
    },
    UnachievableContract {
        reason: String,
    },
    IterationLimitExceeded {
        iterations: usize,
        counterexamples_len: usize,
    },
    SolverError(String),
    InvariantViolation(String),
    CounterexampleSynthesis(String),
}

impl fmt::Display for CegisFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::VacuousPrecondition { reason } => write!(f, "Precondition is vacuous: {reason}"),
            Self::UnachievableContract { reason } => {
                write!(f, "Contract is unachievable: {reason}")
            }
            Self::IterationLimitExceeded {
                iterations,
                counterexamples_len,
            } => write!(
                f,
                "CEGIS iteration limit reached ({iterations} iters, {counterexamples_len} counterexamples)"
            ),
            Self::SolverError(msg) => write!(f, "SMT solver error: {msg}"),
            Self::InvariantViolation(msg) => write!(f, "Invariant violation: {msg}"),
            Self::CounterexampleSynthesis(msg) => write!(f, "Counterexample error: {msg}"),
        }
    }
}

impl std::error::Error for CegisFailure {}

pub struct CegisEngine {
    pub config: CegisConfig,
}

impl Default for CegisEngine {
    fn default() -> Self {
        Self::new(CegisConfig::default())
    }
}

impl CegisEngine {
    pub fn new(config: CegisConfig) -> Self {
        Self { config }
    }

    /// Pre-flight sanity check: `Pre` must be satisfiable, and `Pre /\ Post` must be jointly satisfiable.
    pub fn preflight_contract_sanity(
        &self,
        func: &WireFunc,
        prover: &mut impl SmtProver,
    ) -> Result<(), CegisFailure> {
        if !func.requires.is_empty() {
            let pre_script = format_pre_formula(func)?;
            let check_pre = prover
                .check_sat_raw(&pre_script)
                .map_err(|e| CegisFailure::SolverError(e.to_string()))?;
            if let SmtVerdict::Unsat = check_pre {
                return Err(CegisFailure::VacuousPrecondition {
                    reason: "Precondition is contradictory (unsat)".into(),
                });
            }
        }

        if !func.requires.is_empty() || !func.ensures.is_empty() {
            let joint_script = format_joint_pre_post_formula(func)?;
            let check_joint = prover
                .check_sat_raw(&joint_script)
                .map_err(|e| CegisFailure::SolverError(e.to_string()))?;
            if let SmtVerdict::Unsat = check_joint {
                return Err(CegisFailure::UnachievableContract {
                    reason: "Specification is mathematically unachievable (Pre && Post is unsat)"
                        .into(),
                });
            }
        }

        Ok(())
    }

    /// Enforces the strict contract immutability invariant (AGENTS.md Rule 5)
    pub fn assert_contract_immutability(
        original: &WireFunc,
        repaired: &WireFunc,
    ) -> Result<(), CegisFailure> {
        if original.requires != repaired.requires {
            return Err(CegisFailure::InvariantViolation(
                "requires clauses were altered".into(),
            ));
        }
        if original.ensures != repaired.ensures {
            return Err(CegisFailure::InvariantViolation(
                "ensures clauses were altered".into(),
            ));
        }
        if original.params != repaired.params {
            return Err(CegisFailure::InvariantViolation(
                "params were altered".into(),
            ));
        }
        if original.param_borrows != repaired.param_borrows {
            return Err(CegisFailure::InvariantViolation(
                "param_borrows were altered".into(),
            ));
        }
        if original.ret_type != repaired.ret_type {
            return Err(CegisFailure::InvariantViolation(
                "ret_type was altered".into(),
            ));
        }
        if original.effects != repaired.effects {
            return Err(CegisFailure::InvariantViolation(
                "effects were altered".into(),
            ));
        }
        Ok(())
    }

    /// Executes the bounded CEGIS self-repair loop
    pub fn repair_loop(
        &self,
        func: &WireFunc,
        prover: &mut impl SmtProver,
    ) -> Result<CegisResult, CegisFailure> {
        self.preflight_contract_sanity(func, prover)?;

        let vc_orig = compute_wp(func).map_err(|e| CegisFailure::SolverError(e.to_string()))?;
        let init_verdict = prover
            .verify_vc(&vc_orig)
            .map_err(|e| CegisFailure::SolverError(e.to_string()))?;

        let first_cex = match init_verdict {
            SmtVerdict::Unsat => return Ok(CegisResult::AlreadyVerified),
            SmtVerdict::Sat(model) => Self::model_to_counterexample(func, &model)?,
            SmtVerdict::Unknown { reason } => {
                return Err(CegisFailure::SolverError(format!(
                    "Initial check unknown: {reason}"
                )))
            }
        };

        let mut bank = vec![first_cex];
        let mut current_body = func.body.clone();

        for iter in 1..=self.config.max_iters {
            let last_cex = bank.last().unwrap();
            let candidates = self.generate_candidate_mutations(&current_body, last_cex);
            let viable = self.prune_candidates(candidates, &bank, func);

            let mut repaired_candidate = None;

            for cand_body in viable {
                let mut test_func = func.clone();
                test_func.body = cand_body.clone();

                let vc = compute_wp(&test_func)
                    .map_err(|e| CegisFailure::SolverError(e.to_string()))?;

                let check = prover
                    .verify_vc(&vc)
                    .map_err(|e| CegisFailure::SolverError(e.to_string()))?;

                match check {
                    SmtVerdict::Unsat => {
                        repaired_candidate = Some(test_func);
                        break;
                    }
                    SmtVerdict::Sat(model) => {
                        if let Ok(new_cex) = Self::model_to_counterexample(&test_func, &model) {
                            if !bank.iter().any(|c| {
                                c.counterexample_model.inputs
                                    == new_cex.counterexample_model.inputs
                            }) {
                                bank.push(new_cex);
                                current_body = cand_body;
                                break;
                            }
                        }
                    }
                    SmtVerdict::Unknown { .. } => continue,
                }
            }

            if let Some(repaired) = repaired_candidate {
                Self::assert_contract_immutability(func, &repaired)?;
                return Ok(CegisResult::Repaired {
                    func: repaired,
                    iterations: iter,
                    counterexamples_cleared: bank.len(),
                });
            }
        }

        Err(CegisFailure::IterationLimitExceeded {
            iterations: self.config.max_iters,
            counterexamples_len: bank.len(),
        })
    }

    fn model_to_counterexample(
        func: &WireFunc,
        model: &SmtModel,
    ) -> Result<SmtCounterexample, CegisFailure> {
        let mut inputs = std::collections::BTreeMap::new();
        for (k, v) in &model.assignments {
            let param_ty = k
                .strip_prefix("v_")
                .and_then(|idx_str| idx_str.parse::<usize>().ok())
                .and_then(|idx_1| idx_1.checked_sub(1))
                .and_then(|idx| func.params.get(idx))
                .map(|s| s.as_str());

            let val = match v {
                super::smt::SmtValue::BitVec { val, .. } => {
                    if let Some(ty) = param_ty {
                        coerce_bv_to_param_type(*val, ty)
                    } else {
                        ConcreteVal::U64(*val)
                    }
                }
                super::smt::SmtValue::Int(n) => {
                    if let Some(ty) = param_ty {
                        coerce_bv_to_param_type(*n as u64, ty)
                    } else {
                        ConcreteVal::I64(*n)
                    }
                }
                super::smt::SmtValue::Bool(b) => ConcreteVal::Bool(*b),
                super::smt::SmtValue::Raw(s) => ConcreteVal::String(s.clone()),
            };
            inputs.insert(k.clone(), val);
        }

        let record = ConcreteEvaluator::evaluate(func, &inputs)
            .map_err(|e| CegisFailure::CounterexampleSynthesis(e.to_string()))?;

        let mut failing_clause_idx = 0;
        let mut failing_clause_str = String::from("ensures");
        let mut found_failure = false;

        for (idx, ens) in func.ensures.iter().enumerate() {
            let is_satisfied = super::counterexample::evaluate_contract_clause(
                ens,
                &inputs,
                &record.return_val,
                func,
            )
            .map_err(|e| CegisFailure::CounterexampleSynthesis(e.to_string()))?;
            if !is_satisfied {
                failing_clause_idx = idx;
                failing_clause_str = format_expr_to_string(ens);
                found_failure = true;
                break;
            }
        }

        if !found_failure {
            return Err(CegisFailure::CounterexampleSynthesis(
                CounterexampleError::NoViolatedClause.to_string(),
            ));
        }

        let mut evaluated_values = inputs.clone();
        evaluated_values.insert("ret".into(), record.return_val.clone());
        evaluated_values.insert("predicate_truth".into(), ConcreteVal::Bool(false));

        Ok(SmtCounterexample {
            schema: super::counterexample::SMT_COUNTEREXAMPLE_SCHEMA.into(),
            status: "VERIFICATION_FAILED".into(),
            error_code: "E0310_POSTCONDITION_VIOLATION".into(),
            function_name: func.name.clone(),
            violated_clause_index: failing_clause_idx,
            violated_clause: failing_clause_str,
            source_span: None,
            counterexample_model: super::counterexample::CounterexampleModel {
                inputs,
                evaluated_return: record.return_val,
                branch_trace: record.branch_trace,
                execution_trace: record.execution_trace,
                evaluated_values,
                predicate_truth: false,
            },
            actionable_guidance: "Counterexample synthesized from SMT model".into(),
        })
    }

    /// Path-directed candidate mutation generator
    pub fn generate_candidate_mutations(
        &self,
        body: &WireExpr,
        cex: &SmtCounterexample,
    ) -> Vec<WireExpr> {
        let mut candidates = Vec::new();
        let target_branch = cex.counterexample_model.branch_trace.first();

        Self::mutate_expr(body, target_branch.map(|s| s.as_str()), &mut candidates);
        candidates
    }

    fn mutate_expr(expr: &WireExpr, _target_branch: Option<&str>, out: &mut Vec<WireExpr>) {
        match expr {
            WireExpr::Gamma(cond, then_b, else_b) => {
                out.push(WireExpr::Gamma(
                    cond.clone(),
                    else_b.clone(),
                    then_b.clone(),
                ));

                let mut cond_muts = Vec::new();
                Self::mutate_relational_op(cond, &mut cond_muts);
                for c_mut in cond_muts {
                    out.push(WireExpr::Gamma(
                        Box::new(c_mut),
                        then_b.clone(),
                        else_b.clone(),
                    ));
                }

                let mut then_muts = Vec::new();
                Self::mutate_expr(then_b, _target_branch, &mut then_muts);
                for t in then_muts {
                    out.push(WireExpr::Gamma(cond.clone(), Box::new(t), else_b.clone()));
                }

                let mut else_muts = Vec::new();
                Self::mutate_expr(else_b, _target_branch, &mut else_muts);
                for e in else_muts {
                    out.push(WireExpr::Gamma(cond.clone(), then_b.clone(), Box::new(e)));
                }
            }

            WireExpr::Sub(l, r) => {
                if matches!(**r, WireExpr::ConstI64(1) | WireExpr::ConstU64(1)) {
                    out.push(*l.clone());
                }
                out.push(WireExpr::Add(l.clone(), r.clone()));
                let mut l_muts = Vec::new();
                Self::mutate_expr(l, _target_branch, &mut l_muts);
                for m in l_muts {
                    out.push(WireExpr::Sub(Box::new(m), r.clone()));
                }
            }

            WireExpr::Add(l, r) => {
                if matches!(**r, WireExpr::ConstI64(1) | WireExpr::ConstU64(1)) {
                    out.push(*l.clone());
                }
                out.push(WireExpr::Sub(l.clone(), r.clone()));
                let mut l_muts = Vec::new();
                Self::mutate_expr(l, _target_branch, &mut l_muts);
                for m in l_muts {
                    out.push(WireExpr::Add(Box::new(m), r.clone()));
                }
            }

            WireExpr::Binary(op, l, r) => {
                let mut rel_muts = Vec::new();
                Self::mutate_relational_op(expr, &mut rel_muts);
                out.extend(rel_muts);

                let mut l_muts = Vec::new();
                Self::mutate_expr(l, _target_branch, &mut l_muts);
                for m in l_muts {
                    out.push(WireExpr::Binary(op.clone(), Box::new(m), r.clone()));
                }

                let mut r_muts = Vec::new();
                Self::mutate_expr(r, _target_branch, &mut r_muts);
                for m in r_muts {
                    out.push(WireExpr::Binary(op.clone(), l.clone(), Box::new(m)));
                }
            }

            WireExpr::Le(l, r) => {
                out.push(WireExpr::Binary("<".into(), l.clone(), r.clone()));
                out.push(WireExpr::Binary(">=".into(), l.clone(), r.clone()));
            }

            WireExpr::Eq(l, r) => {
                out.push(WireExpr::Binary("!=".into(), l.clone(), r.clone()));
            }

            WireExpr::Var(idx) => {
                let var_e = WireExpr::Var(*idx);
                let zero = WireExpr::ConstI64(0);
                let guard = WireExpr::Binary(
                    "<".into(),
                    Box::new(var_e.clone()),
                    Box::new(zero.clone()),
                );
                let neg = WireExpr::Sub(Box::new(zero), Box::new(var_e.clone()));
                out.push(WireExpr::Gamma(
                    Box::new(guard),
                    Box::new(neg),
                    Box::new(var_e),
                ));
            }

            WireExpr::Let(val, body) => {
                let mut val_muts = Vec::new();
                Self::mutate_expr(val, _target_branch, &mut val_muts);
                for v in val_muts {
                    out.push(WireExpr::Let(Box::new(v), body.clone()));
                }

                let mut body_muts = Vec::new();
                Self::mutate_expr(body, _target_branch, &mut body_muts);
                for b in body_muts {
                    out.push(WireExpr::Let(val.clone(), Box::new(b)));
                }
            }

            WireExpr::Block(stmts) => {
                for (i, stmt) in stmts.iter().enumerate() {
                    let mut s_muts = Vec::new();
                    Self::mutate_expr(stmt, _target_branch, &mut s_muts);
                    for m in s_muts {
                        let mut new_stmts = stmts.clone();
                        new_stmts[i] = m;
                        out.push(WireExpr::Block(new_stmts));
                    }
                }
            }

            _ => {}
        }
    }

    fn mutate_relational_op(expr: &WireExpr, out: &mut Vec<WireExpr>) {
        match expr {
            WireExpr::Le(l, r) => {
                out.push(WireExpr::Binary("<".into(), l.clone(), r.clone()));
                out.push(WireExpr::Binary(">=".into(), l.clone(), r.clone()));
            }
            WireExpr::Binary(op, l, r) => match op.as_str() {
                "<" => {
                    out.push(WireExpr::Binary("<=".into(), l.clone(), r.clone()));
                    out.push(WireExpr::Binary(">=".into(), l.clone(), r.clone()));
                }
                "<=" => {
                    out.push(WireExpr::Binary("<".into(), l.clone(), r.clone()));
                    out.push(WireExpr::Binary(">".into(), l.clone(), r.clone()));
                }
                ">" => {
                    out.push(WireExpr::Binary(">=".into(), l.clone(), r.clone()));
                    out.push(WireExpr::Binary("<=".into(), l.clone(), r.clone()));
                }
                ">=" => {
                    out.push(WireExpr::Binary(">".into(), l.clone(), r.clone()));
                    out.push(WireExpr::Binary("<".into(), l.clone(), r.clone()));
                }
                "==" => out.push(WireExpr::Binary("!=".into(), l.clone(), r.clone())),
                "!=" => out.push(WireExpr::Binary("==".into(), l.clone(), r.clone())),
                "&&" => {
                    let mut l_muts = Vec::new();
                    Self::mutate_relational_op(l, &mut l_muts);
                    for lm in l_muts {
                        out.push(WireExpr::Binary("&&".into(), Box::new(lm), r.clone()));
                    }
                    let mut r_muts = Vec::new();
                    Self::mutate_relational_op(r, &mut r_muts);
                    for rm in r_muts {
                        out.push(WireExpr::Binary("&&".into(), l.clone(), Box::new(rm)));
                    }
                }
                "||" => {
                    let mut l_muts = Vec::new();
                    Self::mutate_relational_op(l, &mut l_muts);
                    for lm in l_muts {
                        out.push(WireExpr::Binary("||".into(), Box::new(lm), r.clone()));
                    }
                    let mut r_muts = Vec::new();
                    Self::mutate_relational_op(r, &mut r_muts);
                    for rm in r_muts {
                        out.push(WireExpr::Binary("||".into(), l.clone(), Box::new(rm)));
                    }
                }
                _ => {}
            },
            _ => {}
        }
    }

    /// Prunes candidates in microseconds by executing them against all accumulated counterexamples
    pub fn prune_candidates(
        &self,
        candidates: Vec<WireExpr>,
        bank: &[SmtCounterexample],
        func: &WireFunc,
    ) -> Vec<WireExpr> {
        let mut viable = Vec::new();

        'cand_loop: for cand in candidates {
            let mut test_func = func.clone();
            test_func.body = cand.clone();

            for cex in bank {
                let rec =
                    match ConcreteEvaluator::evaluate(&test_func, &cex.counterexample_model.inputs)
                    {
                        Ok(r) => r,
                        Err(_) => continue 'cand_loop,
                    };

                for ens in &func.ensures {
                    let ok = super::counterexample::evaluate_contract_clause(
                        ens,
                        &cex.counterexample_model.inputs,
                        &rec.return_val,
                        func,
                    )
                    .unwrap_or(false);
                    if !ok {
                        continue 'cand_loop;
                    }
                }
            }

            viable.push(cand);
        }

        viable
    }
}

fn format_pre_formula(func: &WireFunc) -> Result<String, CegisFailure> {
    let engine = DijkstraWpEngine::for_func(func);
    let (logic, declarations, sym_env, _) = engine.build_func_declarations(func);

    let mut pre_f = SymFormula::True;
    for req in &func.requires {
        let f = engine
            .sym_expr_to_formula(req, &sym_env, None)
            .map_err(|e| CegisFailure::SolverError(e.to_string()))?;
        pre_f = pre_f.and(f);
    }

    let mut out = String::with_capacity(256);
    out.push_str(&format!("(set-logic {})\n", logic.smt_name()));
    for (name, sort) in &declarations {
        out.push_str(&format!("(declare-const {name} {})\n", sort.smt_name()));
    }
    out.push_str("(assert ");
    super::vcgen::serialize_formula(&pre_f, logic, &mut out);
    out.push_str(")\n(check-sat)\n");
    Ok(out)
}

fn format_joint_pre_post_formula(func: &WireFunc) -> Result<String, CegisFailure> {
    let engine = DijkstraWpEngine::for_func(func);
    let (logic, mut declarations, sym_env, ret_sort) = engine.build_func_declarations(func);
    declarations.push(("ret".into(), ret_sort));

    let mut formula = SymFormula::True;
    for req in &func.requires {
        let f = engine
            .sym_expr_to_formula(req, &sym_env, None)
            .map_err(|e| CegisFailure::SolverError(e.to_string()))?;
        formula = formula.and(f);
    }
    for ens in &func.ensures {
        let f = engine
            .sym_expr_to_formula(ens, &sym_env, Some(ret_sort))
            .map_err(|e| CegisFailure::SolverError(e.to_string()))?;
        formula = formula.and(f);
    }

    let mut out = String::with_capacity(256);
    out.push_str(&format!("(set-logic {})\n", logic.smt_name()));
    for (name, sort) in &declarations {
        out.push_str(&format!("(declare-const {name} {})\n", sort.smt_name()));
    }
    out.push_str("(assert ");
    super::vcgen::serialize_formula(&formula, logic, &mut out);
    out.push_str(")\n(check-sat)\n");
    Ok(out)
}
