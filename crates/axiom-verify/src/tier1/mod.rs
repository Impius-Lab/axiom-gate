#![forbid(unsafe_code)]

pub mod cegis;
pub mod counterexample;
pub mod inductive_theta;
pub mod smt;
pub mod symbolic_slice;
pub mod vcgen;

pub use cegis::{CegisConfig, CegisEngine, CegisFailure, CegisResult};
pub use counterexample::{
    format_expr_to_string, parse_fp_sexpr_to_f64, parse_z3_model, sign_extend_bv, substitute_ret,
    synthesize_counterexample, ConcreteEvaluator, ConcreteVal, CounterexampleError,
    CounterexampleModel, ExecutionStep, SmtCounterexample, SMT_COUNTEREXAMPLE_SCHEMA,
};
pub use inductive_theta::{
    synthesize_linear_loop_invariants, InductiveLoopReport, InductiveLoopSpec, InductiveStateVar,
    InductiveThetaVerifier,
};
pub use smt::{
    parse_z3_model as parse_smt_model, SmtError, SmtModel, SmtProver, SmtValue, SmtVerdict,
    Z3Config, Z3ProcessDriver,
};
pub use symbolic_slice::{
    elem_byte_width_for_type, verify_inductive_ecs_sweep, InductiveEcsSweepReport,
    InductiveEcsSweepSpec, SymbolicSliceAccess, SymbolicSliceBinding, SymbolicSliceKernelSpec,
    SymbolicSliceReport, SymbolicSliceVerifier, SymbolicStrState, SymbolicVecState,
};
pub use vcgen::{
    compute_wp, emit_smtlib2_query, expr_uses_linear_mem, expr_uses_v70_collections,
    func_uses_linear_mem, func_uses_machine_integers, func_uses_v70_collections,
    is_cap_param_type, is_str_param_type, parse_axiom_type_sort, parse_vec_param_type,
    vec_elem_array_sort, DijkstraWpEngine, SmtLogic, SmtSort, SymFormula, SymTerm, VCGen, VcError,
    VerificationCondition, LINEAR_MEM_MAX_WORDS, MAX_STR_BYTES, MAX_VEC_ELEMENTS,
};

use crate::error::{VerificationError, ERR_BUFFER_OUT_OF_BOUNDS, ERR_FLOAT_NAN_OR_INF};
use axiom_codec::wire::ast::{WireDecl, WireFunc, WireModule};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FunctionVerificationReport {
    pub function_name: String,
    pub is_verified: bool,
    pub obligations_count: usize,
    pub counterexample: Option<SmtCounterexample>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Tier1ModuleReport {
    pub status: String,
    pub functions: BTreeMap<String, FunctionVerificationReport>,
    pub total_obligations: usize,
    pub duration_us: u64,
}

pub struct Tier1Engine {
    pub prover: Z3ProcessDriver,
    pub vcgen: DijkstraWpEngine,
    pub cegis: CegisEngine,
}

impl Tier1Engine {
    pub fn new(config: Z3Config) -> Result<Self, SmtError> {
        let prover = Z3ProcessDriver::new(config)?;
        let vcgen = DijkstraWpEngine::new(false);
        let cegis = CegisEngine::new(CegisConfig::default());
        Ok(Self {
            prover,
            vcgen,
            cegis,
        })
    }

    pub fn with_prover(prover: Z3ProcessDriver) -> Self {
        Self {
            prover,
            vcgen: DijkstraWpEngine::new(false),
            cegis: CegisEngine::new(CegisConfig::default()),
        }
    }

    pub fn verify_function(
        &mut self,
        func: &WireFunc,
    ) -> Result<FunctionVerificationReport, VerificationError> {
        let vcgen = DijkstraWpEngine::for_func(func);
        self.verify_function_with_vcgen(func, &vcgen)
    }

    pub fn verify_function_in_module(
        &mut self,
        func: &WireFunc,
        module: &WireModule,
    ) -> Result<FunctionVerificationReport, VerificationError> {
        let vcgen = DijkstraWpEngine::for_func_in_module(func, module);
        self.verify_function_with_vcgen(func, &vcgen)
    }

    fn verify_function_with_vcgen(
        &mut self,
        func: &WireFunc,
        vcgen: &DijkstraWpEngine,
    ) -> Result<FunctionVerificationReport, VerificationError> {
        let vcs = vcgen
            .generate_vcs(func)
            .map_err(|e| VerificationError::SmtError {
                solver: "vcgen".into(),
                details: e.to_string(),
            })?;

        let obligations_count = vcs.len();
        for vc in &vcs {
            let verdict = self
                .prover
                .verify(vc)
                .map_err(|e| VerificationError::SmtError {
                    solver: "z3".into(),
                    details: e.to_string(),
                })?;

            match verdict {
                SmtVerdict::Unsat => {}
                SmtVerdict::Sat(model) => {
                    let is_oob = vc.clause_description.contains(ERR_BUFFER_OUT_OF_BOUNDS)
                        || vc.obligation_name.contains(ERR_BUFFER_OUT_OF_BOUNDS);
                    let is_nan_or_inf = vc.clause_description.contains(ERR_FLOAT_NAN_OR_INF)
                        || vc.obligation_name.contains(ERR_FLOAT_NAN_OR_INF);
                    let cex = if is_oob {
                        let inputs = extract_model_inputs(func, &model);
                        SmtCounterexample {
                            schema: SMT_COUNTEREXAMPLE_SCHEMA.into(),
                            status: "VERIFICATION_FAILED".into(),
                            error_code: ERR_BUFFER_OUT_OF_BOUNDS.into(),
                            function_name: func.name.clone(),
                            violated_clause_index: vc.clause_index,
                            violated_clause: vc.clause_description.clone(),
                            source_span: None,
                            counterexample_model: CounterexampleModel {
                                inputs: inputs.clone(),
                                evaluated_return: ConcreteVal::Unit,
                                branch_trace: Vec::new(),
                                execution_trace: Vec::new(),
                                evaluated_values: inputs.clone(),
                                predicate_truth: false,
                            },
                            actionable_guidance: if vc.clause_description.contains("slice_load_")
                                || vc.clause_description.contains("slice_get_")
                                || vc.clause_description.contains("slice_set_")
                            {
                                format!(
                                    "Function '{}' violated slice bounds (index < slice_len): '{}' under Z3 inputs {:?}",
                                    func.name, vc.clause_description, inputs
                                )
                            } else {
                                format!(
                                    "Function '{}' violated linear buffer bounds (< {} words): '{}' under Z3 inputs {:?}",
                                    func.name, LINEAR_MEM_MAX_WORDS, vc.clause_description, inputs
                                )
                            },
                        }
                    } else if is_nan_or_inf {
                        let inputs = extract_model_inputs(func, &model);
                        let (eval_ret, branch_trace, execution_trace, eval_vals) =
                            match ConcreteEvaluator::evaluate(func, &inputs) {
                                Ok(rec) => {
                                    let mut ev = inputs.clone();
                                    ev.insert("ret".into(), rec.return_val.clone());
                                    (
                                        rec.return_val,
                                        rec.branch_trace,
                                        rec.execution_trace,
                                        ev,
                                    )
                                }
                                Err(_) => (
                                    ConcreteVal::Float(f64::NAN),
                                    Vec::new(),
                                    Vec::new(),
                                    inputs.clone(),
                                ),
                            };
                        SmtCounterexample {
                            schema: SMT_COUNTEREXAMPLE_SCHEMA.into(),
                            status: "VERIFICATION_FAILED".into(),
                            error_code: ERR_FLOAT_NAN_OR_INF.into(),
                            function_name: func.name.clone(),
                            violated_clause_index: vc.clause_index,
                            violated_clause: vc.clause_description.clone(),
                            source_span: None,
                            counterexample_model: CounterexampleModel {
                                inputs: inputs.clone(),
                                evaluated_return: eval_ret.clone(),
                                branch_trace,
                                execution_trace,
                                evaluated_values: eval_vals,
                                predicate_truth: false,
                            },
                            actionable_guidance: format!(
                                "Function '{}' may produce IEEE-754 NaN or Infinity ({}) under Z3 inputs {:?}; add finite range/non-zero guards on f32/f64 operands",
                                func.name, eval_ret, inputs
                            ),
                        }
                    } else {
                        match counterexample::synthesize_counterexample(
                            func,
                            &model.raw_sexpr,
                            None,
                        ) {
                            Ok(c) => c,
                            Err(_) => {
                                let inputs = extract_model_inputs(func, &model);
                                let clause_str = func
                                    .ensures
                                    .get(vc.clause_index)
                                    .map(counterexample::format_expr_to_string)
                                    .unwrap_or_else(|| vc.clause_description.clone());
                                SmtCounterexample {
                                    schema: SMT_COUNTEREXAMPLE_SCHEMA.into(),
                                    status: "VERIFICATION_FAILED".into(),
                                    error_code: "E0310_POSTCONDITION_VIOLATION".into(),
                                    function_name: func.name.clone(),
                                    violated_clause_index: vc.clause_index,
                                    violated_clause: clause_str.clone(),
                                    source_span: None,
                                    counterexample_model: CounterexampleModel {
                                        inputs: inputs.clone(),
                                        evaluated_return: ConcreteVal::Unit,
                                        branch_trace: Vec::new(),
                                        execution_trace: Vec::new(),
                                        evaluated_values: inputs.clone(),
                                        predicate_truth: false,
                                    },
                                    actionable_guidance: format!(
                                        "Function '{}' violated obligation '{}' under Z3 model inputs {:?}",
                                        func.name, clause_str, inputs
                                    ),
                                }
                            }
                        }
                    };

                    return Ok(FunctionVerificationReport {
                        function_name: func.name.clone(),
                        is_verified: false,
                        obligations_count,
                        counterexample: Some(cex),
                    });
                }
                SmtVerdict::Unknown { reason } => {
                    return Err(VerificationError::SmtError {
                        solver: "z3".into(),
                        details: format!("Z3 returned unknown: {reason}"),
                    });
                }
            }
        }

        Ok(FunctionVerificationReport {
            function_name: func.name.clone(),
            is_verified: true,
            obligations_count,
            counterexample: None,
        })
    }

    pub fn verify_module(
        &mut self,
        module: &WireModule,
    ) -> Result<Tier1ModuleReport, VerificationError> {
        let start = std::time::Instant::now();
        let mut reports = BTreeMap::new();
        let mut total_obs = 0;
        let mut all_passed = true;

        for decl in &module.decls {
            if let WireDecl::Func(f) = decl {
                let report = self.verify_function_in_module(f, module)?;
                total_obs += report.obligations_count;
                if !report.is_verified {
                    all_passed = false;
                }
                reports.insert(f.name.clone(), report);
            }
        }

        Ok(Tier1ModuleReport {
            status: if all_passed {
                "PASSED".into()
            } else {
                "FAILED".into()
            },
            functions: reports,
            total_obligations: total_obs,
            duration_us: start.elapsed().as_micros() as u64,
        })
    }

    pub fn repair_function(&mut self, func: &WireFunc) -> Result<CegisResult, CegisFailure> {
        self.cegis.repair_loop(func, &mut self.prover)
    }
}

pub(crate) fn extract_model_inputs(
    func: &WireFunc,
    model: &SmtModel,
) -> BTreeMap<String, ConcreteVal> {
    let mut inputs = counterexample::parse_z3_model(&model.raw_sexpr).unwrap_or_default();
    for (k, v) in &model.assignments {
        if inputs.contains_key(k) {
            continue;
        }
        let cv = match v {
            SmtValue::BitVec { val, .. } => Some(ConcreteVal::U64(*val)),
            SmtValue::Int(n) => Some(ConcreteVal::I64(*n)),
            SmtValue::Bool(b) => Some(ConcreteVal::Bool(*b)),
            SmtValue::Raw(_) => None,
        };
        if let Some(c) = cv {
            inputs.insert(k.clone(), c);
        }
    }
    inputs.retain(|k, _| {
        !k.starts_with("__mem")
            && !k.starts_with("__theta_")
            && !k.starts_with("__let_")
            && !k.starts_with("__mut_")
            && !k.starts_with("__opaque_")
            && !k.starts_with("__axiom_")
    });
    for (i, p_ty) in func.params.iter().enumerate() {
        let key_v = format!("v_{}", i + 1);
        if vcgen::parse_slice_param_type(p_ty).is_some() {
            let len_key = format!("len__param_{i}");
            let len_u = inputs.get(&len_key).and_then(|v| v.as_u64()).unwrap_or(0);
            inputs.insert(key_v, ConcreteVal::String(format!("slice(len={len_u})")));
            continue;
        }
        if let Some(val) = inputs.get_mut(&key_v) {
            if let Some(bits) = val.as_u64() {
                *val = counterexample::coerce_bv_to_param_type(bits, p_ty);
            }
        } else {
            inputs.insert(key_v, counterexample::coerce_bv_to_param_type(0, p_ty));
        }
    }
    inputs
}
