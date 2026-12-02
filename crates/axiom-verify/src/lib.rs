#![forbid(unsafe_code)]
#![allow(clippy::result_large_err)]
#![allow(clippy::large_enum_variant)]

pub mod error;
pub mod tier0;
pub mod tier1;
pub mod tier2;
pub mod tier3;

pub use error::{
    VerificationError, ERR_BUFFER_OUT_OF_BOUNDS, ERR_EFFECT_ROW_VIOLATION, ERR_FLOAT_NAN_OR_INF,
    ERR_LOOP_INVARIANT_VIOLATION, ERR_MISSING_CAPABILITY, ERR_NON_TERMINATING_PURE_FN,
    ERR_POSTCONDITION_VIOLATION, ERR_PRECONDITION_VIOLATION, ERR_SMT_SOLVER_FAILURE,
    ERR_TIER3_PROOF_REJECTED, ERR_UNACHIEVABLE_CONTRACT, ERR_VACUOUS_PRECONDITION,
};

pub use tier0::{
    CapabilityChecker, CapabilitySummary, CapabilityToken, EffectChecker, EffectLabel, EffectRow,
    EffectSummary, FunctionCapabilityReport, FunctionEffectReport, FunctionTotalityReport,
    SmtTotalityChecker, StandardCapabilityChecker, StandardEffectChecker, Tier0Checker,
    Tier0Report, TotalityChecker, TotalityStatus, TotalitySummary,
};

pub use tier1::{
    compute_wp, elem_byte_width_for_type, emit_smtlib2_query, format_expr_to_string,
    parse_smt_model, parse_z3_model, substitute_ret, synthesize_counterexample,
    synthesize_linear_loop_invariants, verify_inductive_ecs_sweep, CegisConfig, CegisEngine,
    CegisFailure, CegisResult, ConcreteEvaluator, ConcreteVal, CounterexampleError,
    CounterexampleModel, DijkstraWpEngine, ExecutionStep, FunctionVerificationReport,
    InductiveEcsSweepReport, InductiveEcsSweepSpec, InductiveLoopReport, InductiveLoopSpec,
    InductiveStateVar, InductiveThetaVerifier, SmtCounterexample, SmtError, SmtLogic, SmtModel,
    SmtProver, SmtSort, SmtValue, SmtVerdict, SymFormula, SymTerm, SymbolicSliceAccess,
    SymbolicSliceBinding, SymbolicSliceKernelSpec, SymbolicSliceReport, SymbolicSliceVerifier,
    SymbolicStrState, SymbolicVecState, Tier1Engine, Tier1ModuleReport, VCGen, VcError,
    VerificationCondition, Z3Config, Z3ProcessDriver, SMT_COUNTEREXAMPLE_SCHEMA,
};

pub use tier2::{
    BranchCoverageReport, BranchDecision, BranchPoint, ConcolicConfig, ConcolicEngine,
    ConcolicError, DeterministicMatrixReport, DstConfig, DstEngine, DstError, FaultKind,
    FaultSchedule, PathConstraint, SimulationOutcome, SimulationReport, SimulationTrace,
    SplitMix64, TraceEvent, VirtualClock,
};

pub use tier3::{
    derive_hoare_proof, translate_expr_to_stmt, translate_expr_to_term, translate_formula,
    BundleBuilder, KeyPair, LfProofEmitter, ManifestParams, Tier3Error,
};

/// Returns `true` when `expr` is an `extern_import` contract stub marker body.
pub fn is_extern_import_expr(expr: &axiom_codec::wire::ast::WireExpr) -> bool {
    use axiom_codec::wire::ast::WireExpr;
    match expr {
        WireExpr::FreeVar(s) => s == "extern_import",
        WireExpr::Call(func, _) => func == "extern_import",
        WireExpr::Ret(inner) => is_extern_import_expr(inner),
        WireExpr::Block(stmts) if !stmts.is_empty() => {
            stmts.last().is_some_and(is_extern_import_expr)
                && stmts[..stmts.len() - 1].iter().all(|s| {
                    matches!(s, WireExpr::Dup(_) | WireExpr::Drop(_) | WireExpr::ConstUnit)
                })
        }
        _ => false,
    }
}

/// Returns `true` when `func` is an external signature declaration (`{ extern_import() }`).
pub fn is_extern_import_func(func: &axiom_codec::wire::ast::WireFunc) -> bool {
    is_extern_import_expr(&func.body)
}

/// Returns `true` when `callee` follows the `<mod>__<fn>` cross-module import convention.
pub fn is_cross_module_callee(callee: &str) -> bool {
    let Some((imp_mod, imp_fn)) = callee.split_once("__") else {
        return false;
    };
    let valid_part = |s: &str| {
        let Some(first) = s.bytes().next() else {
            return false;
        };
        !s.starts_with('_')
            && (first.is_ascii_alphabetic() || first == b'_')
            && s.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
    };
    imp_mod != "axiom_rt"
        && imp_mod != "axiom_internal"
        && valid_part(imp_mod)
        && valid_part(imp_fn)
}
