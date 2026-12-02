#![forbid(unsafe_code)]

use axiom_codec::diagnostic::{DiagnosticGraph, Severity, SourceSpan};
use serde::{Deserialize, Serialize};
use std::fmt;

/// Standardized diagnostic codes for Tier 0 and Tier 1 verification
pub const ERR_BUFFER_OUT_OF_BOUNDS: &str = "E0209_BUFFER_OUT_OF_BOUNDS";
pub const ERR_FLOAT_NAN_OR_INF: &str = "E0210_FLOAT_NAN_OR_INF";
pub const ERR_EFFECT_ROW_VIOLATION: &str = "E0301_EFFECT_ROW_VIOLATION";
pub const ERR_MISSING_CAPABILITY: &str = "E0302_MISSING_CAPABILITY";
pub const ERR_NON_TERMINATING_PURE_FN: &str = "E0303_NON_TERMINATING_PURE_FN";
pub const ERR_POSTCONDITION_VIOLATION: &str = "E0310_POSTCONDITION_VIOLATION";
pub const ERR_PRECONDITION_VIOLATION: &str = "E0311_PRECONDITION_VIOLATION";
pub const ERR_LOOP_INVARIANT_VIOLATION: &str = "E0312_LOOP_INVARIANT_VIOLATION";
pub const ERR_UNACHIEVABLE_CONTRACT: &str = "E0313_UNACHIEVABLE_CONTRACT";
pub const ERR_VACUOUS_PRECONDITION: &str = "E0314_VACUOUS_PRECONDITION";
pub const ERR_SMT_SOLVER_FAILURE: &str = "E0320_SMT_SOLVER_FAILURE";
pub const ERR_TIER3_PROOF_REJECTED: &str = "E0330_TIER3_PROOF_REJECTED";

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum VerificationError {
    /// E0301: Observed effect is not subsumed by the declared effect row
    EffectRowViolation {
        function_name: String,
        observed_effect: String,
        declared_effects: Vec<String>,
        is_pure: bool,
        message: String,
        actionable_guidance: String,
    },

    /// E0302: Invocation of privileged effect without required capability token or manifest grant
    MissingCapability {
        function_name: String,
        missing_capability: String,
        required_for_effect: String,
        message: String,
        actionable_guidance: String,
    },

    /// E0303: Function declared [pure] fails totality / well-founded ranking obligation
    NonTerminatingPureFn {
        function_name: String,
        call_site: String,
        ranking_metric: String,
        counterexample_inputs: Option<serde_json::Value>,
        message: String,
        actionable_guidance: String,
    },

    /// E0209: Linear memory buffer load/store index exceeds 65,536-word bound
    BufferOutOfBounds {
        function_name: String,
        violated_clause: String,
        counterexample_model: serde_json::Value,
    },

    /// E0210: IEEE-754 floating-point operation may produce NaN or +/-Infinity
    FloatNanOrInf {
        function_name: String,
        violated_clause: String,
        counterexample_model: serde_json::Value,
    },

    /// E0310: Postcondition violated by function body
    PostconditionViolation {
        function_name: String,
        violated_clause_index: usize,
        violated_clause: String,
        counterexample_model: serde_json::Value,
    },

    /// E0311: Precondition violation
    PreconditionViolation {
        function_name: String,
        clause: String,
        message: String,
    },

    /// E0312: Loop invariant violation
    LoopInvariantViolation {
        function_name: String,
        invariant_clause: String,
        message: String,
    },

    /// E0313: Unachievable contract (Pre /\ Post is unsat)
    UnachievableContract {
        function_name: String,
        reason: String,
    },

    /// E0314: Vacuous precondition (Pre is unsat)
    VacuousPrecondition {
        function_name: String,
        reason: String,
    },

    /// E0320: SMT solver process error, timeout, or failure
    SmtError {
        solver: String,
        details: String,
    },

    /// E0330: Tier 3 LF Proof emission, derivation, or TCB check failure
    Tier3ProofFailure {
        function_name: String,
        reason: String,
    },
}

impl VerificationError {
    pub fn error_code(&self) -> &'static str {
        match self {
            Self::EffectRowViolation { .. } => ERR_EFFECT_ROW_VIOLATION,
            Self::MissingCapability { .. } => ERR_MISSING_CAPABILITY,
            Self::NonTerminatingPureFn { .. } => ERR_NON_TERMINATING_PURE_FN,
            Self::BufferOutOfBounds { .. } => ERR_BUFFER_OUT_OF_BOUNDS,
            Self::FloatNanOrInf { .. } => ERR_FLOAT_NAN_OR_INF,
            Self::PostconditionViolation { .. } => ERR_POSTCONDITION_VIOLATION,
            Self::PreconditionViolation { .. } => ERR_PRECONDITION_VIOLATION,
            Self::LoopInvariantViolation { .. } => ERR_LOOP_INVARIANT_VIOLATION,
            Self::UnachievableContract { .. } => ERR_UNACHIEVABLE_CONTRACT,
            Self::VacuousPrecondition { .. } => ERR_VACUOUS_PRECONDITION,
            Self::SmtError { .. } => ERR_SMT_SOLVER_FAILURE,
            Self::Tier3ProofFailure { .. } => ERR_TIER3_PROOF_REJECTED,
        }
    }

    pub fn to_diagnostic_graph(&self) -> DiagnosticGraph {
        let code = self.error_code();
        let span = SourceSpan {
            start_line: 1,
            start_col: 1,
            end_line: 1,
            end_col: 1,
        };

        match self {
            Self::EffectRowViolation {
                function_name,
                observed_effect,
                declared_effects,
                is_pure,
                message,
                actionable_guidance,
            } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: message.clone(),
                source_span: span,
                suggestions: if *is_pure {
                    vec![
                        format!("Remove effect '{observed_effect}' from function '{function_name}' to maintain purity"),
                        format!("Or change function signature from 'with [pure]' to 'with [{observed_effect}]'"),
                    ]
                } else {
                    vec![format!(
                        "Add '{observed_effect}' to the declared effect list of '{function_name}': with [{}]",
                        {
                            let mut d = declared_effects.clone();
                            d.push(observed_effect.clone());
                            d.join(", ")
                        }
                    )]
                },
                failing_token: Some(observed_effect.clone()),
                actionable_guidance: Some(actionable_guidance.clone()),
            },

            Self::MissingCapability {
                function_name,
                missing_capability,
                message,
                actionable_guidance,
                ..
            } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: message.clone(),
                source_span: span,
                suggestions: vec![
                    format!("Pass capability token 'cap: Cap<{missing_capability}>' into '{function_name}'"),
                    format!("Or grant capability '{missing_capability}' in the Human Trust Manifest 'allowed_capabilities'"),
                ],
                failing_token: Some(missing_capability.clone()),
                actionable_guidance: Some(actionable_guidance.clone()),
            },

            Self::NonTerminatingPureFn {
                function_name,
                ranking_metric,
                message,
                actionable_guidance,
                ..
            } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: message.clone(),
                source_span: span,
                suggestions: vec![
                    format!("Ensure recursive calls in '{function_name}' strictly decrease metric '{ranking_metric}'"),
                    "Or remove 'with [pure]' effect marker if non-termination is intended (declare 'with [div]')".into(),
                ],
                failing_token: Some(function_name.clone()),
                actionable_guidance: Some(actionable_guidance.clone()),
            },

            Self::BufferOutOfBounds {
                function_name,
                violated_clause,
                ..
            } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: format!(
                    "Linear memory buffer index out of bounds in function '{function_name}': '{violated_clause}'"
                ),
                source_span: span,
                suggestions: vec![
                    "Add precondition 'req idx < 65536' or clamp buffer word index within 0..65536".into(),
                ],
                failing_token: Some(violated_clause.clone()),
                actionable_guidance: Some(
                    "Ensure every mem_load_u64 and mem_store_u64 index satisfies bvult(idx, 65536)".into(),
                ),
            },

            Self::FloatNanOrInf {
                function_name,
                violated_clause,
                ..
            } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: format!(
                    "IEEE-754 floating-point NaN or Infinity possible in function '{function_name}': '{violated_clause}'"
                ),
                source_span: span,
                suggestions: vec![
                    "Add finite range preconditions (e.g. 'req x >= -1000.0 && x <= 1000.0') and non-zero divisor bounds".into(),
                ],
                failing_token: Some(violated_clause.clone()),
                actionable_guidance: Some(
                    "Ensure all f32/f64 return paths satisfy (not (fp.isNaN ret)) and (not (fp.isInfinite ret))".into(),
                ),
            },

            Self::PostconditionViolation {
                function_name,
                violated_clause,
                ..
            } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: format!("Postcondition clause '{violated_clause}' failed in function '{function_name}'"),
                source_span: span,
                suggestions: vec!["Adjust function body or tighten preconditions".into()],
                failing_token: Some(violated_clause.clone()),
                actionable_guidance: Some("Use counterexample model inputs to trace the execution fault".into()),
            },

            Self::PreconditionViolation { function_name, clause, message } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: message.clone(),
                source_span: span,
                suggestions: vec![format!("Satisfy precondition '{clause}' when calling '{function_name}'")],
                failing_token: Some(clause.clone()),
                actionable_guidance: Some("Verify caller preconditions".into()),
            },

            Self::LoopInvariantViolation { function_name, invariant_clause, message } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: message.clone(),
                source_span: span,
                suggestions: vec![format!("Ensure loop in '{function_name}' preserves invariant '{invariant_clause}'")],
                failing_token: Some(invariant_clause.clone()),
                actionable_guidance: Some("Strengthen or fix loop invariant".into()),
            },

            Self::UnachievableContract { function_name, reason } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: format!("Contract for '{function_name}' is unachievable: {reason}"),
                source_span: span,
                suggestions: vec!["Relax postconditions or tighten preconditions to make contract satisfiable".into()],
                failing_token: None,
                actionable_guidance: Some("Contract requires and ensures are jointly unsatisfiable".into()),
            },

            Self::VacuousPrecondition { function_name, reason } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: format!("Precondition for '{function_name}' is vacuous (unsat): {reason}"),
                source_span: span,
                suggestions: vec!["Ensure precondition clauses do not contradict each other".into()],
                failing_token: None,
                actionable_guidance: Some("Precondition cannot be satisfied by any input".into()),
            },

            Self::SmtError { solver, details } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "SOLVER_ERROR".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: format!("SMT solver '{solver}' failed: {details}"),
                source_span: span,
                suggestions: vec!["Verify Z3 installation path or increase timeout".into()],
                failing_token: None,
                actionable_guidance: Some("Check AXIOM_Z3_PATH environment variable".into()),
            },

            Self::Tier3ProofFailure { function_name, reason } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: format!("Tier 3 proof failure for function '{function_name}': {reason}"),
                source_span: span,
                suggestions: vec!["Ensure function contracts are provable in Edinburgh LF logic".into()],
                failing_token: Some(function_name.clone()),
                actionable_guidance: Some("Verify LF typing rules and signature matching in TCB".into()),
            },
        }
    }
}

impl fmt::Display for VerificationError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EffectRowViolation { message, .. } => write!(f, "[E0301] {message}"),
            Self::MissingCapability { message, .. } => write!(f, "[E0302] {message}"),
            Self::NonTerminatingPureFn { message, .. } => write!(f, "[E0303] {message}"),
            Self::BufferOutOfBounds {
                function_name,
                violated_clause,
                ..
            } => {
                write!(
                    f,
                    "[E0209] Linear memory buffer out of bounds in '{function_name}': '{violated_clause}'"
                )
            }
            Self::FloatNanOrInf {
                function_name,
                violated_clause,
                ..
            } => {
                write!(
                    f,
                    "[E0210] Floating-point NaN or Infinity in '{function_name}': '{violated_clause}'"
                )
            }
            Self::PostconditionViolation { function_name, violated_clause, .. } => {
                write!(f, "[E0310] Postcondition violation in '{function_name}': clause '{violated_clause}'")
            }
            Self::PreconditionViolation { message, .. } => write!(f, "[E0311] {message}"),
            Self::LoopInvariantViolation { message, .. } => write!(f, "[E0312] {message}"),
            Self::UnachievableContract { function_name, reason } => {
                write!(f, "[E0313] Unachievable contract in '{function_name}': {reason}")
            }
            Self::VacuousPrecondition { function_name, reason } => {
                write!(f, "[E0314] Vacuous precondition in '{function_name}': {reason}")
            }
            Self::SmtError { solver, details } => write!(f, "[E0320] SMT solver '{solver}' error: {details}"),
            Self::Tier3ProofFailure { function_name, reason } => {
                write!(f, "[E0330] Tier 3 proof failure in '{function_name}': {reason}")
            }
        }
    }
}

impl std::error::Error for VerificationError {}
