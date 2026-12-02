#![forbid(unsafe_code)]

use axiom_codec::diagnostic::{DiagnosticGraph, Severity, SourceSpan};
use serde::{Deserialize, Serialize};

pub const E0401_REGION_ESCAPE: &str = "E0401_REGION_ESCAPE";
pub const E0402_EXCLUSIVITY_VIOLATION: &str = "E0402_EXCLUSIVITY_VIOLATION";
pub const E0403_IMMUTABLE_MUTATION: &str = "E0403_IMMUTABLE_MUTATION";
pub const E0404_BORROW_VIOLATION: &str = "E0404_BORROW_VIOLATION";
pub const E0405_INVALID_REUSE: &str = "E0405_INVALID_REUSE";
pub const E0406_UNDEFINED_REGION: &str = "E0406_UNDEFINED_REGION";

// Short codes and aliases
pub const ERR_REGION_ESCAPE: &str = E0401_REGION_ESCAPE;
pub const ERR_EXCLUSIVITY_VIOLATION: &str = E0402_EXCLUSIVITY_VIOLATION;
pub const ERR_IMMUTABLE_MUTATION: &str = E0403_IMMUTABLE_MUTATION;
pub const ERR_BORROW_VIOLATION: &str = E0404_BORROW_VIOLATION;
pub const ERR_INVALID_REUSE: &str = E0405_INVALID_REUSE;
pub const ERR_UNDEFINED_REGION: &str = E0406_UNDEFINED_REGION;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, thiserror::Error)]
pub enum MemoryError {
    /// E0401: Scoped linear region value escapes enclosing region boundary
    #[error("[E0401] Region escape ({region}): {message}")]
    RegionEscape {
        region: String,
        var: Option<String>,
        location: String,
        message: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        actionable_guidance: Option<String>,
    },

    /// E0402: Overlapping mutable projection access violation under MVS Law of Exclusivity
    #[error("[E0402] Exclusivity violation in '{function_name}': {message}")]
    ExclusivityViolation {
        function_name: String,
        path1: String,
        access1: String,
        path2: String,
        access2: String,
        site: String,
        message: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        actionable_guidance: Option<String>,
    },

    /// E0403: Attempted assignment to an immutable let binding
    #[error("[E0403] Immutable mutation in '{function_name}' ({variable}): {message}")]
    ImmutableMutation {
        function_name: String,
        variable: String,
        target_index: u32,
        site: String,
        message: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        actionable_guidance: Option<String>,
    },

    /// E0404: Borrow contract violation
    #[error("[E0404] Borrow violation in '{function_name}' ({param_name}): {reason}")]
    BorrowViolation {
        function_name: String,
        param_index: usize,
        param_name: String,
        reason: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        actionable_guidance: Option<String>,
    },

    /// E0405: FBIP constructor reuse mismatch
    #[error("[E0405] Invalid reuse of token '{token}' in '{function_name}': {reason}")]
    InvalidReuse {
        function_name: String,
        token: String,
        reason: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        actionable_guidance: Option<String>,
    },

    /// E0406: Access to undeclared region
    #[error("[E0406] Undefined region ({region}): {message}")]
    UndefinedRegion {
        region: String,
        message: String,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        actionable_guidance: Option<String>,
    },

    /// Internal memory pass failure
    #[error("Pass failure in '{pass_name}': {message}")]
    PassFailure {
        pass_name: String,
        message: String,
    },
}

impl MemoryError {
    pub fn error_code(&self) -> &'static str {
        match self {
            Self::RegionEscape { .. } => E0401_REGION_ESCAPE,
            Self::ExclusivityViolation { .. } => E0402_EXCLUSIVITY_VIOLATION,
            Self::ImmutableMutation { .. } => E0403_IMMUTABLE_MUTATION,
            Self::BorrowViolation { .. } => E0404_BORROW_VIOLATION,
            Self::InvalidReuse { .. } => E0405_INVALID_REUSE,
            Self::UndefinedRegion { .. } => E0406_UNDEFINED_REGION,
            Self::PassFailure { .. } => "E0400_MEMORY_PASS_FAILURE",
        }
    }

    pub fn short_code(&self) -> &'static str {
        match self {
            Self::RegionEscape { .. } => "E0401",
            Self::ExclusivityViolation { .. } => "E0402",
            Self::ImmutableMutation { .. } => "E0403",
            Self::BorrowViolation { .. } => "E0404",
            Self::InvalidReuse { .. } => "E0405",
            Self::UndefinedRegion { .. } => "E0406",
            Self::PassFailure { .. } => "E0400",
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
            Self::RegionEscape {
                region,
                var,
                location,
                message,
                actionable_guidance,
            } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: message.clone(),
                source_span: span,
                suggestions: vec![
                    format!("Avoid returning or storing values allocated in region '{region}' beyond its scope"),
                    "Extract scalar fields (e.g. integers) by value instead of returning region reference".to_string(),
                ],
                failing_token: var.clone().or_else(|| Some(region.clone())),
                actionable_guidance: actionable_guidance.clone().or_else(|| {
                    Some(format!(
                        "Region escape detected at '{location}': values in scoped bump region '{region}' are reclaimed at scope exit"
                    ))
                }),
            },

            Self::ExclusivityViolation {
                function_name,
                path1,
                access1,
                path2,
                access2,
                site,
                message,
                actionable_guidance,
            } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: message.clone(),
                source_span: span,
                suggestions: vec![
                    "Ensure mutable projections do not overlap with concurrent argument accesses, or project to distinct record fields".into(),
                ],
                failing_token: Some(format!("{path1} vs {path2}")),
                actionable_guidance: actionable_guidance.clone().or_else(|| {
                    Some(format!(
                        "Law of Exclusivity violated at '{site}' in '{function_name}': concurrent {access1} on '{path1}' and {access2} on '{path2}'"
                    ))
                }),
            },

            Self::ImmutableMutation {
                function_name,
                variable,
                target_index,
                site,
                message,
                actionable_guidance,
            } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: message.clone(),
                source_span: span,
                suggestions: vec![
                    format!("Declare variable '{variable}' (index {target_index}) with 'let mut' instead of 'let' to permit mutation"),
                ],
                failing_token: Some(variable.clone()),
                actionable_guidance: actionable_guidance.clone().or_else(|| {
                    Some(format!(
                        "Mutation attempted on immutable binding at '{site}' in '{function_name}'"
                    ))
                }),
            },

            Self::BorrowViolation {
                function_name,
                param_index,
                param_name,
                reason,
                actionable_guidance,
            } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: format!("Borrow violation on parameter '{param_name}' (idx {param_index}) in '{function_name}': {reason}"),
                source_span: span,
                suggestions: vec![
                    format!("Remove @borrow / '&' annotation from parameter '{param_name}' to transfer full ownership"),
                ],
                failing_token: Some(param_name.clone()),
                actionable_guidance: actionable_guidance.clone().or_else(|| {
                    Some("Borrowed parameters cannot be returned, stored in escaping heaps, or consumed".into())
                }),
            },

            Self::InvalidReuse {
                function_name,
                token,
                reason,
                actionable_guidance,
            } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: format!("Invalid reuse of token '{token}' in '{function_name}': {reason}"),
                source_span: span,
                suggestions: vec![
                    "Ensure reuse token is used exactly once following drop_reuse and matches constructor layout".into(),
                ],
                failing_token: Some(token.clone()),
                actionable_guidance: actionable_guidance.clone().or_else(|| {
                    Some("FBIP reuse tokens are linear and must be consumed by a matching constructor in the same region".into())
                }),
            },

            Self::UndefinedRegion {
                region,
                message,
                actionable_guidance,
            } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "VERIFICATION_FAILED".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: message.clone(),
                source_span: span,
                suggestions: vec![
                    format!("Enclose allocation within 'reg {region} {{ ... }}'"),
                ],
                failing_token: Some(region.clone()),
                actionable_guidance: actionable_guidance.clone().or_else(|| {
                    Some(format!("Region handle '{region}' must be introduced by an enclosing 'reg' scope"))
                }),
            },

            Self::PassFailure {
                pass_name,
                message,
            } => DiagnosticGraph {
                schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
                status: "INTERNAL_ERROR".into(),
                error_code: code.into(),
                severity: Severity::Error,
                message: format!("Pass '{pass_name}' failed: {message}"),
                source_span: span,
                suggestions: Vec::new(),
                failing_token: None,
                actionable_guidance: None,
            },
        }
    }
}
