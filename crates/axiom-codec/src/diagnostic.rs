#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub enum Severity {
    #[serde(rename = "ERROR")]
    Error,
    #[serde(rename = "WARNING")]
    Warning,
    #[serde(rename = "INFO")]
    Info,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct SourceSpan {
    pub start_line: u32,
    pub start_col: u32,
    pub end_line: u32,
    pub end_col: u32,
}

#[derive(Debug, Clone, Serialize, Deserialize, PartialEq, Eq)]
pub struct DiagnosticGraph {
    #[serde(rename = "$schema")]
    pub schema: String,
    pub status: String,
    pub error_code: String,
    pub severity: Severity,
    pub message: String,
    pub source_span: SourceSpan,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub suggestions: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub failing_token: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub actionable_guidance: Option<String>,
}

impl DiagnosticGraph {
    pub fn error(
        code: impl Into<String>,
        msg: impl Into<String>,
        span: SourceSpan,
        guidance: Option<String>,
    ) -> Self {
        Self {
            schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
            status: "PARSE_ERROR".into(),
            error_code: code.into(),
            severity: Severity::Error,
            message: msg.into(),
            source_span: span,
            suggestions: Vec::new(),
            failing_token: None,
            actionable_guidance: guidance,
        }
    }
}

impl std::fmt::Display for DiagnosticGraph {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "[{}] {}:{}: {}",
            self.error_code, self.source_span.start_line, self.source_span.start_col, self.message
        )
    }
}

impl std::error::Error for DiagnosticGraph {}
