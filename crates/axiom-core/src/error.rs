#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};
use std::fmt;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SourceSpan {
    pub start_line: usize,
    pub start_col: usize,
    pub end_line: usize,
    pub end_col: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DiagnosticGraph {
    #[serde(rename = "$schema")]
    pub schema: String,
    pub status: String,
    pub error_code: String,
    pub severity: String,
    pub message: String,
    pub source_span: Option<SourceSpan>,
    pub failing_token: Option<String>,
    pub suggestions: Vec<String>,
    pub actionable_guidance: String,
}

impl DiagnosticGraph {
    pub fn new(
        error_code: impl Into<String>,
        message: impl Into<String>,
        guidance: impl Into<String>,
    ) -> Self {
        Self {
            schema: "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json".into(),
            status: "ERROR".into(),
            error_code: error_code.into(),
            severity: "FATAL".into(),
            message: message.into(),
            source_span: None,
            failing_token: None,
            suggestions: Vec::new(),
            actionable_guidance: guidance.into(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CoreError {
    CyclicGraphDetected(String),
    IllegalForwardReference { symbol: String, defined_at: usize, used_at: usize },
    IllegalMutualRecursion(String),
    NodeNotFound(String),
    TypeMismatch { expected: String, found: String },
    MergeError(String),
    InvalidSyntax(Box<DiagnosticGraph>),
    RecursionLimitExceeded(String),
}

impl fmt::Display for CoreError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CyclicGraphDetected(msg) => write!(f, "Cyclic graph detected in Merkle store: {msg}"),
            Self::IllegalForwardReference { symbol, defined_at, used_at } => {
                write!(
                    f,
                    "Illegal forward reference to '{symbol}' (used at declaration #{used_at}, defined at #{defined_at}) outside mutual block"
                )
            }
            Self::IllegalMutualRecursion(msg) => write!(f, "Illegal mutual recursion: {msg}"),
            Self::NodeNotFound(hash) => write!(f, "Merkle node not found: {hash}"),
            Self::TypeMismatch { expected, found } => {
                write!(f, "Type mismatch in IR: expected {expected}, found {found}")
            }
            Self::MergeError(msg) => write!(f, "Merkle merge error: {msg}"),
            Self::InvalidSyntax(diag) => write!(f, "Syntax diagnostic: {}", diag.message),
            Self::RecursionLimitExceeded(msg) => write!(f, "Recursion limit exceeded in Merkle store: {msg}"),
        }
    }
}

impl std::error::Error for CoreError {}
