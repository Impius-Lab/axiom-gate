#![forbid(unsafe_code)]

//! Structured error taxonomy and diagnostic mapping for AXIOM FFI (`crates/axiom-ffi`).
//!
//! Provides diagnostic codes (`E0302`, `E0701`..`E0710`) and JSON-RPC 2.0 error codes
//! (`-32001`, `-32003`, `-32000`) per `spec/04` §3.2 and `research/07` §4.2.

use serde::{Deserialize, Serialize};

/// Error types encountered during WIT parsing, capability checking, sanitization,
/// and sandboxed WebAssembly execution.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, thiserror::Error)]
pub enum FfiError {
    #[error("Missing capability: required '{required_capability}' to invoke interface '{interface}'")]
    MissingCapability {
        interface: String,
        required_capability: String,
    },

    #[error("Missing effect declaration: required '{required_effect}' to invoke interface '{interface}'")]
    MissingEffect {
        interface: String,
        required_effect: String,
    },

    #[error("Interface mismatch: requested interface '{requested}' not found (available: {available:?})")]
    InterfaceMismatch {
        requested: String,
        available: Vec<String>,
    },

    #[error("Function not found: function '{function}' not found in interface '{interface}'")]
    FunctionNotFound {
        interface: String,
        function: String,
    },

    #[error("Type mismatch for parameter '{param}': expected {expected}, found {actual}")]
    TypeMismatch {
        param: String,
        expected: String,
        actual: String,
    },

    #[error("Sanitizer violation: {message}")]
    SanitizerViolation {
        message: String,
    },

    #[error("Guest trap: WebAssembly guest execution trapped: {trap_code}")]
    GuestTrap {
        trap_code: String,
    },

    #[error("Fuel exhausted: WebAssembly execution exceeded gas budget of {gas_budget} units")]
    FuelExhausted {
        gas_budget: u64,
    },

    #[error("Memory error: {message}")]
    MemoryError {
        message: String,
    },

    #[error("WIT parse error at line {line}, col {col}: {message}")]
    WitParseError {
        line: usize,
        col: usize,
        message: String,
    },

    #[error("Wasm compilation error: {message}")]
    CompilationError {
        message: String,
    },

    #[error("Wasm instantiation error: {message}")]
    InstantiationError {
        message: String,
    },

    #[error("Untrusted module certificate: {0}")]
    UntrustedModuleCertificate(String),

    #[error("Serialization error: {0}")]
    SerializationError(String),
}

impl FfiError {
    /// Returns the normative AXIOM compiler diagnostic code.
    pub fn diagnostic_code(&self) -> &'static str {
        match self {
            Self::MissingCapability { .. } => "E0302_UNAUTHORIZED_CAPABILITY",
            Self::MissingEffect { .. } => "E0301_EFFECT_ROW_VIOLATION",
            Self::InterfaceMismatch { .. } => "E0701_INTERFACE_MISMATCH",
            Self::FunctionNotFound { .. } => "E0702_FUNCTION_NOT_FOUND",
            Self::TypeMismatch { .. } => "E0703_TYPE_MISMATCH",
            Self::SanitizerViolation { .. } => "E0704_SANITIZER_VIOLATION",
            Self::GuestTrap { .. } => "E0705_GUEST_TRAP",
            Self::FuelExhausted { .. } => "E0706_FUEL_EXHAUSTED",
            Self::WitParseError { .. } => "E0707_WIT_PARSE_ERROR",
            Self::CompilationError { .. } => "E0708_COMPILATION_ERROR",
            Self::InstantiationError { .. } => "E0708_INSTANTIATION_ERROR",
            Self::SerializationError(_) => "E0709_SERIALIZATION_ERROR",
            Self::MemoryError { .. } => "E0710_MEMORY_ERROR",
            Self::UntrustedModuleCertificate(_) => "E0711_UNTRUSTED_MODULE_CERTIFICATE",
        }
    }

    /// Returns the JSON-RPC 2.0 error code per `spec/04` §3.2.
    pub fn jsonrpc_code(&self) -> i32 {
        match self {
            Self::MissingCapability { .. }
            | Self::MissingEffect { .. }
            | Self::UntrustedModuleCertificate(_) => -32003,
            Self::InterfaceMismatch { .. }
            | Self::FunctionNotFound { .. }
            | Self::TypeMismatch { .. }
            | Self::WitParseError { .. } => -32001,
            Self::SanitizerViolation { .. }
            | Self::GuestTrap { .. }
            | Self::FuelExhausted { .. }
            | Self::MemoryError { .. }
            | Self::CompilationError { .. }
            | Self::InstantiationError { .. }
            | Self::SerializationError(_) => -32000,
        }
    }
}
