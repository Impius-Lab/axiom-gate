#![forbid(unsafe_code)]

//! Structured fail-closed error types and AXIOM Gate diagnostic codes.

use serde::{Deserialize, Serialize};
use thiserror::Error;

pub const ERR_GATE_POLICY_INVALID: &str = "E0730_GATE_POLICY_INVALID";
pub const ERR_GATE_HASH_MISMATCH: &str = "E0731_GATE_HASH_MISMATCH";
pub const ERR_GATE_SCHEMA_INVALID: &str = "E0732_GATE_SCHEMA_INVALID";
pub const ERR_GATE_RATE_LIMITED: &str = "E0733_GATE_RATE_LIMITED";
pub const ERR_GATE_LICENSE_REQUIRED: &str = "E0734_GATE_LICENSE_REQUIRED";
pub const ERR_GATE_EXECUTION_ERROR: &str = "E0735_GATE_EXECUTION_ERROR";
pub const ERR_GATE_LEDGER_ERROR: &str = "E0736_GATE_LEDGER_ERROR";
pub const ERR_GATE_CRYPTO_ERROR: &str = "E0737_GATE_CRYPTO_ERROR";
pub const ERR_GATE_TOOL_NOT_FOUND: &str = "E0738_GATE_TOOL_NOT_FOUND";
pub const ERR_GATE_COMPILE_ERROR: &str = "E0739_GATE_COMPILE_ERROR";

pub const ERR_UNTRUSTED_CERT: &str = "E0711_UNTRUSTED_MODULE_CERTIFICATE";
pub const ERR_CAPABILITY_ESCALATION: &str = "E0302_CAPABILITY_ESCALATION";
pub const ERR_CONTRACT_POLICY_BLOCKED: &str = "E0201_CONTRACT_POLICY_BLOCKED";

/// Fail-closed error returned across all AXIOM Gate subsystems.
#[derive(Debug, Error, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum GateError {
    /// Lock 1: Policy structure, keyring membership, or Ed25519 signature failure.
    #[error("[{ERR_GATE_POLICY_INVALID}] {0}")]
    PolicyInvalid(String),

    /// Lock 1: Pro pack invoked without a valid offline Ed25519 Pro license.
    #[error("[{ERR_GATE_LICENSE_REQUIRED}] {0}")]
    LicenseRequired(String),

    /// Lock 2: Frozen `axiom-tcb` rejected the `.pcc.json` bundle or `trust.jsonld` manifest.
    #[error("[{ERR_UNTRUSTED_CERT}] {0}")]
    UntrustedCertificate(String),

    /// Lock 2: Module requires a privileged capability absent from the TCB-verified manifest.
    #[error("[{ERR_CAPABILITY_ESCALATION}] {0}")]
    CapabilityEscalation(String),

    /// Lock 3: `policy.module_blake3` does not match `manifest.module_hash` or compiled BinWire digest.
    #[error("[{ERR_GATE_HASH_MISMATCH}] {0}")]
    HashMismatch(String),

    /// Lock 4: Tool arguments violate JSON schema or attempt `Cap<...>` injection.
    #[error("[{ERR_GATE_SCHEMA_INVALID}] {0}")]
    SchemaInvalid(String),

    /// Lock 4: Tool exceeded configured per-minute sliding-window rate limit.
    #[error("[{ERR_GATE_RATE_LIMITED}] {0}")]
    RateLimited(String),

    /// Lock 5: Sandbox or Wasm runtime failure (with explicit diagnostic code).
    #[error("[{code}] {message}")]
    SandboxExecution { code: String, message: String },

    /// Lock 6: Tamper-evident audit ledger I/O or verification error.
    #[error("[{ERR_GATE_LEDGER_ERROR}] {0}")]
    LedgerError(String),

    /// Cryptographic keygen, parsing, signing, or Ed25519 verification error.
    #[error("[{ERR_GATE_CRYPTO_ERROR}] {0}")]
    CryptoError(String),

    /// Requested tool name was not found in the loaded policy vault.
    #[error("[{ERR_GATE_TOOL_NOT_FOUND}] {0}")]
    ToolNotFound(String),

    /// Module parsing, linking, Perceus, Tier 0/1/3 verification, or Wasm compilation failure.
    #[error("[{code}] {message}")]
    CompileError { code: String, message: String },

    /// Local filesystem / configuration I/O error.
    #[error("[E0101_IO_ERROR] {0}")]
    IoError(String),
}

impl GateError {
    /// Returns the stable AXIOM diagnostic code for this error.
    pub fn diagnostic_code(&self) -> &str {
        match self {
            Self::PolicyInvalid(_) => ERR_GATE_POLICY_INVALID,
            Self::LicenseRequired(_) => ERR_GATE_LICENSE_REQUIRED,
            Self::UntrustedCertificate(_) => ERR_UNTRUSTED_CERT,
            Self::CapabilityEscalation(_) => ERR_CAPABILITY_ESCALATION,
            Self::HashMismatch(_) => ERR_GATE_HASH_MISMATCH,
            Self::SchemaInvalid(_) => ERR_GATE_SCHEMA_INVALID,
            Self::RateLimited(_) => ERR_GATE_RATE_LIMITED,
            Self::SandboxExecution { code, .. } => code.as_str(),
            Self::LedgerError(_) => ERR_GATE_LEDGER_ERROR,
            Self::CryptoError(_) => ERR_GATE_CRYPTO_ERROR,
            Self::ToolNotFound(_) => ERR_GATE_TOOL_NOT_FOUND,
            Self::CompileError { code, .. } => code.as_str(),
            Self::IoError(_) => "E0101_IO_ERROR",
        }
    }

    /// Returns the security lock (`1..=6`) that rejected the request, when applicable.
    pub fn failed_lock(&self) -> Option<u8> {
        match self {
            Self::PolicyInvalid(_) | Self::LicenseRequired(_) | Self::ToolNotFound(_) => Some(1),
            Self::UntrustedCertificate(_) | Self::CapabilityEscalation(_) => Some(2),
            Self::HashMismatch(_) => Some(3),
            Self::SchemaInvalid(_) | Self::RateLimited(_) => Some(4),
            Self::SandboxExecution { .. } => Some(5),
            Self::LedgerError(_) => Some(6),
            Self::CryptoError(_) | Self::CompileError { .. } | Self::IoError(_) => None,
        }
    }

    /// Helper for constructing a structured compile/verification error.
    pub fn compile(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self::CompileError {
            code: code.into(),
            message: message.into(),
        }
    }

    /// Helper for constructing a structured sandbox execution error.
    pub fn sandbox(code: impl Into<String>, message: impl Into<String>) -> Self {
        Self::SandboxExecution {
            code: code.into(),
            message: message.into(),
        }
    }
}
