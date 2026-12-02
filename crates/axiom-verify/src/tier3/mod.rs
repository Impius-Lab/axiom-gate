//! Tier 3 Edinburgh LF (λΠ) Proof-Carrying Code (PCC) Emitter and Bundle Builder
//!
//! Provides automated proof generation for verified AXIOM functions by translating
//! AST expressions into canonical LF terms, constructing dependent Hoare logic
//! derivations, and packing Ed25519-signed Human Trust Manifest certificate bundles
//! verified by the <2,000 LoC TCB in < 1.5 ms.

#![forbid(unsafe_code)]

pub mod bundle_builder;
pub mod emitter;

pub use bundle_builder::{BundleBuilder, KeyPair, ManifestParams};
pub use emitter::{
    derive_hoare_proof, translate_expr_to_stmt, translate_expr_to_term, translate_formula,
    LfProofEmitter,
};

use crate::error::VerificationError;
use axiom_tcb::TcbError;
use std::fmt;

/// Standardized diagnostic code for Tier 3 verification errors
pub const ERR_TIER3_PROOF_REJECTED: &str = "E0330_TIER3_PROOF_REJECTED";

/// Specific errors encountered during Tier 3 proof emission and bundle packaging
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Tier3Error {
    /// Pre-verification (Tier 0 effect/capability or Tier 1 SMT) failed
    PreVerificationFailed(Box<VerificationError>),
    /// Unsupported AST construct for canonical LF encoding
    UnsupportedAstConstruct {
        construct: String,
        reason: String,
    },
    /// Inability to synthesize a valid Hoare proof derivation
    ProofSynthesisFailure {
        function: String,
        reason: String,
    },
    /// The TCB LF typechecker or bundle verifier rejected the emitted proof
    TcbCheckFailed(TcbError),
    /// Manifest canonicalization or signature generation failure
    ManifestError(String),
    /// Verification latency exceeded the strict SLA (< 1.5 ms)
    VerificationLatencyExceeded {
        elapsed_us: u64,
        max_us: u64,
    },
}

impl fmt::Display for Tier3Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::PreVerificationFailed(err) => {
                write!(f, "Tier 3 pre-verification check failed: {err}")
            }
            Self::UnsupportedAstConstruct { construct, reason } => {
                write!(
                    f,
                    "Unsupported AST construct '{construct}' in Tier 3 LF translation: {reason}"
                )
            }
            Self::ProofSynthesisFailure { function, reason } => {
                write!(
                    f,
                    "Failed to synthesize LF Hoare proof derivation for function '{function}': {reason}"
                )
            }
            Self::TcbCheckFailed(err) => {
                write!(f, "TCB verification gate rejected Tier 3 proof: {err}")
            }
            Self::ManifestError(msg) => {
                write!(f, "Tier 3 manifest error: {msg}")
            }
            Self::VerificationLatencyExceeded { elapsed_us, max_us } => {
                write!(
                    f,
                    "Tier 3 bundle verification SLA exceeded: took {elapsed_us} μs (limit {max_us} μs)"
                )
            }
        }
    }
}

impl std::error::Error for Tier3Error {}

impl From<Tier3Error> for VerificationError {
    fn from(err: Tier3Error) -> Self {
        match err {
            Tier3Error::PreVerificationFailed(boxed) => *boxed,
            other => VerificationError::Tier3ProofFailure {
                function_name: match &other {
                    Tier3Error::ProofSynthesisFailure { function, .. } => function.clone(),
                    _ => "unknown".into(),
                },
                reason: other.to_string(),
            },
        }
    }
}
