#![forbid(unsafe_code)]

pub mod bundle;
pub mod capability;
pub mod hoare;
pub mod lf;
pub mod manifest;

use std::collections::HashSet;
use std::fmt;

pub use bundle::{CertificateBundle, ProofCertificate, WireModuleSummary};
pub use capability::check_capabilities_and_gas;
pub use hoare::{create_default_axiom_signature, get_default_axiom_signature};
pub use lf::{check_kind, check_type, synthesize_type, Kind, Signature, Term, Type};
pub use manifest::{
    canonicalize_json, verify_manifest_signature, verify_manifest_value, FormalInvariant,
    HumanTrustManifest, ResourceBounds,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TcbError {
    ManifestParseError(String),
    InvalidManifestRoot,
    MissingSignature,
    InvalidSignatureFormat,
    InvalidSignaturePrefix,
    MissingPublicKey,
    InvalidPublicKeyFormat,
    InvalidPublicKeyPrefix,
    InvalidPublicKeyBytes,
    InvalidHexCharacter,
    SignatureVerificationFailed,
    InvalidContextUri(String),
    InvalidTrustTier(u8),
    GasLimitExceeded { claimed: u64, limit: u64 },
    CapabilityEscalation { unauthorized: String },
    UnknownConstant(String),
    UnboundVariable(u32),
    NonFunctionApplication(String),
    TypeMismatch { expected: String, found: String },
    MissingProofForTier3,
    BundleParseError(String),
    RecursionLimitExceeded,
    ModuleHashMismatch { manifest_hash: String, wire_hash: String },
    MissingFormalInvariant { function_name: String },
    FormalInvariantMismatch { function_name: String },
}

impl fmt::Display for TcbError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ManifestParseError(msg) => write!(f, "Manifest parse error: {msg}"),
            Self::InvalidManifestRoot => write!(f, "Invalid manifest root, expected JSON object"),
            Self::MissingSignature => write!(f, "Missing signature in manifest"),
            Self::InvalidSignatureFormat => write!(f, "Invalid signature format"),
            Self::InvalidSignaturePrefix => {
                write!(f, "Invalid signature prefix, must start with ed25519:")
            }
            Self::MissingPublicKey => write!(f, "Missing author_public_key in manifest"),
            Self::InvalidPublicKeyFormat => write!(f, "Invalid author_public_key format"),
            Self::InvalidPublicKeyPrefix => {
                write!(f, "Invalid author_public_key prefix, must start with ed25519:")
            }
            Self::InvalidPublicKeyBytes => write!(f, "Invalid Ed25519 public key bytes"),
            Self::InvalidHexCharacter => write!(f, "Invalid hex character in key or signature"),
            Self::SignatureVerificationFailed => write!(f, "Ed25519 signature verification failed"),
            Self::InvalidContextUri(uri) => write!(f, "Invalid JSON-LD context URI: {uri}"),
            Self::InvalidTrustTier(tier) => write!(f, "Invalid trust tier: {tier}"),
            Self::GasLimitExceeded { claimed, limit } => {
                write!(f, "Gas limit exceeded: claimed {claimed} > limit {limit}")
            }
            Self::CapabilityEscalation { unauthorized } => {
                write!(
                    f,
                    "Capability escalation: unauthorized capability '{unauthorized}'"
                )
            }
            Self::UnknownConstant(name) => write!(f, "Unknown LF constant: {name}"),
            Self::UnboundVariable(idx) => write!(f, "Unbound de Bruijn variable index: {idx}"),
            Self::NonFunctionApplication(ty) => write!(f, "Cannot apply non-function type: {ty}"),
            Self::TypeMismatch { expected, found } => {
                write!(f, "Type mismatch: expected {expected}, found {found}")
            }
            Self::MissingProofForTier3 => {
                write!(f, "Tier 3 manifest requires proof certificate in bundle")
            }
            Self::BundleParseError(msg) => write!(f, "Certificate bundle parse error: {msg}"),
            Self::RecursionLimitExceeded => {
                write!(f, "Recursion limit exceeded in LF evaluation/typechecking (depth > 256)")
            }
            Self::ModuleHashMismatch {
                manifest_hash,
                wire_hash,
            } => {
                write!(
                    f,
                    "Module hash mismatch: manifest claimed '{manifest_hash}', wire module is '{wire_hash}'"
                )
            }
            Self::MissingFormalInvariant { function_name } => {
                write!(
                    f,
                    "Missing formal invariant in manifest for target function: {function_name}"
                )
            }
            Self::FormalInvariantMismatch { function_name } => {
                write!(
                    f,
                    "Formal invariant triple commitment mismatch for function: {function_name}"
                )
            }
        }
    }
}

impl std::error::Error for TcbError {}

#[derive(serde::Serialize, serde::Deserialize, Clone, Debug, PartialEq)]
pub struct VerificationReport {
    pub manifest_id: String,
    pub trust_tier: u8,
    pub status: String,
}

/// Computes the deterministic BLAKE3 commitment over an LF Hoare triple `(Pre, Prog, Post)`.
pub fn compute_triple_commitment(pre: &Term, prog: &Term, post: &Term) -> Result<String, TcbError> {
    let mut hasher = blake3::Hasher::new();
    hasher.update(b"AXIOM_TRIPLE_MERKLE_V1:");
    hasher.update(&lf::syntax::merkle_hash_term(pre));
    hasher.update(&lf::syntax::merkle_hash_term(prog));
    hasher.update(&lf::syntax::merkle_hash_term(post));
    Ok(format!("blake3:{}", hasher.finalize().to_hex()))
}

fn is_valid_blake3_digest(s: &str) -> bool {
    let Some(hex) = s.strip_prefix("blake3:") else {
        return false;
    };
    hex.len() == 64 && hex.bytes().all(|b| b.is_ascii_hexdigit())
}

fn hex_decode_vec(hex: &str) -> Result<Vec<u8>, TcbError> {
    if hex.len() % 2 != 0 {
        return Err(TcbError::InvalidHexCharacter);
    }
    let bytes = hex.as_bytes();
    let mut out = Vec::with_capacity(bytes.len() / 2);
    for chunk in bytes.chunks_exact(2) {
        let hi = hex_nibble(chunk[0])?;
        let lo = hex_nibble(chunk[1])?;
        out.push((hi << 4) | lo);
    }
    Ok(out)
}

#[inline]
fn hex_nibble(c: u8) -> Result<u8, TcbError> {
    match c {
        b'0'..=b'9' => Ok(c - b'0'),
        b'a'..=b'f' => Ok(c - b'a' + 10),
        b'A'..=b'F' => Ok(c - b'A' + 10),
        _ => Err(TcbError::InvalidHexCharacter),
    }
}

/// Verifies a complete certificate bundle in < 1.5 ms
pub fn verify_bundle(bundle_json_str: &str) -> Result<VerificationReport, TcbError> {
    let raw_val: serde_json::Value = serde_json::from_str(bundle_json_str)
        .map_err(|e| TcbError::BundleParseError(e.to_string()))?;

    // Step 1: Verify Human Trust Manifest signature directly on raw JSON value
    let raw_manifest = raw_val
        .get("manifest")
        .cloned()
        .ok_or_else(|| TcbError::BundleParseError("Missing manifest object".into()))?;
    let bundle: CertificateBundle = serde_json::from_value(raw_val)
        .map_err(|e| TcbError::BundleParseError(e.to_string()))?;
    let verified_manifest = verify_manifest_value(raw_manifest)?;

    // Step 2: Enforce non-empty BLAKE3 module_hash and payload digest binding
    if !is_valid_blake3_digest(&verified_manifest.module_hash)
        || bundle.wire_module.module_hash != verified_manifest.module_hash
    {
        return Err(TcbError::ModuleHashMismatch {
            manifest_hash: verified_manifest.module_hash,
            wire_hash: bundle.wire_module.module_hash,
        });
    }
    if let Some(ref bytes_hex) = bundle.wire_module.module_bytes_hex {
        let raw_bytes = hex_decode_vec(bytes_hex)?;
        let actual_hash = format!("blake3:{}", blake3::hash(&raw_bytes).to_hex());
        if actual_hash != verified_manifest.module_hash {
            return Err(TcbError::ModuleHashMismatch {
                manifest_hash: verified_manifest.module_hash,
                wire_hash: actual_hash,
            });
        }
    } else if verified_manifest.trust_tier == 3 {
        return Err(TcbError::ModuleHashMismatch {
            manifest_hash: verified_manifest.module_hash,
            wire_hash: String::new(),
        });
    }

    // Step 3: Enforce Gas Limit and Capability Subset
    check_capabilities_and_gas(
        bundle.wire_module.claimed_gas,
        &bundle.wire_module.observed_effects,
        &verified_manifest,
    )?;

    // Step 4: If Tier == 3, verify Proof-Carrying Code LF proof terms & invariant commitments
    if verified_manifest.trust_tier == 3 {
        if bundle.proof.is_some() && !bundle.proofs.is_empty() {
            return Err(TcbError::BundleParseError(
                "Ambiguous bundle: cannot populate both proof and proofs".into(),
            ));
        }
        let certs: Vec<&ProofCertificate> = if let Some(ref single) = bundle.proof {
            vec![single]
        } else {
            bundle.proofs.iter().collect()
        };
        if certs.is_empty() {
            return Err(TcbError::MissingProofForTier3);
        }
        let tier3_invs: Vec<&FormalInvariant> = verified_manifest
            .formal_invariants
            .iter()
            .filter(|i| i.required_tier >= 3)
            .collect();
        if tier3_invs.is_empty() {
            return Err(TcbError::MissingProofForTier3);
        }

        let mut seen_invs = HashSet::with_capacity(verified_manifest.formal_invariants.len());
        for inv in &verified_manifest.formal_invariants {
            if !seen_invs.insert(inv.function_name.as_str()) {
                return Err(TcbError::BundleParseError(format!(
                    "Duplicate formal_invariant for function: {}",
                    inv.function_name
                )));
            }
        }

        let sig = get_default_axiom_signature();
        let ctx = Vec::new();
        let mut st = lf::check::CheckState::default();
        let mut proven_fns = HashSet::with_capacity(certs.len());

        for proof in &certs {
            if !proven_fns.insert(proof.target_function.as_str()) {
                return Err(TcbError::BundleParseError(format!(
                    "Duplicate ProofCertificate for function: {}",
                    proof.target_function
                )));
            }
            let inv = verified_manifest
                .formal_invariants
                .iter()
                .find(|i| i.function_name == proof.target_function)
                .ok_or_else(|| TcbError::MissingFormalInvariant {
                    function_name: proof.target_function.clone(),
                })?;

            // Expected type: triple(Pre, Program, Post)
            let expected_type = Type::app(
                Type::app(
                    Type::app(Type::con("triple"), proof.precondition.clone()),
                    proof.program_term.clone(),
                ),
                proof.postcondition.clone(),
            );
            lf::check::check_type_with_state(sig, &ctx, &proof.proof_term, &expected_type, &mut st)?;

            let actual_triple = compute_triple_commitment(
                &proof.precondition,
                &proof.program_term,
                &proof.postcondition,
            )?;
            if !is_valid_blake3_digest(&inv.triple_hash) || inv.triple_hash != actual_triple {
                return Err(TcbError::FormalInvariantMismatch {
                    function_name: proof.target_function.clone(),
                });
            }
        }

        for inv in tier3_invs {
            if !proven_fns.contains(inv.function_name.as_str()) {
                return Err(TcbError::MissingFormalInvariant {
                    function_name: inv.function_name.clone(),
                });
            }
        }
    }

    Ok(VerificationReport {
        manifest_id: verified_manifest.manifest_id,
        trust_tier: verified_manifest.trust_tier,
        status: "VERIFIED".into(),
    })
}
