#![forbid(unsafe_code)]

//! Ed25519 keyring, zeroizing secret key management, and RFC-8785 canonical signing.

use std::fmt;
use std::fs;
use std::path::Path;

use axiom_tcb::{canonicalize_json, verify_manifest_value};
use ed25519_dalek::{Signature, Signer, SigningKey, Verifier, VerifyingKey};
use serde::{Deserialize, Serialize};
use zeroize::Zeroize;

use crate::error::GateError;
use crate::policy::GatePolicy;

/// Domain separation prefix for signed `gate.policy.json` envelopes.
pub const POLICY_SIGNING_DOMAIN: &[u8] = b"AXIOM_GATE_POLICY_V1:";

/// On-disk JSON representation of an AXIOM Gate Ed25519 signing keypair.
#[derive(Serialize, Deserialize)]
struct KeyfileJson {
    #[serde(default = "default_keyfile_schema")]
    schema_version: String,
    private_key_hex: String,
    #[serde(default)]
    public_key: String,
}

fn default_keyfile_schema() -> String {
    "axiom-gate-key/v1".to_string()
}

/// Safe-Rust Ed25519 signing keypair that scrubs its 32-byte seed via `zeroize` on drop.
pub struct GateKeypair {
    seed: [u8; 32],
    signing_key: SigningKey,
}

impl Clone for GateKeypair {
    fn clone(&self) -> Self {
        Self::from_seed(self.seed)
    }
}

impl fmt::Debug for GateKeypair {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GateKeypair")
            .field("public_key", &self.public_key_string())
            .field("seed", &"<redacted>")
            .finish()
    }
}

impl Drop for GateKeypair {
    fn drop(&mut self) {
        self.seed.zeroize();
    }
}

impl GateKeypair {
    /// Generates a fresh Ed25519 keypair from OS CSPRNG entropy (`getrandom`).
    pub fn generate() -> Result<Self, GateError> {
        let mut seed = [0u8; 32];
        getrandom::getrandom(&mut seed)
            .map_err(|e| GateError::CryptoError(format!("OS CSPRNG entropy failure: {e}")))?;
        let kp = Self::from_seed(seed);
        seed.zeroize();
        Ok(kp)
    }

    /// Constructs a deterministic Ed25519 keypair from a 32-byte seed.
    pub fn from_seed(seed: [u8; 32]) -> Self {
        let signing_key = SigningKey::from_bytes(&seed);
        Self { seed, signing_key }
    }

    /// Parses a 32-byte secret seed from 64 hex characters (optional `ed25519:` prefix).
    pub fn from_hex(raw: &str) -> Result<Self, GateError> {
        let mut bytes = decode_hex_32(raw, "private key")?;
        let kp = Self::from_seed(bytes);
        bytes.zeroize();
        Ok(kp)
    }

    /// Loads a `GateKeypair` from a key file supporting either raw 64-char hex or JSON
    /// (`{"private_key_hex": "...", "public_key": "ed25519:..."}`).
    pub fn load_from_file(path: &Path) -> Result<Self, GateError> {
        let mut content = fs::read_to_string(path).map_err(|e| {
            GateError::CryptoError(format!("Failed reading keyfile '{}': {e}", path.display()))
        })?;
        let trimmed = content.trim();
        let res = if trimmed.starts_with('{') {
            let mut parsed: KeyfileJson = serde_json::from_str(trimmed).map_err(|e| {
                GateError::CryptoError(format!(
                    "Malformed JSON keyfile '{}': {e}",
                    path.display()
                ))
            })?;
            let kp = Self::from_hex(&parsed.private_key_hex)?;
            parsed.private_key_hex.zeroize();
            if !parsed.public_key.trim().is_empty() {
                let declared = normalize_public_key(&parsed.public_key)?;
                let derived = kp.public_key_string();
                if declared != derived {
                    return Err(GateError::CryptoError(format!(
                        "Keyfile '{}' public_key '{}' does not match derived key '{}'",
                        path.display(),
                        declared,
                        derived
                    )));
                }
            }
            Ok(kp)
        } else {
            Self::from_hex(trimmed)
        };
        content.zeroize();
        res
    }

    /// Saves this keypair as a structured JSON keyfile (applying `0o600` permissions on Unix).
    pub fn save_to_file(&self, path: &Path) -> Result<(), GateError> {
        if let Some(parent) = path.parent() {
            if !parent.as_os_str().is_empty() {
                fs::create_dir_all(parent).map_err(|e| {
                    GateError::IoError(format!(
                        "Failed creating keyfile directory '{}': {e}",
                        parent.display()
                    ))
                })?;
            }
        }
        let mut priv_hex = hex::encode(self.seed);
        let obj = KeyfileJson {
            schema_version: default_keyfile_schema(),
            private_key_hex: priv_hex.clone(),
            public_key: self.public_key_string(),
        };
        priv_hex.zeroize();

        let mut encoded = serde_json::to_string_pretty(&obj).map_err(|e| {
            GateError::CryptoError(format!("Failed serializing keyfile JSON: {e}"))
        })?;
        encoded.push('\n');
        let write_res = fs::write(path, encoded.as_bytes());
        encoded.zeroize();
        write_res.map_err(|e| {
            GateError::IoError(format!("Failed writing keyfile '{}': {e}", path.display()))
        })?;

        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            let _ = fs::set_permissions(path, fs::Permissions::from_mode(0o600));
        }
        Ok(())
    }

    /// Converts into an `axiom_verify::tier3::KeyPair` for Tier 3 PCC bundle signing.
    pub fn to_tier3_keypair(&self) -> axiom_verify::tier3::KeyPair {
        axiom_verify::tier3::KeyPair::from_seed(self.seed)
    }

    /// Returns the raw 32-byte Ed25519 verifying key.
    pub fn public_key_bytes(&self) -> [u8; 32] {
        self.signing_key.verifying_key().to_bytes()
    }

    /// Returns the canonical `"ed25519:<64_lower_hex>"` public key string.
    pub fn public_key_string(&self) -> String {
        format!("ed25519:{}", hex::encode(self.public_key_bytes()))
    }

    /// Signs arbitrary message bytes with RFC 8032 deterministic Ed25519.
    pub fn sign_bytes(&self, msg: &[u8]) -> [u8; 64] {
        self.signing_key.sign(msg).to_bytes()
    }

    /// Signs arbitrary message bytes and returns `"ed25519:<128_lower_hex>"`.
    pub fn sign_bytes_prefixed(&self, msg: &[u8]) -> String {
        format!("ed25519:{}", hex::encode(self.sign_bytes(msg)))
    }
}

/// Normalizes an Ed25519 public key (raw 64-hex or `ed25519:<64-hex>`) to canonical
/// lowercase `"ed25519:<64_lower_hex>"` and verifies it decodes to a valid curve point.
pub fn normalize_public_key(raw: &str) -> Result<String, GateError> {
    let bytes = decode_hex_32(raw, "public key")?;
    let _ = VerifyingKey::from_bytes(&bytes)
        .map_err(|e| GateError::CryptoError(format!("Invalid Ed25519 public key point: {e}")))?;
    Ok(format!("ed25519:{}", hex::encode(bytes)))
}

/// Verifies an Ed25519 signature (`"ed25519:<128_hex>"` or raw 128-hex) against `pubkey_str`
/// (`"ed25519:<64_hex>"` or raw 64-hex) over `msg`.
pub fn verify_bytes(pubkey_str: &str, msg: &[u8], sig_hex: &str) -> Result<(), GateError> {
    let pub_bytes = decode_hex_32(pubkey_str, "public key")?;
    let vk = VerifyingKey::from_bytes(&pub_bytes)
        .map_err(|e| GateError::CryptoError(format!("Invalid Ed25519 public key: {e}")))?;
    let sig_bytes = decode_hex_64(sig_hex, "signature")?;
    let sig = Signature::from_bytes(&sig_bytes);
    vk.verify(msg, &sig)
        .map_err(|_| GateError::CryptoError("Ed25519 signature verification failed".into()))
}

/// Canonicalizes a `HumanTrustManifest` JSON value via `axiom_tcb::canonicalize_json`,
/// signs it with `keypair`, inserts `"author_public_key"` and `"signature"`, and verifies the
/// result through frozen `axiom_tcb::verify_manifest_value`.
pub fn sign_trust_manifest(
    manifest_value: &mut serde_json::Value,
    keypair: &GateKeypair,
) -> Result<(), GateError> {
    let obj = manifest_value.as_object_mut().ok_or_else(|| {
        GateError::CryptoError("Trust manifest root must be a JSON object".into())
    })?;
    obj.remove("signature");
    obj.insert(
        "author_public_key".into(),
        serde_json::Value::String(keypair.public_key_string()),
    );

    let canonical = canonicalize_json(manifest_value).map_err(|e| {
        GateError::CryptoError(format!("Failed canonicalizing trust manifest JSON: {e}"))
    })?;
    let sig_prefixed = keypair.sign_bytes_prefixed(&canonical);
    manifest_value
        .as_object_mut()
        .unwrap()
        .insert("signature".into(), serde_json::Value::String(sig_prefixed));

    verify_manifest_value(manifest_value.clone()).map_err(|e| {
        GateError::UntrustedCertificate(format!(
            "Signed trust manifest failed frozen axiom-tcb self-check: {e}"
        ))
    })?;
    Ok(())
}

/// Computes the exact signed byte buffer `b"AXIOM_GATE_POLICY_V1:" || JCS(policy without signature)`.
pub fn canonical_policy_signing_bytes(policy: &GatePolicy) -> Result<Vec<u8>, GateError> {
    let mut val = serde_json::to_value(policy).map_err(|e| {
        GateError::PolicyInvalid(format!("Failed serializing GatePolicy to JSON value: {e}"))
    })?;
    let obj = val.as_object_mut().ok_or_else(|| {
        GateError::PolicyInvalid("GatePolicy must serialize to a JSON object".into())
    })?;
    obj.remove("signature");

    let canonical = canonicalize_json(&val).map_err(|e| {
        GateError::PolicyInvalid(format!("Failed canonicalizing GatePolicy JSON: {e}"))
    })?;
    let mut msg = Vec::with_capacity(POLICY_SIGNING_DOMAIN.len() + canonical.len());
    msg.extend_from_slice(POLICY_SIGNING_DOMAIN);
    msg.extend_from_slice(&canonical);
    Ok(msg)
}

/// Signs a `GatePolicy` in place using `keypair`, setting `signer_public_key` and `signature`.
pub fn sign_policy_document(
    policy: &mut GatePolicy,
    keypair: &GateKeypair,
) -> Result<(), GateError> {
    policy.signer_public_key = keypair.public_key_string();
    policy.signature.clear();
    policy.validate_structure_unsigned()?;

    let msg = canonical_policy_signing_bytes(policy)?;
    policy.signature = keypair.sign_bytes_prefixed(&msg);
    Ok(())
}

/// Verifies a signed `GatePolicy` envelope (structure, optional trusted keyring membership,
/// and Ed25519 signature over `AXIOM_GATE_POLICY_V1:` + JCS canonical JSON).
pub fn verify_policy_signature(
    policy: &GatePolicy,
    trusted_pubkeys: &[String],
) -> Result<(), GateError> {
    policy.validate_structure()?;

    let signer_norm = normalize_public_key(&policy.signer_public_key).map_err(|e| {
        GateError::PolicyInvalid(format!(
            "Invalid signer_public_key on tool '{}': {e}",
            policy.tool_name
        ))
    })?;

    if !trusted_pubkeys.is_empty() {
        let mut allowed = false;
        for tk in trusted_pubkeys {
            if let Ok(norm) = normalize_public_key(tk) {
                if norm == signer_norm {
                    allowed = true;
                    break;
                }
            }
        }
        if !allowed {
            return Err(GateError::PolicyInvalid(format!(
                "Policy signer '{}' for tool '{}' is not in the trusted organization keyring",
                signer_norm, policy.tool_name
            )));
        }
    }

    if !policy.signature.starts_with("ed25519:") {
        return Err(GateError::PolicyInvalid(format!(
            "Policy signature for tool '{}' must start with 'ed25519:'",
            policy.tool_name
        )));
    }

    let msg = canonical_policy_signing_bytes(policy)?;
    verify_bytes(&signer_norm, &msg, &policy.signature).map_err(|_| {
        GateError::PolicyInvalid(format!(
            "Ed25519 policy signature verification failed for tool '{}' (possible tampering)",
            policy.tool_name
        ))
    })
}

fn strip_ed25519_prefix(raw: &str) -> &str {
    let trimmed = raw.trim();
    trimmed.strip_prefix("ed25519:").unwrap_or(trimmed)
}

fn decode_hex_32(raw: &str, label: &str) -> Result<[u8; 32], GateError> {
    let hex_str = strip_ed25519_prefix(raw);
    if hex_str.len() != 64 || !hex_str.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(GateError::CryptoError(format!(
            "{label} must be 64 hex characters (32 bytes)"
        )));
    }
    let decoded = hex::decode(hex_str)
        .map_err(|e| GateError::CryptoError(format!("Invalid hex in {label}: {e}")))?;
    let mut arr = [0u8; 32];
    arr.copy_from_slice(&decoded);
    Ok(arr)
}

fn decode_hex_64(raw: &str, label: &str) -> Result<[u8; 64], GateError> {
    let hex_str = strip_ed25519_prefix(raw);
    if hex_str.len() != 128 || !hex_str.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(GateError::CryptoError(format!(
            "{label} must be 128 hex characters (64 bytes)"
        )));
    }
    let decoded = hex::decode(hex_str)
        .map_err(|e| GateError::CryptoError(format!("Invalid hex in {label}: {e}")))?;
    let mut arr = [0u8; 64];
    arr.copy_from_slice(&decoded);
    Ok(arr)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::policy::{GateSandboxSpec, PackTier};

    #[test]
    fn test_keygen_save_load_and_sign_verify() {
        let kp = GateKeypair::generate().expect("generate CSPRNG Ed25519 keypair");
        let pub_str = kp.public_key_string();
        assert!(pub_str.starts_with("ed25519:"));
        assert_eq!(pub_str.len(), "ed25519:".len() + 64);

        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let path = std::env::temp_dir().join(format!(
            "axiom_gate_keypair_test_{}_{nanos}.json",
            std::process::id()
        ));
        kp.save_to_file(&path).expect("save keypair");
        let loaded = GateKeypair::load_from_file(&path).expect("load JSON keypair");
        assert_eq!(loaded.public_key_string(), pub_str);

        let msg = b"axiom-gate-crypto-check";
        let sig = loaded.sign_bytes_prefixed(msg);
        verify_bytes(&pub_str, msg, &sig).expect("valid signature must verify");
        assert!(verify_bytes(&pub_str, b"tampered", &sig).is_err());

        // Also test raw hex keyfile loading
        let raw_path = std::env::temp_dir().join(format!(
            "axiom_gate_rawkey_test_{}_{nanos}.key",
            std::process::id()
        ));
        fs::write(&raw_path, "42".repeat(32)).unwrap();
        let raw_kp = GateKeypair::load_from_file(&raw_path).expect("load raw hex key");
        assert_eq!(
            raw_kp.public_key_string(),
            "ed25519:2152f8d19b791d24453242e15f2eab6cb7cffa7b6a5ed30097960e069881db12"
        );

        let _ = fs::remove_file(&path);
        let _ = fs::remove_file(&raw_path);
    }

    #[test]
    fn test_sign_trust_manifest_passes_frozen_tcb() {
        let kp = GateKeypair::from_seed([0x2Au8; 32]);
        let mut val = serde_json::json!({
            "@context": "https://axiom-lang.org/spec/v0.1/trust.jsonld",
            "manifest_id": "axiom_gate_unit_manifest",
            "module_hash": format!("blake3:{}", "a".repeat(64)),
            "trust_tier": 2,
            "max_gas_limit": 50_000_000u64,
            "allowed_capabilities": ["fs.read", "clock"],
            "tcb_checker_version": "0.1.0",
        });
        sign_trust_manifest(&mut val, &kp).expect("must pass frozen axiom_tcb");
        let raw_json = serde_json::to_string_pretty(&val).unwrap();
        let verified = axiom_tcb::verify_manifest_signature(&raw_json)
            .expect("frozen verify_manifest_signature must accept");
        assert_eq!(verified.author_public_key, kp.public_key_string());
    }

    #[test]
    fn test_policy_sign_verify_and_tamper_detection() {
        let kp = GateKeypair::from_seed([0x11u8; 32]);
        let other = GateKeypair::from_seed([0x22u8; 32]);
        let mut policy = GatePolicy {
            schema_version: "axiom-gate/v1".into(),
            tool_name: "secret_safe_reader".into(),
            pack_tier: PackTier::Core,
            description: "Safe jailed file reader".into(),
            entry_function: "read_safe_file".into(),
            module_path: "tools/core/secret_safe_reader.axiom".into(),
            trust_manifest_path: "secret_safe_reader.trust.jsonld".into(),
            pcc_bundle_path: "secret_safe_reader.pcc.json".into(),
            module_blake3: format!("blake3:{}", "b".repeat(64)),
            manifest_id: "axiom_gate_secret_safe_reader".into(),
            execution_backend: "wasm".into(),
            fuel_limit: 50_000_000,
            rate_limit_per_minute: 60,
            sandbox: GateSandboxSpec::default(),
            input_schema: serde_json::json!({"type":"object","properties":{}}),
            arg_mapping: vec!["path".into(), "max_chars".into()],
            pinned_args: std::collections::BTreeMap::new(),
            host_state_args: std::collections::BTreeMap::new(),
            signer_public_key: String::new(),
            signature: String::new(),
        };

        sign_policy_document(&mut policy, &kp).expect("sign policy");
        verify_policy_signature(&policy, &[kp.public_key_string()])
            .expect("trusted key must verify");

        // Untrusted org keyring must reject
        let err_untrusted = verify_policy_signature(&policy, &[other.public_key_string()])
            .expect_err("untrusted key must fail");
        assert_eq!(err_untrusted.diagnostic_code(), "E0730_GATE_POLICY_INVALID");

        // 1-bit tamper in policy field must reject
        let mut tampered = policy.clone();
        tampered.rate_limit_per_minute = 9999;
        let err_tampered = verify_policy_signature(&tampered, &[kp.public_key_string()])
            .expect_err("tampered policy must fail");
        assert_eq!(err_tampered.diagnostic_code(), "E0730_GATE_POLICY_INVALID");
    }
}
