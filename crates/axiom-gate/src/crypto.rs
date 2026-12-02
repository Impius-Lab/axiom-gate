#![forbid(unsafe_code)]

//! Ed25519 keyring, zeroizing secret key management, duplicate-key-free JSON parsing,
//! and RFC-8785 canonical signing.

use std::fmt;
use std::fs;
use std::io::Write;
use std::path::Path;

use axiom_tcb::{canonicalize_json, verify_manifest_value};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use serde::de::{self, DeserializeSeed, MapAccess, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};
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

/// Generates a 32-byte (64 lowercase hex char) CSPRNG secret token via OS entropy (`getrandom`).
pub fn generate_csprng_hex_token() -> Result<String, GateError> {
    let mut buf = [0u8; 32];
    getrandom::getrandom(&mut buf)
        .map_err(|e| GateError::CryptoError(format!("OS CSPRNG entropy failure: {e}")))?;
    let encoded = hex::encode(buf);
    buf.zeroize();
    Ok(encoded)
}

/// Constant-time, length-hiding string comparison using BLAKE3 digest equality (`blake3::Hash::eq`).
pub fn constant_time_token_eq(a: &str, b: &str) -> bool {
    blake3::hash(a.as_bytes()) == blake3::hash(b.as_bytes())
}

struct UniqueJsonValue(serde_json::Value);

impl<'de> Deserialize<'de> for UniqueJsonValue {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct UniqueJsonVisitor;

        impl<'de> Visitor<'de> for UniqueJsonVisitor {
            type Value = serde_json::Value;

            fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
                formatter.write_str("any valid JSON value without duplicate object keys")
            }

            fn visit_bool<E>(self, v: bool) -> Result<Self::Value, E> {
                Ok(serde_json::Value::Bool(v))
            }

            fn visit_i64<E>(self, v: i64) -> Result<Self::Value, E> {
                Ok(serde_json::Value::Number(v.into()))
            }

            fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E> {
                Ok(serde_json::Value::Number(v.into()))
            }

            fn visit_f64<E>(self, v: f64) -> Result<Self::Value, E>
            where
                E: de::Error,
            {
                if !v.is_finite() {
                    return Err(E::custom("Non-finite JSON float value rejected"));
                }
                serde_json::Number::from_f64(v)
                    .map(serde_json::Value::Number)
                    .ok_or_else(|| E::custom("Invalid JSON float value"))
            }

            fn visit_str<E>(self, v: &str) -> Result<Self::Value, E> {
                Ok(serde_json::Value::String(v.to_string()))
            }

            fn visit_string<E>(self, v: String) -> Result<Self::Value, E> {
                Ok(serde_json::Value::String(v))
            }

            fn visit_none<E>(self) -> Result<Self::Value, E> {
                Ok(serde_json::Value::Null)
            }

            fn visit_unit<E>(self) -> Result<Self::Value, E> {
                Ok(serde_json::Value::Null)
            }

            fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
            where
                A: SeqAccess<'de>,
            {
                let mut vec = Vec::new();
                while let Some(elem) = seq.next_element::<UniqueJsonValue>()? {
                    vec.push(elem.0);
                }
                Ok(serde_json::Value::Array(vec))
            }

            fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
            where
                A: MapAccess<'de>,
            {
                let mut out = serde_json::Map::new();
                while let Some(key) = map.next_key::<String>()? {
                    if out.contains_key(&key) {
                        return Err(de::Error::custom(format!(
                            "Duplicate JSON object key '{key}' rejected"
                        )));
                    }
                    let val: UniqueJsonValue = map.next_value()?;
                    out.insert(key, val.0);
                }
                Ok(serde_json::Value::Object(out))
            }
        }

        struct Seed;
        impl<'de> DeserializeSeed<'de> for Seed {
            type Value = serde_json::Value;
            fn deserialize<D2>(self, deserializer: D2) -> Result<Self::Value, D2::Error>
            where
                D2: Deserializer<'de>,
            {
                deserializer.deserialize_any(UniqueJsonVisitor)
            }
        }

        Seed.deserialize(deserializer).map(UniqueJsonValue)
    }
}

/// Parses a JSON string into a `serde_json::Value`, strictly rejecting any duplicate object keys
/// at any nesting depth and rejecting trailing non-whitespace tokens.
pub fn parse_json_value_no_duplicate_keys(raw: &str) -> Result<serde_json::Value, GateError> {
    let mut de = serde_json::Deserializer::from_str(raw);
    let parsed = UniqueJsonValue::deserialize(&mut de).map_err(|e| {
        GateError::PolicyInvalid(format!("Invalid or duplicate-key JSON payload: {e}"))
    })?;
    de.end().map_err(|e| {
        GateError::PolicyInvalid(format!("Trailing characters after JSON payload: {e}"))
    })?;
    Ok(parsed.0)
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

    /// Saves this keypair as a structured JSON keyfile, creating it atomically with `0o600` on Unix.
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

        let write_res = (|| -> std::io::Result<()> {
            let mut opts = fs::OpenOptions::new();
            opts.write(true).create(true).truncate(true);
            #[cfg(unix)]
            {
                use std::os::unix::fs::OpenOptionsExt;
                opts.mode(0o600);
            }
            let mut file = opts.open(path)?;
            #[cfg(unix)]
            {
                use std::os::unix::fs::PermissionsExt;
                file.set_permissions(fs::Permissions::from_mode(0o600))?;
            }
            file.write_all(encoded.as_bytes())?;
            file.flush()?;
            file.sync_data()?;
            Ok(())
        })();
        encoded.zeroize();
        write_res.map_err(|e| {
            GateError::IoError(format!("Failed writing keyfile '{}': {e}", path.display()))
        })?;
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
/// lowercase `"ed25519:<64_lower_hex>"`, verifies it decodes to a valid curve point,
/// and rejects small-order weak torsion points (`vk.is_weak()`).
pub fn normalize_public_key(raw: &str) -> Result<String, GateError> {
    let bytes = decode_hex_32(raw, "public key")?;
    let vk = VerifyingKey::from_bytes(&bytes)
        .map_err(|e| GateError::CryptoError(format!("Invalid Ed25519 public key point: {e}")))?;
    if vk.is_weak() {
        return Err(GateError::CryptoError(
            "Weak / small-order Ed25519 public key point rejected".into(),
        ));
    }
    Ok(format!("ed25519:{}", hex::encode(bytes)))
}

/// Resolves a list of CLI/config public-key specs where each item may be either:
/// - a literal Ed25519 public key (`ed25519:<64_hex>` or raw 64-hex), or
/// - a filesystem path to a `.pub` / keyring text file (one key per non-empty, non-`#` line).
pub fn resolve_trusted_pubkeys(specs: &[String]) -> Result<Vec<String>, GateError> {
    let mut resolved = Vec::new();
    for raw in specs {
        let trimmed = raw.trim();
        if trimmed.is_empty() {
            continue;
        }
        if let Ok(norm) = normalize_public_key(trimmed) {
            if !resolved.contains(&norm) {
                resolved.push(norm);
            }
            continue;
        }
        let path = Path::new(trimmed);
        if path.is_file() {
            let content = fs::read_to_string(path).map_err(|e| {
                GateError::CryptoError(format!(
                    "Failed reading public key file '{}': {e}",
                    path.display()
                ))
            })?;
            let mut found_any = false;
            for (idx, line) in content.lines().enumerate() {
                let l = line.trim();
                if l.is_empty() || l.starts_with('#') {
                    continue;
                }
                let norm = normalize_public_key(l).map_err(|e| {
                    GateError::CryptoError(format!(
                        "Invalid Ed25519 public key on line {} of '{}': {e}",
                        idx + 1,
                        path.display()
                    ))
                })?;
                found_any = true;
                if !resolved.contains(&norm) {
                    resolved.push(norm);
                }
            }
            if !found_any {
                return Err(GateError::CryptoError(format!(
                    "Public key file '{}' contains no valid Ed25519 keys",
                    path.display()
                )));
            }
        } else {
            // Surface canonical validation error
            let _ = normalize_public_key(trimmed)?;
        }
    }
    Ok(resolved)
}

/// Strictly verifies a canonical lowercase `"ed25519:<128_lower_hex>"` Ed25519 signature
/// against `pubkey_str` over `msg` using `VerifyingKey::verify_strict` and rejecting weak keys.
pub fn verify_bytes(pubkey_str: &str, msg: &[u8], sig_hex: &str) -> Result<(), GateError> {
    let pub_bytes = decode_hex_32(pubkey_str, "public key")?;
    let vk = VerifyingKey::from_bytes(&pub_bytes)
        .map_err(|e| GateError::CryptoError(format!("Invalid Ed25519 public key: {e}")))?;
    if vk.is_weak() {
        return Err(GateError::CryptoError(
            "Weak / small-order Ed25519 public key point rejected".into(),
        ));
    }
    let sig_bytes = decode_strict_ed25519_sig(sig_hex)?;
    let sig = Signature::from_bytes(&sig_bytes);
    vk.verify_strict(msg, &sig)
        .map_err(|_| GateError::CryptoError("Ed25519 strict signature verification failed".into()))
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

/// Computes the exact signed byte buffer `b"AXIOM_GATE_POLICY_V1:" || JCS(raw JSON value without signature)`.
pub fn canonical_policy_signing_bytes_from_value(
    raw_val: &serde_json::Value,
) -> Result<Vec<u8>, GateError> {
    let mut val = raw_val.clone();
    let obj = val.as_object_mut().ok_or_else(|| {
        GateError::PolicyInvalid("GatePolicy JSON root must be a JSON object".into())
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

/// Computes the exact signed byte buffer `b"AXIOM_GATE_POLICY_V1:" || JCS(policy without signature)`.
pub fn canonical_policy_signing_bytes(policy: &GatePolicy) -> Result<Vec<u8>, GateError> {
    let val = serde_json::to_value(policy).map_err(|e| {
        GateError::PolicyInvalid(format!("Failed serializing GatePolicy to JSON value: {e}"))
    })?;
    canonical_policy_signing_bytes_from_value(&val)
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

/// Verifies a signed `GatePolicy` envelope against a required non-empty trusted keyring
/// (fail-closed by default).
pub fn verify_policy_signature(
    policy: &GatePolicy,
    trusted_pubkeys: &[String],
) -> Result<(), GateError> {
    verify_policy_signature_with_options(policy, trusted_pubkeys, false)
}

/// Verifies a signed `GatePolicy` struct with explicit opt-in for empty-keyring dev mode.
pub fn verify_policy_signature_with_options(
    policy: &GatePolicy,
    trusted_pubkeys: &[String],
    allow_unpinned_dev: bool,
) -> Result<(), GateError> {
    let val = serde_json::to_value(policy).map_err(|e| {
        GateError::PolicyInvalid(format!("Failed serializing GatePolicy to JSON value: {e}"))
    })?;
    verify_policy_value_signature(&val, policy, trusted_pubkeys, allow_unpinned_dev)
}

/// Verifies a signed `GatePolicy` directly over its raw duplicate-key-free `serde_json::Value`
/// (enforcing structure, strict keyring membership unless `allow_unpinned_dev`, canonical
/// lowercase signature format, and strict Ed25519 verification).
pub fn verify_policy_value_signature(
    raw_val: &serde_json::Value,
    policy: &GatePolicy,
    trusted_pubkeys: &[String],
    allow_unpinned_dev: bool,
) -> Result<(), GateError> {
    policy.validate_structure()?;

    let signer_norm = normalize_public_key(&policy.signer_public_key).map_err(|e| {
        GateError::PolicyInvalid(format!(
            "Invalid signer_public_key on tool '{}': {e}",
            policy.tool_name
        ))
    })?;

    let resolved_trusted = resolve_trusted_pubkeys(trusted_pubkeys).map_err(|e| {
        GateError::PolicyInvalid(format!("Invalid trusted keyring entry: {e}"))
    })?;

    if resolved_trusted.is_empty() {
        if !allow_unpinned_dev {
            return Err(GateError::PolicyInvalid(format!(
                "Trusted organization keyring is empty for tool '{}'; pass --pubkey <key_or_file> (or --allow-unpinned-dev for local development)",
                policy.tool_name
            )));
        }
    } else if !resolved_trusted.iter().any(|tk| tk == &signer_norm) {
        return Err(GateError::PolicyInvalid(format!(
            "Policy signer '{}' for tool '{}' is not in the trusted organization keyring",
            signer_norm, policy.tool_name
        )));
    }

    let msg = canonical_policy_signing_bytes_from_value(raw_val)?;
    verify_bytes(&signer_norm, &msg, &policy.signature).map_err(|e| {
        GateError::PolicyInvalid(format!(
            "Ed25519 policy signature verification failed for tool '{}' ({e})",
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

fn decode_strict_ed25519_sig(raw: &str) -> Result<[u8; 64], GateError> {
    let Some(hex_str) = raw.strip_prefix("ed25519:") else {
        return Err(GateError::CryptoError(
            "Ed25519 signature must start with exact 'ed25519:' prefix".into(),
        ));
    };
    if hex_str.len() != 128
        || !hex_str
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
    {
        return Err(GateError::CryptoError(
            "Ed25519 signature must be strictly lowercase 'ed25519:<128_lower_hex>'".into(),
        ));
    }
    let decoded = hex::decode(hex_str)
        .map_err(|e| GateError::CryptoError(format!("Invalid hex in signature: {e}")))?;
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

        // Uppercase or unprefixed signature must be rejected strictly
        let upper_sig = format!("ed25519:{}", sig.strip_prefix("ed25519:").unwrap().to_uppercase());
        assert!(verify_bytes(&pub_str, msg, &upper_sig).is_err());
        assert!(verify_bytes(&pub_str, msg, sig.strip_prefix("ed25519:").unwrap()).is_err());

        // Small-order weak torsion public key (identity point [1, 0..0]) must be rejected!
        let mut identity_bytes = [0u8; 32];
        identity_bytes[0] = 1;
        let weak_pub = format!("ed25519:{}", hex::encode(identity_bytes));
        assert!(normalize_public_key(&weak_pub).is_err());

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

        // Test `.pub` file resolution
        let pub_path = std::env::temp_dir().join(format!(
            "axiom_gate_pubfile_test_{}_{nanos}.pub",
            std::process::id()
        ));
        fs::write(&pub_path, format!("# org key\n{pub_str}\n")).unwrap();
        let resolved =
            resolve_trusted_pubkeys(&[pub_path.to_string_lossy().to_string()]).expect("resolve pub file");
        assert_eq!(resolved, vec![pub_str]);

        let _ = fs::remove_file(&path);
        let _ = fs::remove_file(&raw_path);
        let _ = fs::remove_file(&pub_path);
    }

    #[test]
    fn test_duplicate_json_keys_rejected() {
        let dup = r#"{"a": 1, "a": 2}"#;
        assert!(parse_json_value_no_duplicate_keys(dup).is_err());
        let nested_dup = r#"{"outer": {"k": 1, "k": 2}}"#;
        assert!(parse_json_value_no_duplicate_keys(nested_dup).is_err());
        let ok = r#"{"a": 1, "b": {"a": 2}}"#;
        let v = parse_json_value_no_duplicate_keys(ok).expect("distinct keys must pass");
        assert_eq!(v["a"], 1);
        assert_eq!(v["b"]["a"], 2);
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
            pcc_blake3: format!("blake3:{}", "c".repeat(64)),
            trust_manifest_blake3: format!("blake3:{}", "d".repeat(64)),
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

        // Empty keyring MUST fail closed by default!
        let err_empty = verify_policy_signature(&policy, &[])
            .expect_err("empty keyring must fail closed");
        assert_eq!(err_empty.diagnostic_code(), "E0730_GATE_POLICY_INVALID");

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
