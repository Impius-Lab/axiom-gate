#![forbid(unsafe_code)]

use super::canonical::canonicalize_json;
use super::schema::HumanTrustManifest;
use crate::TcbError;

pub fn hex_decode_32(hex: &str) -> Result<[u8; 32], TcbError> {
    if hex.len() != 64 {
        return Err(TcbError::InvalidPublicKeyFormat);
    }
    let mut out = [0u8; 32];
    hex_decode_slice(hex, &mut out)?;
    Ok(out)
}

pub fn hex_decode_64(hex: &str) -> Result<[u8; 64], TcbError> {
    if hex.len() != 128 {
        return Err(TcbError::InvalidSignatureFormat);
    }
    let mut out = [0u8; 64];
    hex_decode_slice(hex, &mut out)?;
    Ok(out)
}

fn hex_decode_slice(hex: &str, out: &mut [u8]) -> Result<(), TcbError> {
    let bytes = hex.as_bytes();
    for (i, target) in out.iter_mut().enumerate() {
        let hi = hex_char_val(bytes[i * 2])?;
        let lo = hex_char_val(bytes[i * 2 + 1])?;
        *target = (hi << 4) | lo;
    }
    Ok(())
}

fn hex_char_val(c: u8) -> Result<u8, TcbError> {
    match c {
        b'0'..=b'9' => Ok(c - b'0'),
        b'a'..=b'f' => Ok(c - b'a' + 10),
        b'A'..=b'F' => Ok(c - b'A' + 10),
        _ => Err(TcbError::InvalidHexCharacter),
    }
}

/// Verifies detached Ed25519 signature over RFC-8785 canonical JSON-LD manifest payload
pub fn verify_manifest_signature(manifest_json_str: &str) -> Result<HumanTrustManifest, TcbError> {
    let val: serde_json::Value = serde_json::from_str(manifest_json_str)
        .map_err(|e| TcbError::ManifestParseError(e.to_string()))?;
    verify_manifest_value(val)
}

/// Verifies detached Ed25519 signature directly on a serde_json::Value manifest object
pub fn verify_manifest_value(mut val: serde_json::Value) -> Result<HumanTrustManifest, TcbError> {
    if !val.is_object() {
        return Err(TcbError::InvalidManifestRoot);
    }

    // 1. Extract and remove signature field
    let sig_val = val
        .as_object_mut()
        .unwrap()
        .remove("signature")
        .ok_or(TcbError::MissingSignature)?;
    let sig_str = sig_val.as_str().ok_or(TcbError::InvalidSignatureFormat)?;
    let sig_hex = sig_str
        .strip_prefix("ed25519:")
        .ok_or(TcbError::InvalidSignaturePrefix)?;
    let sig_bytes = hex_decode_64(sig_hex)?;
    let signature = ed25519_dalek::Signature::from_bytes(&sig_bytes);

    // 2. Extract public key
    let pk_val = val
        .as_object()
        .unwrap()
        .get("author_public_key")
        .ok_or(TcbError::MissingPublicKey)?;
    let pk_str = pk_val.as_str().ok_or(TcbError::InvalidPublicKeyFormat)?;
    let pk_hex = pk_str
        .strip_prefix("ed25519:")
        .ok_or(TcbError::InvalidPublicKeyPrefix)?;
    let pk_bytes = hex_decode_32(pk_hex)?;
    let verifying_key = ed25519_dalek::VerifyingKey::from_bytes(&pk_bytes)
        .map_err(|_| TcbError::InvalidPublicKeyBytes)?;

    // 3. Compute RFC-8785 canonical bytes of unsigned payload
    let canonical_payload = canonicalize_json(&val)?;

    // 4. Verify signature strictly
    verifying_key
        .verify_strict(&canonical_payload, &signature)
        .map_err(|_| TcbError::SignatureVerificationFailed)?;

    // 5. Reinsert signature and deserialize strongly-typed struct
    val.as_object_mut()
        .unwrap()
        .insert("signature".into(), sig_val);
    let manifest: HumanTrustManifest = serde_json::from_value(val)
        .map_err(|e| TcbError::ManifestParseError(e.to_string()))?;

    // 6. Validate mandatory field constraints
    if manifest.context != "https://axiom-lang.org/spec/v0.1/trust.jsonld" {
        return Err(TcbError::InvalidContextUri(manifest.context));
    }
    if manifest.trust_tier > 3 {
        return Err(TcbError::InvalidTrustTier(manifest.trust_tier));
    }

    Ok(manifest)
}
