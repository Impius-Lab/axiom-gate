#![forbid(unsafe_code)]

//! Offline-Verifiable Ed25519 Pro License Codec (`GATE-PRO-V1`).
//!
//! Byte-for-byte compatible with the Cloudflare Worker TypeScript implementation in
//! `projects/axiom_gate/web/site/worker/src/license.ts`:
//! - Token format: `GATE-PRO-V1.<payload_b64url>.<sig_b64url>` (strict unpadded RFC 4648 base64url).
//! - Canonical payload JSON (RFC 8785 alphabetical keys, zero extra whitespace):
//!   `{"expires_at_ms":<u64_or_null>,"holder_email_hash":"blake3:<64_lower_hex>","issued_at_ms":<u64>,"license_id":"<str>","tier":"<pro_all|team_org|pro_quant|pro_github|pro_csv>","version":1,"whop_membership_id":"<str>"}`
//! - Signed message bytes: `b"AXIOM_GATE_LICENSE_V1:" || canonical_payload_json.as_bytes()`.

use axiom_tcb::canonicalize_json;
use serde::{Deserialize, Serialize};

use crate::crypto::{
    normalize_public_key, parse_json_value_no_duplicate_keys, verify_bytes, GateKeypair,
};
use crate::error::GateError;
use crate::policy::{is_valid_blake3_string, PackTier};

/// Token prefix for v1 AXIOM Gate offline Pro licenses.
pub const LICENSE_TOKEN_PREFIX: &str = "GATE-PRO-V1";

/// Hard upper bound on accepted license token byte length before base64url decode (`8 KiB`).
pub const MAX_LICENSE_TOKEN_BYTES: usize = 8 * 1024;

/// IEEE-754 / JavaScript `Number.MAX_SAFE_INTEGER` (`2^53 - 1`) for cross-language timestamp parity.
pub const MAX_SAFE_INTEGER: u64 = 9_007_199_254_740_991;

/// Maximum permitted future clock skew for `issued_at_ms` (`5 minutes`).
pub const MAX_LICENSE_CLOCK_SKEW_MS: u64 = 300_000;

/// Domain separation prefix prepended before Ed25519 signing/verification.
pub const LICENSE_SIGNING_DOMAIN: &[u8] = b"AXIOM_GATE_LICENSE_V1:";

/// Valid Pro license tier strings.
pub const VALID_LICENSE_TIERS: &[&str] =
    &["pro_all", "team_org", "pro_quant", "pro_github", "pro_csv"];

/// Default production license authority public key (generated offline via OS CSPRNG;
/// override via `AXIOM_GATE_LICENSE_PUBKEY` or `--license-pubkey` for self-hosted/enterprise).
pub const DEFAULT_PRO_LICENSE_PUBKEY: &str =
    "ed25519:70308151048772ebc5d471c99b973bb3b81395184c1d744850c77eabb638f4b3";

const B64URL_ALPHABET: &[u8; 64] =
    b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";

/// Strict zero-dependency unpadded RFC 4648 URL-safe base64url encoder (`#![forbid(unsafe_code)]`).
pub fn base64url_encode(input: &[u8]) -> String {
    let mut out = String::with_capacity((input.len() * 4).div_ceil(3));
    let (chunks, rem) = input.as_chunks::<3>();
    for chunk in chunks {
        let n = ((chunk[0] as u32) << 16) | ((chunk[1] as u32) << 8) | (chunk[2] as u32);
        out.push(B64URL_ALPHABET[((n >> 18) & 0x3F) as usize] as char);
        out.push(B64URL_ALPHABET[((n >> 12) & 0x3F) as usize] as char);
        out.push(B64URL_ALPHABET[((n >> 6) & 0x3F) as usize] as char);
        out.push(B64URL_ALPHABET[(n & 0x3F) as usize] as char);
    }
    match rem.len() {
        1 => {
            let n = (rem[0] as u32) << 16;
            out.push(B64URL_ALPHABET[((n >> 18) & 0x3F) as usize] as char);
            out.push(B64URL_ALPHABET[((n >> 12) & 0x3F) as usize] as char);
        }
        2 => {
            let n = ((rem[0] as u32) << 16) | ((rem[1] as u32) << 8);
            out.push(B64URL_ALPHABET[((n >> 18) & 0x3F) as usize] as char);
            out.push(B64URL_ALPHABET[((n >> 12) & 0x3F) as usize] as char);
            out.push(B64URL_ALPHABET[((n >> 6) & 0x3F) as usize] as char);
        }
        _ => {}
    }
    out
}

#[inline]
fn decode_b64url_byte(b: u8) -> Result<u32, GateError> {
    match b {
        b'A'..=b'Z' => Ok((b - b'A') as u32),
        b'a'..=b'z' => Ok((b - b'a' + 26) as u32),
        b'0'..=b'9' => Ok((b - b'0' + 52) as u32),
        b'-' => Ok(62),
        b'_' => Ok(63),
        _ => Err(GateError::LicenseRequired(
            "Malformed base64url character in license token".into(),
        )),
    }
}

/// Strict zero-dependency unpadded RFC 4648 URL-safe base64url decoder.
/// Rejects padding `=`, whitespace, invalid characters, invalid lengths, and non-zero trailing bits.
pub fn base64url_decode(input: &str) -> Result<Vec<u8>, GateError> {
    let bytes = input.as_bytes();
    if bytes.is_empty() || bytes.len() % 4 == 1 {
        return Err(GateError::LicenseRequired(
            "Invalid base64url segment length in license token".into(),
        ));
    }
    let rem = bytes.len() % 4;
    let full_quads = (bytes.len() - rem) / 4;
    let out_len = full_quads * 3 + if rem == 2 { 1 } else if rem == 3 { 2 } else { 0 };
    let mut out = Vec::with_capacity(out_len);

    for quad in bytes[..full_quads * 4].as_chunks::<4>().0 {
        let a = decode_b64url_byte(quad[0])?;
        let b = decode_b64url_byte(quad[1])?;
        let c = decode_b64url_byte(quad[2])?;
        let d = decode_b64url_byte(quad[3])?;
        let n = (a << 18) | (b << 12) | (c << 6) | d;
        out.push(((n >> 16) & 0xFF) as u8);
        out.push(((n >> 8) & 0xFF) as u8);
        out.push((n & 0xFF) as u8);
    }

    let tail = &bytes[full_quads * 4..];
    if rem == 2 {
        let a = decode_b64url_byte(tail[0])?;
        let b = decode_b64url_byte(tail[1])?;
        if (b & 0x0F) != 0 {
            return Err(GateError::LicenseRequired(
                "Non-canonical base64url trailing bits in license token".into(),
            ));
        }
        out.push((((a << 2) | (b >> 4)) & 0xFF) as u8);
    } else if rem == 3 {
        let a = decode_b64url_byte(tail[0])?;
        let b = decode_b64url_byte(tail[1])?;
        let c = decode_b64url_byte(tail[2])?;
        if (c & 0x03) != 0 {
            return Err(GateError::LicenseRequired(
                "Non-canonical base64url trailing bits in license token".into(),
            ));
        }
        let n = (a << 12) | (b << 6) | c;
        out.push(((n >> 10) & 0xFF) as u8);
        out.push(((n >> 2) & 0xFF) as u8);
    }

    Ok(out)
}

/// Offline Ed25519 Pro license payload matching TypeScript `LicensePayload` byte-for-byte.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProLicensePayload {
    pub version: u8,
    pub license_id: String,
    pub tier: String,
    pub holder_email_hash: String,
    pub issued_at_ms: u64,
    pub expires_at_ms: Option<u64>,
    pub whop_membership_id: String,
}

/// Structured license verification summary for CLI & Local Gate Studio APIs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LicenseStatusReport {
    pub active: bool,
    pub expired: bool,
    pub public_key: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub payload: Option<ProLicensePayload>,
    pub unlocked_packs: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub error: Option<String>,
}

/// Computes `blake3:<64_lower_hex>` over trimmed, lowercased UTF-8 holder email bytes.
pub fn hash_holder_email(email: &str) -> String {
    let normalized = email.trim().to_ascii_lowercase();
    format!("blake3:{}", blake3::hash(normalized.as_bytes()).to_hex())
}

/// Validates all fields of `ProLicensePayload` strictly.
pub fn validate_license_payload(payload: &ProLicensePayload) -> Result<(), GateError> {
    if payload.version != 1 {
        return Err(GateError::LicenseRequired(format!(
            "Unsupported license payload version {} (expected 1)",
            payload.version
        )));
    }
    if payload.license_id.is_empty() || payload.license_id.len() > 128 {
        return Err(GateError::LicenseRequired(
            "Invalid license_id length (must be 1..=128 chars)".into(),
        ));
    }
    if !VALID_LICENSE_TIERS.contains(&payload.tier.as_str()) {
        return Err(GateError::LicenseRequired(format!(
            "Invalid license tier '{}' (expected pro_all|team_org|pro_quant|pro_github|pro_csv)",
            payload.tier
        )));
    }
    if !is_valid_blake3_string(&payload.holder_email_hash)
        || payload.holder_email_hash != payload.holder_email_hash.to_ascii_lowercase()
    {
        return Err(GateError::LicenseRequired(
            "holder_email_hash must be blake3:<64 lowercase hex>".into(),
        ));
    }
    if payload.whop_membership_id.is_empty() || payload.whop_membership_id.len() > 128 {
        return Err(GateError::LicenseRequired(
            "Invalid whop_membership_id length (must be 1..=128 chars)".into(),
        ));
    }
    if payload.issued_at_ms == 0 || payload.issued_at_ms > MAX_SAFE_INTEGER {
        return Err(GateError::LicenseRequired(format!(
            "Invalid issued_at_ms {} (must be in 1..={MAX_SAFE_INTEGER})",
            payload.issued_at_ms
        )));
    }
    if let Some(exp) = payload.expires_at_ms {
        if exp > MAX_SAFE_INTEGER {
            return Err(GateError::LicenseRequired(format!(
                "Invalid expires_at_ms {exp} (exceeds MAX_SAFE_INTEGER {MAX_SAFE_INTEGER})"
            )));
        }
        if exp <= payload.issued_at_ms {
            return Err(GateError::LicenseRequired(format!(
                "Invalid license validity window: expires_at_ms ({exp}) must be strictly greater than issued_at_ms ({})",
                payload.issued_at_ms
            )));
        }
    }
    Ok(())
}

/// Serializes `ProLicensePayload` into strict RFC 8785 JCS canonical JSON matching TypeScript
/// `canonicalizeLicensePayload` byte-for-byte.
pub fn canonicalize_license_payload(payload: &ProLicensePayload) -> Result<String, GateError> {
    validate_license_payload(payload)?;
    let val = serde_json::to_value(payload).map_err(|e| {
        GateError::LicenseRequired(format!("Failed serializing license payload: {e}"))
    })?;
    let bytes = canonicalize_json(&val).map_err(|e| {
        GateError::LicenseRequired(format!("Failed canonicalizing license payload JSON: {e}"))
    })?;
    String::from_utf8(bytes)
        .map_err(|e| GateError::LicenseRequired(format!("Invalid UTF-8 in canonical payload: {e}")))
}

/// Mints a deterministic `GATE-PRO-V1.<payload_b64url>.<sig_b64url>` offline Ed25519 token.
pub fn mint_license(
    payload: &ProLicensePayload,
    keypair: &GateKeypair,
) -> Result<String, GateError> {
    let canonical_json = canonicalize_license_payload(payload)?;
    let mut signing_msg = Vec::with_capacity(LICENSE_SIGNING_DOMAIN.len() + canonical_json.len());
    signing_msg.extend_from_slice(LICENSE_SIGNING_DOMAIN);
    signing_msg.extend_from_slice(canonical_json.as_bytes());
    let sig_bytes = keypair.sign_bytes(&signing_msg);
    Ok(format!(
        "{}.{}.{}",
        LICENSE_TOKEN_PREFIX,
        base64url_encode(canonical_json.as_bytes()),
        base64url_encode(&sig_bytes)
    ))
}

/// Verifies a `GATE-PRO-V1` token offline against `pubkey_str` at timestamp `now_ms`.
pub fn verify_license(
    token: &str,
    pubkey_str: &str,
    now_ms: u64,
) -> Result<ProLicensePayload, GateError> {
    if now_ms == 0 || now_ms > MAX_SAFE_INTEGER {
        return Err(GateError::LicenseRequired(
            "System clock invalid (before UNIX_EPOCH or exceeds MAX_SAFE_INTEGER); failing closed"
                .into(),
        ));
    }

    let norm_pub = normalize_public_key(pubkey_str).map_err(|e| {
        GateError::LicenseRequired(format!("Invalid license authority public key: {e}"))
    })?;

    let trimmed = token.trim();
    if trimmed.len() > MAX_LICENSE_TOKEN_BYTES {
        return Err(GateError::LicenseRequired(format!(
            "License token byte length {} exceeds maximum allowed {} bytes",
            trimmed.len(),
            MAX_LICENSE_TOKEN_BYTES
        )));
    }
    let parts: Vec<&str> = trimmed.split('.').collect();
    if parts.len() != 3 {
        return Err(GateError::LicenseRequired(
            "License token must have 3 dot-separated segments".into(),
        ));
    }
    if parts[0] != LICENSE_TOKEN_PREFIX {
        return Err(GateError::LicenseRequired(format!(
            "Invalid license token prefix '{}' (expected '{LICENSE_TOKEN_PREFIX}')",
            parts[0]
        )));
    }

    let payload_bytes = base64url_decode(parts[1])?;
    let sig_bytes = base64url_decode(parts[2])?;
    if sig_bytes.len() != 64 {
        return Err(GateError::LicenseRequired(
            "Ed25519 license signature must decode to exactly 64 bytes".into(),
        ));
    }

    let payload_json = String::from_utf8(payload_bytes).map_err(|_| {
        GateError::LicenseRequired("License payload segment is not valid UTF-8".into())
    })?;

    let raw_val = parse_json_value_no_duplicate_keys(&payload_json).map_err(|e| {
        GateError::LicenseRequired(format!("License payload JSON invalid: {e}"))
    })?;
    let payload: ProLicensePayload = serde_json::from_value(raw_val).map_err(|e| {
        GateError::LicenseRequired(format!("License payload JSON invalid: {e}"))
    })?;
    let canonical = canonicalize_license_payload(&payload)?;
    if payload_json != canonical {
        return Err(GateError::LicenseRequired(
            "License payload JSON is not in canonical RFC 8785 form".into(),
        ));
    }

    let mut signing_msg = Vec::with_capacity(LICENSE_SIGNING_DOMAIN.len() + payload_json.len());
    signing_msg.extend_from_slice(LICENSE_SIGNING_DOMAIN);
    signing_msg.extend_from_slice(payload_json.as_bytes());
    let sig_hex = format!("ed25519:{}", hex::encode(&sig_bytes));
    verify_bytes(&norm_pub, &signing_msg, &sig_hex).map_err(|_| {
        GateError::LicenseRequired("Ed25519 license signature verification failed".into())
    })?;

    if payload.issued_at_ms > now_ms.saturating_add(MAX_LICENSE_CLOCK_SKEW_MS) {
        return Err(GateError::LicenseRequired(format!(
            "License '{}' is not yet valid (issued_at_ms={} > now_ms={} + skew)",
            payload.license_id, payload.issued_at_ms, now_ms
        )));
    }

    if let Some(exp) = payload.expires_at_ms {
        if now_ms > exp {
            return Err(GateError::LicenseRequired(format!(
                "License '{}' expired at {exp} ms (now={now_ms} ms)",
                payload.license_id
            )));
        }
    }

    Ok(payload)
}

/// Checks whether a verified license `tier` unlocks `pack_tier`.
/// `PackTier::Core` is ALWAYS unlocked with zero license required.
pub fn tier_allows_pack(tier: &str, pack: PackTier) -> bool {
    let unlocks_all_pro = tier == "pro_all" || tier == "team_org";
    match pack {
        PackTier::Core => true,
        PackTier::ProQuant => unlocks_all_pro || tier == "pro_quant",
        PackTier::ProGithub => unlocks_all_pro || tier == "pro_github",
        PackTier::ProCsv => unlocks_all_pro || tier == "pro_csv",
        PackTier::ProAll => unlocks_all_pro,
    }
}

/// Returns the list of pack tier slugs unlocked by an optional verified license tier.
pub fn unlocked_packs_for_tier(tier_opt: Option<&str>) -> Vec<String> {
    let mut packs = vec!["core".to_string()];
    if let Some(tier) = tier_opt {
        for cand in [PackTier::ProQuant, PackTier::ProGithub, PackTier::ProCsv] {
            if tier_allows_pack(tier, cand) {
                packs.push(cand.as_str().to_string());
            }
        }
    }
    packs
}

/// Evaluates an optional license token into a structured `LicenseStatusReport`.
pub fn evaluate_license_status(
    token_opt: Option<&str>,
    pubkey_str: &str,
    now_ms: u64,
) -> LicenseStatusReport {
    let norm_pub = normalize_public_key(pubkey_str).unwrap_or_else(|_| pubkey_str.to_string());
    let Some(token) = token_opt.map(str::trim).filter(|t| !t.is_empty()) else {
        return LicenseStatusReport {
            active: false,
            expired: false,
            public_key: norm_pub,
            payload: None,
            unlocked_packs: unlocked_packs_for_tier(None),
            error: None,
        };
    };

    match verify_license(token, pubkey_str, now_ms) {
        Ok(payload) => {
            let unlocked = unlocked_packs_for_tier(Some(&payload.tier));
            LicenseStatusReport {
                active: true,
                expired: false,
                public_key: norm_pub,
                payload: Some(payload),
                unlocked_packs: unlocked,
                error: None,
            }
        }
        Err(e) => {
            let msg = e.to_string();
            let expired = msg.contains("expired at");
            LicenseStatusReport {
                active: false,
                expired,
                public_key: norm_pub,
                payload: None,
                unlocked_packs: unlocked_packs_for_tier(None),
                error: Some(msg),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const GOLDEN_EMAIL: &str = "pro-buyer@axiom-gate.dev";
    const GOLDEN_ISSUED_AT_MS: u64 = 1_767_225_600_000;
    const GOLDEN_EXPECTED_PUBKEY: &str =
        "ed25519:2152f8d19b791d24453242e15f2eab6cb7cffa7b6a5ed30097960e069881db12";
    const GOLDEN_EXPECTED_EMAIL_HASH: &str =
        "blake3:cf8615e6c1f8eb2a13563c1d9e0b0c9cdd03a49ffe00432accc19958aa24a6f6";
    const GOLDEN_EXPECTED_TOKEN: &str = "GATE-PRO-V1.eyJleHBpcmVzX2F0X21zIjpudWxsLCJob2xkZXJfZW1haWxfaGFzaCI6ImJsYWtlMzpjZjg2MTVlNmMxZjhlYjJhMTM1NjNjMWQ5ZTBiMGM5Y2RkMDNhNDlmZmUwMDQzMmFjY2MxOTk1OGFhMjRhNmY2IiwiaXNzdWVkX2F0X21zIjoxNzY3MjI1NjAwMDAwLCJsaWNlbnNlX2lkIjoibGljX2dvbGRlbl92MV8wMDAxIiwidGllciI6InByb19hbGwiLCJ2ZXJzaW9uIjoxLCJ3aG9wX21lbWJlcnNoaXBfaWQiOiJtZW1fd2hvcF9nb2xkZW5fMDAwMSJ9.0c-tcIyCdDihTAdytoWGPqrUTyQIZz4hiVAGpGI06BQLud1qOPWX3s8nj3-qsZUrdmTranyAU1LkopPAoeuHAA";

    #[test]
    fn test_golden_cross_language_license_vector_matches_typescript_worker_byte_for_byte() {
        let kp = GateKeypair::from_seed([0x42u8; 32]);
        assert_eq!(kp.public_key_string(), GOLDEN_EXPECTED_PUBKEY);

        let email_hash = hash_holder_email("  PRO-Buyer@AXIOM-Gate.Dev ");
        assert_eq!(email_hash, GOLDEN_EXPECTED_EMAIL_HASH);
        assert_eq!(hash_holder_email(GOLDEN_EMAIL), GOLDEN_EXPECTED_EMAIL_HASH);

        let payload = ProLicensePayload {
            version: 1,
            license_id: "lic_golden_v1_0001".into(),
            tier: "pro_all".into(),
            holder_email_hash: email_hash,
            issued_at_ms: GOLDEN_ISSUED_AT_MS,
            expires_at_ms: None,
            whop_membership_id: "mem_whop_golden_0001".into(),
        };

        let token = mint_license(&payload, &kp).expect("mint golden license");
        assert_eq!(
            token, GOLDEN_EXPECTED_TOKEN,
            "Rust GATE-PRO-V1 token MUST match TypeScript Cloudflare Worker golden vector byte-for-byte"
        );
        assert!(!token.contains('='));
        assert!(!token.contains('+'));
        assert!(!token.contains('/'));

        let verified = verify_license(
            GOLDEN_EXPECTED_TOKEN,
            GOLDEN_EXPECTED_PUBKEY,
            GOLDEN_ISSUED_AT_MS + 60_000,
        )
        .expect("golden token must verify offline");
        assert_eq!(verified, payload);
        assert!(tier_allows_pack(&verified.tier, PackTier::Core));
        assert!(tier_allows_pack(&verified.tier, PackTier::ProQuant));
        assert!(tier_allows_pack(&verified.tier, PackTier::ProGithub));
        assert!(tier_allows_pack(&verified.tier, PackTier::ProCsv));
    }

    #[test]
    fn test_license_rejects_expiry_tamper_non_canonical_and_wrong_key() {
        let kp = GateKeypair::from_seed([0x42u8; 32]);
        let other = GateKeypair::from_seed([0x11u8; 32]);
        let payload = ProLicensePayload {
            version: 1,
            license_id: "lic_exp_001".into(),
            tier: "pro_quant".into(),
            holder_email_hash: hash_holder_email("quant@desk.io"),
            issued_at_ms: 1_700_000_000_000,
            expires_at_ms: Some(1_700_003_600_000),
            whop_membership_id: "mem_quant_001".into(),
        };
        let token = mint_license(&payload, &kp).unwrap();

        // Valid before expiry
        let ok = verify_license(&token, &kp.public_key_string(), 1_700_001_000_000).unwrap();
        assert!(tier_allows_pack(&ok.tier, PackTier::ProQuant));
        assert!(!tier_allows_pack(&ok.tier, PackTier::ProGithub));
        assert!(tier_allows_pack(&ok.tier, PackTier::Core));

        // Expired after expires_at_ms
        let exp_err =
            verify_license(&token, &kp.public_key_string(), 1_700_003_600_001).unwrap_err();
        assert_eq!(exp_err.diagnostic_code(), "E0734_GATE_LICENSE_REQUIRED");

        // Wrong public key
        assert!(verify_license(&token, &other.public_key_string(), 1_700_001_000_000).is_err());

        // 1-bit tamper in payload segment
        let parts: Vec<&str> = token.split('.').collect();
        let mut pbytes = base64url_decode(parts[1]).unwrap();
        let last_idx = pbytes.len() - 2;
        pbytes[last_idx] ^= 0x01;
        let tampered = format!("{}.{}.{}", parts[0], base64url_encode(&pbytes), parts[2]);
        assert!(verify_license(&tampered, &kp.public_key_string(), 1_700_001_000_000).is_err());

        // Non-canonical JSON (key order swapped)
        let non_canon_json = format!(
            r#"{{"version":1,"tier":"pro_quant","license_id":"lic_exp_001","holder_email_hash":"{}","issued_at_ms":1700000000000,"expires_at_ms":1700003600000,"whop_membership_id":"mem_quant_001"}}"#,
            payload.holder_email_hash
        );
        let non_canon_tok = format!(
            "GATE-PRO-V1.{}.{}",
            base64url_encode(non_canon_json.as_bytes()),
            parts[2]
        );
        let nc_err =
            verify_license(&non_canon_tok, &kp.public_key_string(), 1_700_001_000_000).unwrap_err();
        assert!(nc_err.to_string().contains("canonical"));
    }

    #[test]
    fn test_default_prod_license_pubkey_is_not_rfc8032_zero_or_demo_test_seed() {
        let zero_kp = GateKeypair::from_seed([0u8; 32]);
        let demo_kp = GateKeypair::from_seed([0x42u8; 32]);
        assert_ne!(
            DEFAULT_PRO_LICENSE_PUBKEY,
            zero_kp.public_key_string(),
            "DEFAULT_PRO_LICENSE_PUBKEY must NEVER be the RFC 8032 [0; 32] test key"
        );
        assert_ne!(
            DEFAULT_PRO_LICENSE_PUBKEY,
            demo_kp.public_key_string(),
            "DEFAULT_PRO_LICENSE_PUBKEY must NEVER be the [0x42; 32] golden demo test key"
        );
        let forged_payload = ProLicensePayload {
            version: 1,
            license_id: "lic_forged_zero_seed".into(),
            tier: "pro_all".into(),
            holder_email_hash: hash_holder_email("attacker@evil.io"),
            issued_at_ms: 1_767_225_600_000,
            expires_at_ms: None,
            whop_membership_id: "mem_forged".into(),
        };
        let forged_zero = mint_license(&forged_payload, &zero_kp).unwrap();
        assert!(
            verify_license(&forged_zero, DEFAULT_PRO_LICENSE_PUBKEY, 1_767_225_700_000).is_err(),
            "RFC 8032 zero-seed license MUST be rejected by DEFAULT_PRO_LICENSE_PUBKEY"
        );
        let forged_demo = mint_license(&forged_payload, &demo_kp).unwrap();
        assert!(
            verify_license(&forged_demo, DEFAULT_PRO_LICENSE_PUBKEY, 1_767_225_700_000).is_err(),
            "Golden demo-seed license MUST be rejected by DEFAULT_PRO_LICENSE_PUBKEY"
        );
    }

    #[test]
    fn test_team_org_tier_unlocks_all_pro_packs_and_respects_expiry() {
        let kp = GateKeypair::from_seed([0x42u8; 32]);
        let issued_at_ms = 1_767_225_600_000;
        let expires_at_ms = issued_at_ms + 365 * 24 * 60 * 60 * 1000;
        let payload = ProLicensePayload {
            version: 1,
            license_id: "lic_team_org_001".into(),
            tier: "team_org".into(),
            holder_email_hash: hash_holder_email("secops@acme.example"),
            issued_at_ms,
            expires_at_ms: Some(expires_at_ms),
            whop_membership_id: "mem_whop_team_001".into(),
        };

        let token = mint_license(&payload, &kp).expect("mint team_org license");
        let verified = verify_license(&token, &kp.public_key_string(), issued_at_ms + 60_000)
            .expect("team_org token must verify before expiry");
        assert_eq!(verified, payload);
        assert!(tier_allows_pack(&verified.tier, PackTier::Core));
        assert!(tier_allows_pack(&verified.tier, PackTier::ProQuant));
        assert!(tier_allows_pack(&verified.tier, PackTier::ProGithub));
        assert!(tier_allows_pack(&verified.tier, PackTier::ProCsv));
        assert!(tier_allows_pack(&verified.tier, PackTier::ProAll));
        assert_eq!(
            unlocked_packs_for_tier(Some(&verified.tier)),
            vec![
                "core".to_string(),
                "pro_quant".to_string(),
                "pro_github".to_string(),
                "pro_csv".to_string()
            ]
        );

        let active_report =
            evaluate_license_status(Some(&token), &kp.public_key_string(), expires_at_ms);
        assert!(active_report.active);
        assert!(!active_report.expired);
        assert_eq!(active_report.unlocked_packs.len(), 4);

        let exp_err = verify_license(&token, &kp.public_key_string(), expires_at_ms + 1)
            .expect_err("team_org token must fail closed after expires_at_ms");
        assert_eq!(exp_err.diagnostic_code(), "E0734_GATE_LICENSE_REQUIRED");

        let expired_report =
            evaluate_license_status(Some(&token), &kp.public_key_string(), expires_at_ms + 1);
        assert!(!expired_report.active);
        assert!(expired_report.expired);
        assert_eq!(expired_report.unlocked_packs, vec!["core".to_string()]);
    }

    #[test]
    fn test_license_enforces_token_cap_clock_epoch_future_skew_and_safe_int_bounds() {
        let kp = GateKeypair::from_seed([0x33u8; 32]);
        let pub_s = kp.public_key_string();

        // Oversized token > 8 KiB rejected before decode
        let huge = format!("GATE-PRO-V1.{}.{}", "A".repeat(MAX_LICENSE_TOKEN_BYTES), "B".repeat(86));
        assert!(verify_license(&huge, &pub_s, 1_767_225_700_000).is_err());

        // Clock before UNIX_EPOCH (now_ms == 0) fails closed
        assert!(verify_license(GOLDEN_EXPECTED_TOKEN, GOLDEN_EXPECTED_PUBKEY, 0).is_err());

        // Future-dated issued_at_ms > now_ms + 300_000 rejected
        let future_payload = ProLicensePayload {
            version: 1,
            license_id: "lic_future".into(),
            tier: "pro_all".into(),
            holder_email_hash: hash_holder_email("future@example.com"),
            issued_at_ms: 1_767_225_600_000,
            expires_at_ms: None,
            whop_membership_id: "mem_future".into(),
        };
        let future_tok = mint_license(&future_payload, &kp).unwrap();
        assert!(verify_license(&future_tok, &pub_s, 1_767_225_600_000 - 300_001).is_err());
        assert!(verify_license(&future_tok, &pub_s, 1_767_225_600_000 - 300_000).is_ok());

        // expires_at_ms <= issued_at_ms rejected
        let bad_window = ProLicensePayload {
            version: 1,
            license_id: "lic_bad_win".into(),
            tier: "pro_all".into(),
            holder_email_hash: hash_holder_email("win@example.com"),
            issued_at_ms: 1_767_225_600_000,
            expires_at_ms: Some(1_767_225_600_000),
            whop_membership_id: "mem_bad_win".into(),
        };
        assert!(mint_license(&bad_window, &kp).is_err());

        // expires_at_ms > MAX_SAFE_INTEGER rejected
        let overflow_exp = ProLicensePayload {
            version: 1,
            license_id: "lic_over".into(),
            tier: "pro_all".into(),
            holder_email_hash: hash_holder_email("over@example.com"),
            issued_at_ms: 1_767_225_600_000,
            expires_at_ms: Some(MAX_SAFE_INTEGER + 1),
            whop_membership_id: "mem_over".into(),
        };
        assert!(mint_license(&overflow_exp, &kp).is_err());
    }
}
