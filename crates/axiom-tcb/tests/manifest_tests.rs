use axiom_tcb::manifest::canonical::canonicalize_json;
use axiom_tcb::manifest::crypto::verify_manifest_signature;
use axiom_tcb::{check_capabilities_and_gas, TcbError};
use ed25519_dalek::{Signer, SigningKey};

#[test]
fn test_canonicalize_rfc8785() {
    let json_val: serde_json::Value = serde_json::json!({
        "z": 1,
        "a": "hello",
        "nested": {
            "b": true,
            "a": null
        }
    });
    let bytes = canonicalize_json(&json_val).unwrap();
    let s = String::from_utf8(bytes).unwrap();
    // Keys must be sorted alphabetically: a, nested (with a, b), z
    assert_eq!(s, r#"{"a":"hello","nested":{"a":null,"b":true},"z":1}"#);
}

#[test]
fn test_valid_manifest_ed25519_verification() {
    let signing_key = SigningKey::from_bytes(&[42u8; 32]);
    let verifying_key = signing_key.verifying_key();

    let pk_hex = format!("ed25519:{}", hex::encode(verifying_key.as_bytes()));

    let unsigned_manifest = serde_json::json!({
        "@context": "https://axiom-lang.org/spec/v0.1/trust.jsonld",
        "manifest_id": "test_manifest_001",
        "trust_tier": 2,
        "max_gas_limit": 500000,
        "allowed_capabilities": ["io", "net"],
        "tcb_checker_version": "0.1.0",
        "author_public_key": pk_hex,
        "module_hash": "blake3:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef",
        "resource_bounds": {
            "max_memory_bytes": 1048576,
            "max_stack_depth": 64,
            "wall_clock_timeout_ms": 1000
        }
    });

    let canonical_bytes = canonicalize_json(&unsigned_manifest).unwrap();
    let signature = signing_key.sign(&canonical_bytes);
    let sig_hex = format!("ed25519:{}", hex::encode(signature.to_bytes()));

    let mut full_manifest = unsigned_manifest.clone();
    full_manifest
        .as_object_mut()
        .unwrap()
        .insert("signature".into(), serde_json::Value::String(sig_hex));

    let manifest_str = serde_json::to_string_pretty(&full_manifest).unwrap();

    // 1. Valid signature verifies cleanly
    let verified = verify_manifest_signature(&manifest_str).unwrap();
    assert_eq!(verified.manifest_id, "test_manifest_001");
    assert_eq!(verified.trust_tier, 2);

    // 2. Tampered gas in manifest is rejected
    let mut tampered = full_manifest.clone();
    tampered["max_gas_limit"] = serde_json::json!(99999999);
    let tampered_str = serde_json::to_string(&tampered).unwrap();
    let err = verify_manifest_signature(&tampered_str).unwrap_err();
    assert_eq!(err, TcbError::SignatureVerificationFailed);

    // 3. Capability escalation check
    assert!(check_capabilities_and_gas(1000, &["io".into()], &verified).is_ok());
    let cap_err =
        check_capabilities_and_gas(1000, &["unauthorized_fs".into()], &verified).unwrap_err();
    match cap_err {
        TcbError::CapabilityEscalation { unauthorized } => {
            assert_eq!(unauthorized, "unauthorized_fs");
        }
        _ => panic!("Expected CapabilityEscalation"),
    }

    // 4. Gas limit exceeded check
    let gas_err = check_capabilities_and_gas(900000, &["io".into()], &verified).unwrap_err();
    match gas_err {
        TcbError::GasLimitExceeded { claimed, limit } => {
            assert_eq!(claimed, 900000);
            assert_eq!(limit, 500000);
        }
        _ => panic!("Expected GasLimitExceeded"),
    }
}
