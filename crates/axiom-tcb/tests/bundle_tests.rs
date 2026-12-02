use axiom_tcb::manifest::canonical::canonicalize_json;
use axiom_tcb::{verify_bundle, CertificateBundle, HumanTrustManifest, WireModuleSummary};
use ed25519_dalek::{Signer, SigningKey};
use std::time::Instant;

#[test]
fn test_bundle_verification_latency_sla() {
    let signing_key = SigningKey::from_bytes(&[99u8; 32]);
    let verifying_key = signing_key.verifying_key();

    let pk_hex = format!("ed25519:{}", hex::encode(verifying_key.as_bytes()));

    let unsigned_manifest = serde_json::json!({
        "@context": "https://axiom-lang.org/spec/v0.1/trust.jsonld",
        "manifest_id": "bundle_manifest_001",
        "trust_tier": 1,
        "max_gas_limit": 1000000,
        "allowed_capabilities": ["io"],
        "tcb_checker_version": "0.1.0",
        "author_public_key": pk_hex,
        "module_hash": "blake3:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
    });

    let canonical_bytes = canonicalize_json(&unsigned_manifest).unwrap();
    let signature = signing_key.sign(&canonical_bytes);
    let sig_hex = format!("ed25519:{}", hex::encode(signature.to_bytes()));

    let mut full_manifest = unsigned_manifest.clone();
    full_manifest
        .as_object_mut()
        .unwrap()
        .insert("signature".into(), serde_json::Value::String(sig_hex));

    let manifest: HumanTrustManifest = serde_json::from_value(full_manifest).unwrap();

    let bundle = CertificateBundle {
        wire_module: WireModuleSummary {
            module_hash: "blake3:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef".into(),
            module_bytes_hex: None,
            observed_effects: vec!["pure".into(), "io".into()],
            claimed_gas: 42000,
        },
        manifest,
        proof: None,
        proofs: vec![],
    };

    let bundle_str = serde_json::to_string(&bundle).unwrap();

    // Warm up
    let _ = verify_bundle(&bundle_str).unwrap();

    // Measure latency over 50 iterations
    let start = Instant::now();
    let iters = 50;
    for _ in 0..iters {
        let res = verify_bundle(&bundle_str).unwrap();
        assert_eq!(res.status, "VERIFIED");
    }
    let elapsed = start.elapsed();
    let per_verification = elapsed / iters;
    println!("Average certificate bundle verification latency: {per_verification:?}");

    assert!(
        per_verification.as_micros() < 1500,
        "Bundle verification latency ({per_verification:?}) MUST be strictly < 1.5 ms!"
    );
}
