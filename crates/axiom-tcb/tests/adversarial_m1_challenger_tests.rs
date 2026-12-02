#![forbid(unsafe_code)]

//! Milestone 1 Adversarial Challenger Test Suite: REV-TCB-004
//! Empirical verification of capability containment, exact region allocation parsing,
//! and rejection of malformed or unauthorized alloc variants.

use axiom_tcb::capability::check_capabilities_and_gas;
use axiom_tcb::manifest::canonical::canonicalize_json;
use axiom_tcb::{
    verify_bundle, CertificateBundle, HumanTrustManifest, TcbError, WireModuleSummary,
};
use ed25519_dalek::{Signer, SigningKey};

fn create_test_keypair() -> (SigningKey, String) {
    let signing_key = SigningKey::from_bytes(&[77u8; 32]);
    let pk_hex = format!("ed25519:{}", hex::encode(signing_key.verifying_key().as_bytes()));
    (signing_key, pk_hex)
}

fn create_test_manifest(
    signing_key: &SigningKey,
    pk_hex: &str,
    module_hash: &str,
    allowed_caps: Vec<String>,
) -> HumanTrustManifest {
    let mut manifest = HumanTrustManifest {
        context: "https://axiom-lang.org/spec/v0.1/trust.jsonld".into(),
        manifest_id: "m1_challenger_manifest".into(),
        module_hash: module_hash.into(),
        trust_tier: 1,
        max_gas_limit: 100_000,
        allowed_capabilities: allowed_caps,
        tcb_checker_version: "0.1.0".into(),
        author_public_key: pk_hex.into(),
        resource_bounds: None,
        formal_invariants: vec![],
        signature: String::new(),
    };

    let mut manifest_val = serde_json::to_value(&manifest).unwrap();
    manifest_val.as_object_mut().unwrap().remove("signature");
    let canonical_bytes = canonicalize_json(&manifest_val).unwrap();
    let sig = signing_key.sign(&canonical_bytes);
    manifest.signature = format!("ed25519:{}", hex::encode(sig.to_bytes()));
    manifest
}

#[test]
fn test_m1_challenger_rev_tcb_004_non_conforming_alloc_matrix() {
    let (signing_key, pk_hex) = create_test_keypair();
    let manifest = create_test_manifest(&signing_key, &pk_hex, "mod_hash", vec![]);

    // Exhaustive matrix of non-conforming alloc variations that MUST be rejected
    // when ambient capabilities are empty per REV-TCB-004 specification.
    let non_conforming = [
        "alloc_x",
        "allocate",
        "alloc<",
        "alloc>",
        "alloc<r1",
        "alloc<r1>x",
        "xalloc<r1>",
        "allocate_dma",
        "alloc_network",
        "alloc_shm",
        "alloc_r1",
        "alloc_heap",
        "allocator",
        "alloc<r1 ",
        "alloc r1",
        "alloc[r1]",
        "alloc{r1}",
        "alloc::r1",
        "alloc:r1",
        "ALLOC",
        "Alloc",
    ];

    for bad_eff in non_conforming {
        let res = check_capabilities_and_gas(1000, &[bad_eff.to_string()], &manifest);
        assert!(
            res.is_err(),
            "Non-conforming effect '{bad_eff}' MUST be rejected under empty capabilities"
        );
        match res.unwrap_err() {
            TcbError::CapabilityEscalation { unauthorized } => {
                assert_eq!(unauthorized, bad_eff);
            }
            other => panic!("Expected CapabilityEscalation for '{bad_eff}', got {other:?}"),
        }
    }
}

#[test]
fn test_m1_challenger_rev_tcb_004_adversarial_delimiter_observation() {
    let (signing_key, pk_hex) = create_test_keypair();
    let manifest = create_test_manifest(&signing_key, &pk_hex, "mod_hash", vec![]);

    // SWM-052 remediation: empty or multi-bracket region delimiters MUST be rejected!
    for bad_delim in ["alloc<>", "alloc<r1><r2>", "alloc<r1><net>", "alloc<r1/net>"] {
        let res = check_capabilities_and_gas(1000, &[bad_delim.to_string()], &manifest);
        assert!(
            matches!(res, Err(TcbError::CapabilityEscalation { ref unauthorized }) if unauthorized == bad_delim),
            "Malformed alloc delimiter '{bad_delim}' MUST be rejected, got {res:?}"
        );
    }
}

#[test]
fn test_m1_challenger_rev_tcb_004_valid_exempt_effects_matrix() {
    let (signing_key, pk_hex) = create_test_keypair();
    // Empty allowed capabilities: all exempt effects must pass without requiring ambient caps
    let manifest = create_test_manifest(&signing_key, &pk_hex, "mod_hash", vec![]);

    let valid_exempt = [
        "pure",
        "alloc",
        "alloc<r1>",
        "alloc<r2>",
        "alloc<heap>",
        "alloc<region_linear_01>",
        "alloc<r_scope_42>",
        "fail",
    ];

    for good_eff in valid_exempt {
        let res = check_capabilities_and_gas(1000, &[good_eff.to_string()], &manifest);
        assert!(
            res.is_ok(),
            "Valid exempt effect '{good_eff}' MUST be accepted without ambient capabilities, got {res:?}"
        );
    }

    // Verify all combined together in a single observed_effects vector
    let all_exempt: Vec<String> = valid_exempt.iter().map(|s| s.to_string()).collect();
    let res_all = check_capabilities_and_gas(1000, &all_exempt, &manifest);
    assert!(
        res_all.is_ok(),
        "All valid exempt effects combined MUST pass, got {res_all:?}"
    );
}

#[test]
fn test_m1_challenger_rev_tcb_004_non_exempt_effects_with_authorization() {
    let (signing_key, pk_hex) = create_test_keypair();

    // If an effect like "allocate_dma" or "alloc_network" IS explicitly authorized in the manifest,
    // it should be accepted.
    let authorized_caps = vec![
        "allocate_dma".to_string(),
        "alloc_network".to_string(),
        "io.net".to_string(),
    ];
    let manifest = create_test_manifest(&signing_key, &pk_hex, "mod_hash", authorized_caps);

    let observed = vec![
        "pure".to_string(),
        "alloc<r1>".to_string(),
        "allocate_dma".to_string(),
        "alloc_network".to_string(),
    ];

    let res = check_capabilities_and_gas(5000, &observed, &manifest);
    assert!(
        res.is_ok(),
        "Explicitly authorized custom capabilities MUST succeed, got {res:?}"
    );

    // But unauthorized ones still fail:
    let observed_unauth = vec!["alloc_shm".to_string()];
    let res_unauth = check_capabilities_and_gas(5000, &observed_unauth, &manifest);
    assert!(res_unauth.is_err());
    match res_unauth.unwrap_err() {
        TcbError::CapabilityEscalation { unauthorized } => {
            assert_eq!(unauthorized, "alloc_shm");
        }
        other => panic!("Expected CapabilityEscalation, got {other:?}"),
    }
}

#[test]
fn test_m1_challenger_rev_tcb_004_end_to_end_bundle_verification() {
    let (signing_key, pk_hex) = create_test_keypair();
    let mod_hash = "blake3:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";
    let manifest = create_test_manifest(&signing_key, &pk_hex, mod_hash, vec![]);

    let test_cases = [
        ("alloc_x", false),
        ("allocate", false),
        ("alloc<", false),
        ("alloc>", false),
        ("alloc<r1", false),
        ("pure", true),
        ("alloc", true),
        ("alloc<r1>", true),
        ("fail", true),
    ];

    for (eff, should_pass) in test_cases {
        let bundle = CertificateBundle {
            manifest: manifest.clone(),
            wire_module: WireModuleSummary {
                module_hash: mod_hash.into(),
                module_bytes_hex: None,
                claimed_gas: 1000,
                observed_effects: vec![eff.into()],
            },
            proof: None,
            proofs: vec![],
        };

        let bundle_json = serde_json::to_string(&bundle).unwrap();
        let res = verify_bundle(&bundle_json);

        if should_pass {
            assert!(
                res.is_ok(),
                "Expected bundle with exempt effect '{eff}' to pass, got {res:?}"
            );
            assert_eq!(res.unwrap().status, "VERIFIED");
        } else {
            assert!(
                res.is_err(),
                "Expected bundle with non-conforming effect '{eff}' to be rejected"
            );
            match res.unwrap_err() {
                TcbError::CapabilityEscalation { unauthorized } => {
                    assert_eq!(unauthorized, eff);
                }
                other => panic!("Expected CapabilityEscalation for '{eff}', got {other:?}"),
            }
        }
    }
}
