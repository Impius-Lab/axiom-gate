use axiom_tcb::lf::syntax::{Term, Type};
use axiom_tcb::manifest::canonical::canonicalize_json;
use axiom_tcb::{
    check_type, compute_triple_commitment, create_default_axiom_signature, synthesize_type,
    verify_bundle, CertificateBundle, HumanTrustManifest, ProofCertificate, TcbError,
    WireModuleSummary,
};
use ed25519_dalek::{Signer, SigningKey};
use std::time::Instant;

fn create_test_keypair() -> (SigningKey, String) {
    let signing_key = SigningKey::from_bytes(&[42u8; 32]);
    let verifying_key = signing_key.verifying_key();
    let pk_hex = format!("ed25519:{}", hex::encode(verifying_key.as_bytes()));
    (signing_key, pk_hex)
}

#[allow(clippy::too_many_arguments)]
fn create_signed_bundle(
    signing_key: &SigningKey,
    pk_hex: &str,
    tier: u8,
    claimed_gas: u64,
    max_gas: u64,
    observed_effects: Vec<String>,
    allowed_caps: Vec<String>,
    proof: Option<ProofCertificate>,
) -> CertificateBundle {
    let payload = b"adversarial_challenge_payload";
    let mod_hash = format!("blake3:{}", blake3::hash(payload).to_hex());
    let mut formal_invariants = Vec::new();
    if let Some(ref p) = proof {
        let th = compute_triple_commitment(&p.precondition, &p.program_term, &p.postcondition)
            .unwrap();
        formal_invariants.push(serde_json::json!({
            "function_name": p.target_function,
            "precondition": "true",
            "postcondition": "true",
            "required_tier": tier,
            "triple_hash": th,
        }));
    }

    let mut manifest_val = serde_json::json!({
        "@context": "https://axiom-lang.org/spec/v0.1/trust.jsonld",
        "manifest_id": "adversarial_manifest_001",
        "module_hash": mod_hash,
        "trust_tier": tier,
        "max_gas_limit": max_gas,
        "allowed_capabilities": allowed_caps,
        "tcb_checker_version": "0.1.0",
        "author_public_key": pk_hex
    });

    if !formal_invariants.is_empty() {
        manifest_val.as_object_mut().unwrap().insert(
            "formal_invariants".into(),
            serde_json::Value::Array(formal_invariants),
        );
    }

    let unsigned_manifest = manifest_val;

    let canonical_bytes = canonicalize_json(&unsigned_manifest).unwrap();
    let signature = signing_key.sign(&canonical_bytes);
    let sig_hex = format!("ed25519:{}", hex::encode(signature.to_bytes()));

    let mut full_manifest = unsigned_manifest.clone();
    full_manifest
        .as_object_mut()
        .unwrap()
        .insert("signature".into(), serde_json::Value::String(sig_hex));

    let manifest: HumanTrustManifest = serde_json::from_value(full_manifest).unwrap();

    CertificateBundle {
        wire_module: WireModuleSummary {
            module_hash: mod_hash,
            module_bytes_hex: Some(hex::encode(payload)),
            observed_effects,
            claimed_gas,
        },
        manifest,
        proof,
        proofs: vec![],
    }
}

// ============================================================================
// 1. LATENCY BENCHMARK: Verification Latency < 1.5 ms
// ============================================================================

#[test]
fn test_bundle_verification_latency_rigorous_benchmark() {
    let (signing_key, pk_hex) = create_test_keypair();

    // Benchmark Tier 1 Bundle Verification
    let bundle_t1 = create_signed_bundle(
        &signing_key,
        &pk_hex,
        1,
        25_000,
        1_000_000,
        vec!["pure".into(), "io".into()],
        vec!["io".into()],
        None,
    );
    let bundle_t1_str = serde_json::to_string(&bundle_t1).unwrap();

    // Warm-up
    for _ in 0..10 {
        let _ = verify_bundle(&bundle_t1_str).unwrap();
    }

    let iterations = 200;
    let mut latencies_micros = Vec::with_capacity(iterations);

    for _ in 0..iterations {
        let t0 = Instant::now();
        let report = verify_bundle(&bundle_t1_str).unwrap();
        let elapsed = t0.elapsed();
        assert_eq!(report.status, "VERIFIED");
        latencies_micros.push(elapsed.as_micros());
    }

    let sum: u128 = latencies_micros.iter().sum();
    let mean_micros = (sum as f64) / (iterations as f64);
    let max_micros = *latencies_micros.iter().max().unwrap();
    let min_micros = *latencies_micros.iter().min().unwrap();

    println!(
        "[LATENCY AUDIT Tier 1] N={iterations}, Mean={mean_micros:.2} µs, Min={min_micros} µs, Max={max_micros} µs (SLA < 1500 µs)"
    );

    assert!(
        mean_micros < 1500.0,
        "Mean latency {mean_micros} µs exceeds 1.5 ms SLA!"
    );
    assert!(
        max_micros < 1500,
        "Max latency {max_micros} µs exceeds 1.5 ms SLA!"
    );
}

// ============================================================================
// 2. TAMPER RESISTANCE: Mutating manifest fields and signature
// ============================================================================

#[test]
fn test_tamper_resistance_author_public_key_mutations() {
    let (signing_key, pk_hex) = create_test_keypair();
    let bundle = create_signed_bundle(
        &signing_key,
        &pk_hex,
        1,
        10_000,
        1_000_000,
        vec!["pure".into()],
        vec![],
        None,
    );
    let bundle_val = serde_json::to_value(&bundle).unwrap();

    // Case 2a: Corrupt 1 byte in author_public_key hex
    {
        let mut corrupted = bundle_val.clone();
        let pk = corrupted["manifest"]["author_public_key"]
            .as_str()
            .unwrap();
        // Flip first char after prefix
        let prefix = "ed25519:";
        let hex_part = &pk[prefix.len()..];
        let flipped_char = if hex_part.starts_with('a') { 'b' } else { 'a' };
        let mutated_pk = format!("{prefix}{flipped_char}{}", &hex_part[1..]);
        corrupted["manifest"]["author_public_key"] = serde_json::Value::String(mutated_pk);

        let res = verify_bundle(&serde_json::to_string(&corrupted).unwrap());
        assert!(
            res.is_err(),
            "Mutated public key must be rejected! Result: {res:?}"
        );
        match res.unwrap_err() {
            TcbError::SignatureVerificationFailed | TcbError::InvalidPublicKeyBytes => {}
            other => panic!("Unexpected error on mutated public key: {other:?}"),
        }
    }

    // Case 2b: Wrong prefix in author_public_key (e.g. rsa:)
    {
        let mut corrupted = bundle_val.clone();
        corrupted["manifest"]["author_public_key"] =
            serde_json::Value::String("rsa:0123456789abcdef".into());
        let res = verify_bundle(&serde_json::to_string(&corrupted).unwrap());
        assert_eq!(res.unwrap_err(), TcbError::InvalidPublicKeyPrefix);
    }

    // Case 2c: Truncated public key hex
    {
        let mut corrupted = bundle_val.clone();
        corrupted["manifest"]["author_public_key"] =
            serde_json::Value::String("ed25519:abcdef".into());
        let res = verify_bundle(&serde_json::to_string(&corrupted).unwrap());
        assert_eq!(res.unwrap_err(), TcbError::InvalidPublicKeyFormat);
    }

    // Case 2d: Non-hex characters in public key
    {
        let mut corrupted = bundle_val.clone();
        corrupted["manifest"]["author_public_key"] = serde_json::Value::String(
            "ed25519:ZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZZ".to_string(),
        );
        let res = verify_bundle(&serde_json::to_string(&corrupted).unwrap());
        assert_eq!(res.unwrap_err(), TcbError::InvalidHexCharacter);
    }

    // Case 2e: Missing public key
    {
        // Tested via verify_bundle: serde rejects missing field during bundle parse
        let mut corrupted = bundle_val.clone();
        corrupted["manifest"]
            .as_object_mut()
            .unwrap()
            .remove("author_public_key");
        let res_bundle = verify_bundle(&serde_json::to_string(&corrupted).unwrap());
        assert!(matches!(res_bundle.unwrap_err(), TcbError::BundleParseError(_)));

        let manifest_val = corrupted["manifest"].clone();
        let res_manifest = axiom_tcb::manifest::crypto::verify_manifest_signature(
            &serde_json::to_string(&manifest_val).unwrap(),
        );
        assert_eq!(res_manifest.unwrap_err(), TcbError::MissingPublicKey);
    }
}

#[test]
fn test_tamper_resistance_signature_bytes_mutations() {
    let (signing_key, pk_hex) = create_test_keypair();
    let bundle = create_signed_bundle(
        &signing_key,
        &pk_hex,
        1,
        10_000,
        1_000_000,
        vec!["pure".into()],
        vec![],
        None,
    );
    let bundle_val = serde_json::to_value(&bundle).unwrap();

    // Case 3a: Flip 1 byte in signature hex
    {
        let mut corrupted = bundle_val.clone();
        let sig = corrupted["manifest"]["signature"].as_str().unwrap();
        let prefix = "ed25519:";
        let hex_part = &sig[prefix.len()..];
        let flipped = if hex_part.starts_with('0') { '1' } else { '0' };
        let mutated_sig = format!("{prefix}{flipped}{}", &hex_part[1..]);
        corrupted["manifest"]["signature"] = serde_json::Value::String(mutated_sig);

        let res = verify_bundle(&serde_json::to_string(&corrupted).unwrap());
        assert_eq!(res.unwrap_err(), TcbError::SignatureVerificationFailed);
    }

    // Case 3b: Invalid signature prefix (e.g. secp256k1:)
    {
        let mut corrupted = bundle_val.clone();
        corrupted["manifest"]["signature"] =
            serde_json::Value::String("secp256k1:0123456789".into());
        let res = verify_bundle(&serde_json::to_string(&corrupted).unwrap());
        assert_eq!(res.unwrap_err(), TcbError::InvalidSignaturePrefix);
    }

    // Case 3c: Truncated signature hex
    {
        let mut corrupted = bundle_val.clone();
        corrupted["manifest"]["signature"] = serde_json::Value::String("ed25519:abcdef123".into());
        let res = verify_bundle(&serde_json::to_string(&corrupted).unwrap());
        assert_eq!(res.unwrap_err(), TcbError::InvalidSignatureFormat);
    }

    // Case 3d: Non-hex character in signature
    {
        let mut corrupted = bundle_val.clone();
        let invalid_128 = "G".repeat(128);
        corrupted["manifest"]["signature"] =
            serde_json::Value::String(format!("ed25519:{invalid_128}"));
        let res = verify_bundle(&serde_json::to_string(&corrupted).unwrap());
        assert_eq!(res.unwrap_err(), TcbError::InvalidHexCharacter);
    }

    // Case 3e: Missing signature
    {
        // Tested via verify_bundle: rejects missing field during bundle parse
        let mut corrupted = bundle_val.clone();
        corrupted["manifest"]
            .as_object_mut()
            .unwrap()
            .remove("signature");
        let res_bundle = verify_bundle(&serde_json::to_string(&corrupted).unwrap());
        assert!(matches!(res_bundle.unwrap_err(), TcbError::BundleParseError(_)));

        // Tested via verify_manifest_signature directly: returns MissingSignature
        let manifest_val = corrupted["manifest"].clone();
        let res_manifest = axiom_tcb::manifest::crypto::verify_manifest_signature(
            &serde_json::to_string(&manifest_val).unwrap(),
        );
        assert_eq!(res_manifest.unwrap_err(), TcbError::MissingSignature);
    }
}

#[test]
fn test_tamper_resistance_manifest_fields_mutation() {
    let (signing_key, pk_hex) = create_test_keypair();
    let bundle = create_signed_bundle(
        &signing_key,
        &pk_hex,
        1,
        10_000,
        1_000_000,
        vec!["pure".into()],
        vec!["io".into()],
        None,
    );
    let bundle_val = serde_json::to_value(&bundle).unwrap();

    // Case 4a: Mutate trust_tier from 1 to 2 without re-signing
    {
        let mut corrupted = bundle_val.clone();
        corrupted["manifest"]["trust_tier"] = serde_json::json!(2);
        let res = verify_bundle(&serde_json::to_string(&corrupted).unwrap());
        assert_eq!(res.unwrap_err(), TcbError::SignatureVerificationFailed);
    }

    // Case 4b: Mutate max_gas_limit from 1_000_000 to 2_000_000
    {
        let mut corrupted = bundle_val.clone();
        corrupted["manifest"]["max_gas_limit"] = serde_json::json!(2_000_000);
        let res = verify_bundle(&serde_json::to_string(&corrupted).unwrap());
        assert_eq!(res.unwrap_err(), TcbError::SignatureVerificationFailed);
    }

    // Case 4c: Mutate allowed_capabilities by injecting "net"
    {
        let mut corrupted = bundle_val.clone();
        corrupted["manifest"]["allowed_capabilities"] = serde_json::json!(["io", "net"]);
        let res = verify_bundle(&serde_json::to_string(&corrupted).unwrap());
        assert_eq!(res.unwrap_err(), TcbError::SignatureVerificationFailed);
    }

    // Case 4d: Mutate @context URI
    {
        let mut corrupted = bundle_val.clone();
        corrupted["manifest"]["@context"] =
            serde_json::json!("http://evil.com/spec/trust.jsonld");
        let res = verify_bundle(&serde_json::to_string(&corrupted).unwrap());
        assert_eq!(res.unwrap_err(), TcbError::SignatureVerificationFailed);
    }

    // Case 4e: Valid signature over illegal trust_tier (e.g. tier 4)
    {
        let signed_illegal_tier = create_signed_bundle(
            &signing_key,
            &pk_hex,
            4, // Invalid tier > 3
            10_000,
            1_000_000,
            vec!["pure".into()],
            vec![],
            None,
        );
        let res = verify_bundle(&serde_json::to_string(&signed_illegal_tier).unwrap());
        assert_eq!(res.unwrap_err(), TcbError::InvalidTrustTier(4));
    }

    // Case 4f: Valid signature over illegal context URI
    {
        let unsigned = serde_json::json!({
            "@context": "https://invalid-uri.org/context.jsonld",
            "manifest_id": "m_invalid_ctx",
            "module_hash": "blake3:00",
            "trust_tier": 1,
            "max_gas_limit": 10000,
            "allowed_capabilities": [],
            "tcb_checker_version": "0.1.0",
            "author_public_key": pk_hex
        });
        let c_bytes = canonicalize_json(&unsigned).unwrap();
        let sig = signing_key.sign(&c_bytes);
        let mut full = unsigned.clone();
        full.as_object_mut().unwrap().insert(
            "signature".into(),
            serde_json::Value::String(format!("ed25519:{}", hex::encode(sig.to_bytes()))),
        );
        let manifest: HumanTrustManifest = serde_json::from_value(full).unwrap();
        let bundle_inv_ctx = CertificateBundle {
            wire_module: WireModuleSummary {
                module_hash: "blake3:00".into(),
                module_bytes_hex: None,
                observed_effects: vec!["pure".into()],
                claimed_gas: 100,
            },
            manifest,
            proof: None,
            proofs: vec![],
        };
        let res = verify_bundle(&serde_json::to_string(&bundle_inv_ctx).unwrap());
        assert_eq!(
            res.unwrap_err(),
            TcbError::InvalidContextUri("https://invalid-uri.org/context.jsonld".into())
        );
    }
}

// ============================================================================
// 3. CAPABILITY ESCALATION & GAS LIMIT ENFORCEMENT
// ============================================================================

#[test]
fn test_capability_escalation_immediate_rejection() {
    let (signing_key, pk_hex) = create_test_keypair();

    // Manifest allows ONLY "io"
    let bundle = create_signed_bundle(
        &signing_key,
        &pk_hex,
        1,
        10_000,
        50_000,
        vec!["pure".into(), "io".into(), "net".into()], // "net" is unauthorized!
        vec!["io".into()],
        None,
    );

    let res = verify_bundle(&serde_json::to_string(&bundle).unwrap());
    assert_eq!(
        res.unwrap_err(),
        TcbError::CapabilityEscalation {
            unauthorized: "net".into()
        }
    );
}

#[test]
fn test_capability_case_sensitivity_and_unauthorized_variants() {
    let (signing_key, pk_hex) = create_test_keypair();

    // "IO" != "io" -> MUST reject
    let bundle = create_signed_bundle(
        &signing_key,
        &pk_hex,
        1,
        10_000,
        50_000,
        vec!["IO".into()],
        vec!["io".into()],
        None,
    );
    let res = verify_bundle(&serde_json::to_string(&bundle).unwrap());
    assert_eq!(
        res.unwrap_err(),
        TcbError::CapabilityEscalation {
            unauthorized: "IO".into()
        }
    );
}

#[test]
fn test_gas_limit_exceeded_rejection() {
    let (signing_key, pk_hex) = create_test_keypair();

    // Claimed gas = 50_001 > limit 50_000
    let bundle = create_signed_bundle(
        &signing_key,
        &pk_hex,
        1,
        50_001,
        50_000,
        vec!["pure".into()],
        vec![],
        None,
    );

    let res = verify_bundle(&serde_json::to_string(&bundle).unwrap());
    assert_eq!(
        res.unwrap_err(),
        TcbError::GasLimitExceeded {
            claimed: 50_001,
            limit: 50_000
        }
    );
}

#[test]
fn test_exempt_effects_bypass_ambient_capability_check() {
    let (signing_key, pk_hex) = create_test_keypair();

    // "pure", "alloc", "alloc<r1>", "fail" are exempt and should succeed even with empty allowed_capabilities
    let bundle = create_signed_bundle(
        &signing_key,
        &pk_hex,
        1,
        1000,
        50_000,
        vec!["pure".into(), "alloc".into(), "alloc<r1>".into(), "fail".into()],
        vec![],
        None,
    );

    let res = verify_bundle(&serde_json::to_string(&bundle).unwrap());
    assert!(res.is_ok());
    assert_eq!(res.unwrap().status, "VERIFIED");
}

#[test]
fn test_rev_tcb_004_overmatching_alloc_prefix_rejected() {
    let (signing_key, pk_hex) = create_test_keypair();

    let invalid_allocs = [
        "alloc_r1",
        "alloc_network",
        "allocate_dma",
        "alloc_shm",
        "alloc<",
        "alloc>",
    ];

    for bad_eff in invalid_allocs {
        let bundle = create_signed_bundle(
            &signing_key,
            &pk_hex,
            1,
            1000,
            50_000,
            vec![bad_eff.into()],
            vec![],
            None,
        );

        let res = verify_bundle(&serde_json::to_string(&bundle).unwrap());
        assert!(res.is_err(), "Expected failure for over-matching effect '{bad_eff}'");
        match res.unwrap_err() {
            TcbError::CapabilityEscalation { unauthorized } => {
                assert_eq!(unauthorized, bad_eff);
            }
            other => panic!("Expected CapabilityEscalation for '{bad_eff}', got {other:?}"),
        }
    }
}

// ============================================================================
// 4. LF DEPENDENT TYPECHECKER: Invalid proof terms, type mismatches, cyclic terms
// ============================================================================

#[test]
fn test_lf_typechecker_non_function_application() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // Attempt to apply 'true_f' (which has type 'formula') to 'false_f'
    let bad_app = Term::app(Term::con("true_f"), Term::con("false_f"));
    let res = synthesize_type(&sig, &ctx, &bad_app);
    assert!(res.is_err());
    match res.unwrap_err() {
        TcbError::NonFunctionApplication(msg) => {
            assert!(msg.contains("formula"));
        }
        other => panic!("Expected NonFunctionApplication, got {other:?}"),
    }
}

#[test]
fn test_lf_typechecker_unknown_constant() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    let unknown = Term::con("non_existent_hoare_axiom");
    let res = synthesize_type(&sig, &ctx, &unknown);
    assert_eq!(
        res.unwrap_err(),
        TcbError::UnknownConstant("non_existent_hoare_axiom".into())
    );
}

#[test]
fn test_lf_typechecker_unbound_variable() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new(); // Empty context

    let unbound = Term::var(0);
    let res = synthesize_type(&sig, &ctx, &unbound);
    assert_eq!(res.unwrap_err(), TcbError::UnboundVariable(0));
}

#[test]
fn test_lf_typechecker_type_mismatch_in_hoare_rule() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // imp_refl : Π(P : formula). provable (imp_f P P)
    // Passing a non-formula (e.g. function 'not_f' which has type formula -> formula)
    let bad_arg = Term::con("not_f");
    let bad_app = Term::app(Term::con("imp_refl"), bad_arg);

    let res = synthesize_type(&sig, &ctx, &bad_app);
    assert!(res.is_err());
    match res.unwrap_err() {
        TcbError::TypeMismatch { expected, found } => {
            assert!(expected.contains("formula"));
            assert!(found.contains("Pi"));
        }
        other => panic!("Expected TypeMismatch, got {other:?}"),
    }
}

#[test]
fn test_lf_typechecker_sound_rejection_of_cyclic_self_application() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // Untyped lambda: (\x. x x)
    // In LF, Lam requires explicit param_type: (λx : formula. x x)
    // x has de Bruijn index 0, type formula.
    // (x x) = App(Var(0), Var(0))
    // synthesize_type on Var(0) Var(0) must fail with NonFunctionApplication
    let x_apply_x = Term::app(Term::var(0), Term::var(0));
    let self_app_lam = Term::lam(Type::con("formula"), x_apply_x);

    let res = synthesize_type(&sig, &ctx, &self_app_lam);
    assert!(res.is_err());
    match res.unwrap_err() {
        TcbError::NonFunctionApplication(_) => {}
        other => panic!("Expected NonFunctionApplication, got {other:?}"),
    }
}

#[test]
fn test_lf_typechecker_deeply_nested_applications() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // not_f (not_f (not_f ... (true_f))) nested 80 levels
    let mut term = Term::con("true_f");
    for _ in 0..80 {
        term = Term::app(Term::con("not_f"), term);
    }

    let ty = synthesize_type(&sig, &ctx, &term).unwrap();
    assert_eq!(ty, Type::con("formula"));
    assert!(check_type(&sig, &ctx, &term, &Type::con("formula")).is_ok());
}

#[test]
fn test_tier3_bundle_verification_missing_proof_error() {
    let (signing_key, pk_hex) = create_test_keypair();

    // Tier 3 bundle without proof
    let bundle = create_signed_bundle(
        &signing_key,
        &pk_hex,
        3, // Tier 3
        1000,
        50_000,
        vec!["pure".into()],
        vec![],
        None, // Missing proof!
    );

    let res = verify_bundle(&serde_json::to_string(&bundle).unwrap());
    assert_eq!(res.unwrap_err(), TcbError::MissingProofForTier3);
}

// ============================================================================
// 5. EMPIRICAL CHALLENGE: Hoare Logic Rule Soundness & Completeness Deficiencies
// ============================================================================

#[test]
fn test_empirical_challenge_uninhabited_term_sort() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // 1. Verify sorted statement (`term`) and expression (`expr`) constructors
    assert_eq!(synthesize_type(&sig, &ctx, &Term::con("skip_t")).unwrap(), Type::con("term"));
    for name in ["unit_t", "true_e", "false_e"] {
        assert_eq!(synthesize_type(&sig, &ctx, &Term::con(name)).unwrap(), Type::con("expr"));
    }
    assert!(sig.lookup_term("ret_t").is_none(), "ret_t must not exist as an expr");
    assert!(sig.lookup_term("binop_t").is_none(), "binop_t must be replaced by distinct operators");

    // 2. Verify injective binary numeric & statement constructors
    let zero = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let one = Term::app(Term::con("nat_t"), Term::app(Term::con("pos_n"), Term::con("xH")));
    assert_eq!(synthesize_type(&sig, &ctx, &zero).unwrap(), Type::con("expr"));
    assert_eq!(synthesize_type(&sig, &ctx, &one).unwrap(), Type::con("expr"));

    let ret_zero = Term::app(Term::con("ret_stmt"), zero.clone());
    assert_eq!(synthesize_type(&sig, &ctx, &ret_zero).unwrap(), Type::con("term"));

    let add_term = Term::app(Term::app(Term::con("add_t"), zero.clone()), one.clone());
    assert_eq!(synthesize_type(&sig, &ctx, &add_term).unwrap(), Type::con("expr"));

    // 3. Verify relational formulas: eq_f, le_f, lt_f, ule_f, ult_f
    for rel in ["eq_f", "le_f", "lt_f", "ule_f", "ult_f"] {
        let formula_term = Term::app(Term::app(Term::con(rel), zero.clone()), one.clone());
        let synth_rel = synthesize_type(&sig, &ctx, &formula_term).unwrap();
        assert_eq!(synth_rel, Type::con("formula"));
        assert!(check_type(&sig, &ctx, &formula_term, &Type::con("formula")).is_ok());
    }
}

#[test]
fn test_empirical_challenge_hoare_rules_stubbed_with_triple_inst() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // 1. Assert triple_inst is completely removed from type families
    assert!(
        sig.lookup_family("triple_inst").is_none(),
        "triple_inst family MUST be removed from signature"
    );

    // 2. Construct valid dependent Hoare proofs:
    // hoare_skip : Π(P: form). triple P skip_t P
    let p = Term::con("true_f");
    let skip_proof = Term::app(Term::con("hoare_skip"), p.clone());
    let skip_triple = Type::app(
        Type::app(Type::app(Type::con("triple"), p.clone()), Term::con("skip_t")),
        p.clone(),
    );
    assert!(check_type(&sig, &ctx, &skip_proof, &skip_triple).is_ok());

    // hoare_seq : Π(P: form). Π(Q: form). Π(R: form). Π(S1: trm). Π(S2: trm).
    //   Π(H1: triple P S1 Q). Π(H2: triple Q S2 R). triple P (seq S1 S2) R
    // Compose: {P} (skip_t; skip_t) {P}
    let seq_proof = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_seq"), p.clone()),
                                p.clone(),
                            ),
                            p.clone(),
                        ),
                        Term::con("skip_t"),
                    ),
                    Term::con("skip_t"),
                ),
                Term::con("no_ret_skip"),
            ),
            skip_proof.clone(),
        ),
        skip_proof.clone(),
    );

    let seq_prog = Term::app(
        Term::app(Term::con("seq"), Term::con("skip_t")),
        Term::con("skip_t"),
    );
    let expected_seq_triple = Type::app(
        Type::app(Type::app(Type::con("triple"), p.clone()), seq_prog),
        p.clone(),
    );

    let synth_seq = synthesize_type(&sig, &ctx, &seq_proof).unwrap();
    assert_eq!(synth_seq, expected_seq_triple);
    assert!(check_type(&sig, &ctx, &seq_proof, &expected_seq_triple).is_ok());

    // 3. Forgery rejection:
    // Forged hoare_seq where intermediate precondition does not match
    let q_mismatch = Term::con("false_f");
    let forged_seq_proof = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_seq"), p.clone()),
                                q_mismatch, // intermediate claims false_f
                            ),
                            p.clone(),
                        ),
                        Term::con("skip_t"),
                    ),
                    Term::con("skip_t"),
                ),
                Term::con("no_ret_skip"),
            ),
            skip_proof.clone(), // but H1 proves {P} skip {P}, where P is true_f != false_f!
        ),
        skip_proof,
    );
    let forge_res = synthesize_type(&sig, &ctx, &forged_seq_proof);
    assert!(forge_res.is_err());
    match forge_res.unwrap_err() {
        TcbError::TypeMismatch { .. } => {}
        other => panic!("Expected TypeMismatch on forged intermediate postcondition, got {other:?}"),
    }
}

#[test]
fn test_empirical_challenge_dummy_constant_not_in_signature() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // 1. Assert 'dummy' family and term are completely removed
    assert!(
        sig.lookup_family("dummy").is_none(),
        "dummy family MUST be removed from signature"
    );
    assert!(
        sig.lookup_term("dummy").is_none(),
        "dummy term MUST NOT exist in signature"
    );

    // 2. Verify structured implication axioms: imp_refl, imp_true_r, and_elim_l, and_elim_r
    let p = Term::con("true_f");
    let refl_proof = Term::app(Term::con("imp_refl"), p.clone());
    let expected_refl_ty = Type::app(
        Type::con("provable"),
        Term::app(
            Term::app(Term::con("imp_f"), p.clone()),
            p.clone(),
        ),
    );
    assert_eq!(
        synthesize_type(&sig, &ctx, &refl_proof).unwrap(),
        expected_refl_ty
    );

    // 3. Valid hoare_conseq proof using imp_refl:
    // {P} skip_t {P} derived via:
    // P => P (imp_refl)
    // {P} skip_t {P} (hoare_skip)
    // P => P (imp_refl)
    let skip_proof = Term::app(Term::con("hoare_skip"), p.clone());
    let conseq_proof = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_conseq"), p.clone()),
                                p.clone(),
                            ),
                            p.clone(),
                        ),
                        p.clone(),
                    ),
                    Term::con("skip_t"),
                ),
                refl_proof.clone(),
            ),
            skip_proof,
        ),
        refl_proof,
    );

    let expected_conseq_triple = Type::app(
        Type::app(Type::app(Type::con("triple"), p.clone()), Term::con("skip_t")),
        p.clone(),
    );
    let synth_conseq = synthesize_type(&sig, &ctx, &conseq_proof).unwrap();
    assert_eq!(synth_conseq, expected_conseq_triple);
    assert!(check_type(&sig, &ctx, &conseq_proof, &expected_conseq_triple).is_ok());

    // 4. End-to-end Tier 3 CertificateBundle verification with verify_bundle
    let (signing_key, pk_hex) = create_test_keypair();
    let proof_cert = ProofCertificate {
        target_function: "skip_fn".into(),
        program_term: Term::con("skip_t"),
        precondition: p.clone(),
        postcondition: p.clone(),
        proof_term: conseq_proof,
    };
    let bundle = create_signed_bundle(
        &signing_key,
        &pk_hex,
        3, // Tier 3
        1000,
        50_000,
        vec!["pure".into()],
        vec![],
        Some(proof_cert),
    );
    let bundle_json = serde_json::to_string(&bundle).unwrap();

    let start = Instant::now();
    let report = verify_bundle(&bundle_json)
        .expect("verify_bundle must succeed for valid Tier 3 bundle");
    let latency = start.elapsed();
    assert_eq!(report.status, "VERIFIED");
    assert_eq!(report.trust_tier, 3);
    assert!(
        latency.as_micros() < 1500,
        "Tier 3 bundle verification took {latency:?}, MUST be < 1.5 ms"
    );

    // 5. Forgery rejection:
    // Attempt to forge consequence rule with mismatched implication (P != P')
    let bad_pre = Term::con("false_f");
    let forged_conseq = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_conseq"), bad_pre), // P = false_f
                                p.clone(), // P' = true_f
                            ),
                            p.clone(), // Q' = true_f
                        ),
                        p.clone(), // Q = true_f
                    ),
                    Term::con("skip_t"),
                ),
                Term::app(Term::con("imp_refl"), p.clone()), // proves true_f => true_f, NOT false_f => true_f
            ),
            Term::app(Term::con("hoare_skip"), p.clone()),
        ),
        Term::app(Term::con("imp_refl"), p),
    );
    let forge_res = synthesize_type(&sig, &ctx, &forged_conseq);
    assert!(forge_res.is_err());
    match forge_res.unwrap_err() {
        TcbError::TypeMismatch { .. } => {}
        other => panic!("Expected TypeMismatch on forged consequence implication, got {other:?}"),
    }
}

