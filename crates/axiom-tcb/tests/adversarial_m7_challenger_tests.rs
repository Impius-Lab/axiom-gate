#![forbid(unsafe_code)]

//! Milestone 7 Adversarial Challenger Test Suite (Updated for SWM-001, SWM-002, SWM-017)

use axiom_tcb::lf::check::{check_type, synthesize_type};
use axiom_tcb::lf::syntax::{Term, Type};
use axiom_tcb::manifest::canonical::canonicalize_json;
use axiom_tcb::{
    compute_triple_commitment, create_default_axiom_signature, verify_bundle, CertificateBundle,
    HumanTrustManifest, ProofCertificate, TcbError, WireModuleSummary,
};
use ed25519_dalek::{Signer, SigningKey};

fn create_test_keypair() -> (SigningKey, String) {
    let signing_key = SigningKey::from_bytes(&[88u8; 32]);
    let pk_hex = format!(
        "ed25519:{}",
        hex::encode(signing_key.verifying_key().as_bytes())
    );
    (signing_key, pk_hex)
}

#[allow(clippy::too_many_arguments)]
fn create_signed_bundle(
    signing_key: &SigningKey,
    pk_hex: &str,
    manifest_hash: Option<&str>,
    wire_hash: &str,
    module_bytes_hex: Option<String>,
    tier: u8,
    claimed_gas: u64,
    allowed_caps: Vec<String>,
    observed_effects: Vec<String>,
    formal_invariants: Vec<axiom_tcb::FormalInvariant>,
    proof: Option<ProofCertificate>,
) -> CertificateBundle {
    let mut manifest = HumanTrustManifest {
        context: "https://axiom-lang.org/spec/v0.1/trust.jsonld".into(),
        manifest_id: "m7_challenger_manifest".into(),
        module_hash: manifest_hash.unwrap_or("").into(),
        trust_tier: tier,
        max_gas_limit: 500_000,
        allowed_capabilities: allowed_caps,
        tcb_checker_version: "0.1.0".into(),
        author_public_key: pk_hex.into(),
        resource_bounds: None,
        formal_invariants,
        signature: String::new(),
    };

    let mut manifest_val = serde_json::to_value(&manifest).unwrap();
    manifest_val.as_object_mut().unwrap().remove("signature");
    let canonical_bytes = canonicalize_json(&manifest_val).unwrap();
    let sig = signing_key.sign(&canonical_bytes);
    manifest.signature = format!("ed25519:{}", hex::encode(sig.to_bytes()));

    CertificateBundle {
        wire_module: WireModuleSummary {
            module_hash: wire_hash.into(),
            module_bytes_hex,
            observed_effects,
            claimed_gas,
        },
        manifest,
        proof,
        proofs: vec![],
    }
}

#[test]
fn test_m7_empirical_impossibility_of_proving_false_f_across_all_rules() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    let provable_false_ty = Type::app(Type::con("provable"), Term::con("false_f"));
    let provable_imp_true_false_ty = Type::app(
        Type::con("provable"),
        Term::app(
            Term::app(Term::con("imp_f"), Term::con("true_f")),
            Term::con("false_f"),
        ),
    );

    let all_registered_axioms = [
        "mp",
        "and_intro",
        "imp_refl",
        "imp_true_r",
        "imp_weaken",
        "imp_trans",
        "and_elim_l",
        "and_elim_r",
        "imp_and_weaken_l",
        "imp_and_weaken_r",
        "imp_and_intro",
        "imp_or_intro_l",
        "imp_or_intro_r",
        "eq_refl",
        "eq_sym",
        "neq_sym",
        "eq_subst",
        "add_assoc",
        "le_f_refl",
        "ule_f_refl",
        "ule_zero",
        "le_zero_pos_i64",
        "pos_neq_zero",
        "nat_lt_zero_pos",
        "nat_ult_zero_pos",
        "nat_lt_pos_pos",
        "nat_ult_pos_pos",
        "neg_lt_zero",
        "neg_lt_pos",
        "neg_lt_neg",
    ];

    for ax_name in &all_registered_axioms {
        assert!(
            sig.lookup_term(ax_name).is_some(),
            "Axiom {ax_name} must be present in default signature"
        );
    }

    let zero_e = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let one_e = Term::app(
        Term::con("nat_t"),
        Term::app(Term::con("pos_n"), Term::con("xH")),
    );

    let cand_forms = [
        Term::con("false_f"),
        Term::con("true_f"),
        Term::app(Term::con("not_f"), Term::con("false_f")),
        Term::app(Term::con("not_f"), Term::con("true_f")),
        Term::app(
            Term::app(Term::con("and_f"), Term::con("false_f")),
            Term::con("false_f"),
        ),
        Term::app(
            Term::app(Term::con("or_f"), Term::con("false_f")),
            Term::con("false_f"),
        ),
        Term::app(Term::app(Term::con("eq_f"), zero_e.clone()), zero_e.clone()),
    ];

    let cand_exprs = [
        zero_e.clone(),
        one_e.clone(),
        Term::con("unit_t"),
        Term::app(
            Term::app(Term::con("add_t"), zero_e.clone()),
            zero_e.clone(),
        ),
    ];

    for ax in &all_registered_axioms {
        for f in &cand_forms {
            let app1 = Term::app(Term::con(*ax), f.clone());
            if let Ok(ty) = synthesize_type(&sig, &ctx, &app1) {
                assert_ne!(ty, provable_false_ty);
                assert_ne!(ty, provable_imp_true_false_ty);
            }
            assert!(check_type(&sig, &ctx, &app1, &provable_false_ty).is_err());
            assert!(check_type(&sig, &ctx, &app1, &provable_imp_true_false_ty).is_err());
        }
        for e in &cand_exprs {
            let app1 = Term::app(Term::con(*ax), e.clone());
            if let Ok(ty) = synthesize_type(&sig, &ctx, &app1) {
                assert_ne!(ty, provable_false_ty);
                assert_ne!(ty, provable_imp_true_false_ty);
            }
        }
    }

    // Verify eradication of all legacy unsound axioms (including SWM-001 le_zero, le_one_succ, subst_f)
    for ax in [
        "le_zero",
        "le_one_succ",
        "subst_f",
        "imp_subst_le_bound",
        "diseq_trans_or",
        "branch_cond_or_ret_eq_r",
        "branch_cond_le_rev",
        "branch_not_cond_le_rev",
    ] {
        assert!(
            sig.lookup_term(ax).is_none(),
            "Unsound axiom {ax} MUST NOT exist in Σ_AXIOM"
        );
    }

    // Attempt to construct Hoare triple for false_f using hoare_conseq
    let attempt_conseq = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_conseq"), Term::con("true_f")),
                                Term::con("false_f"),
                            ),
                            Term::con("false_f"),
                        ),
                        Term::con("false_f"),
                    ),
                    Term::con("skip_t"),
                ),
                Term::app(Term::con("imp_refl"), Term::con("false_f")),
            ),
            Term::app(Term::con("hoare_skip"), Term::con("false_f")),
        ),
        Term::app(Term::con("imp_refl"), Term::con("false_f")),
    );
    let conseq_err = synthesize_type(&sig, &ctx, &attempt_conseq).unwrap_err();
    assert!(matches!(conseq_err, TcbError::TypeMismatch { .. }));
}

#[test]
fn test_m7_empirical_manifest_module_hash_matrix() {
    let (signing_key, pk_hex) = create_test_keypair();
    let matching_hash = "blake3:aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
    let different_hash = "blake3:bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb";

    // Scenario A: Matching valid blake3 module_hash -> PASS
    let bundle_match = create_signed_bundle(
        &signing_key,
        &pk_hex,
        Some(matching_hash),
        matching_hash,
        None,
        1,
        100,
        vec!["pure".into()],
        vec!["pure".into()],
        vec![],
        None,
    );
    let rep = verify_bundle(&serde_json::to_string(&bundle_match).unwrap()).unwrap();
    assert_eq!(rep.status, "VERIFIED");

    // Scenario B: Different wire module hash -> FAIL with ModuleHashMismatch
    let bundle_mismatch = create_signed_bundle(
        &signing_key,
        &pk_hex,
        Some(matching_hash),
        different_hash,
        None,
        1,
        100,
        vec!["pure".into()],
        vec!["pure".into()],
        vec![],
        None,
    );
    assert!(matches!(
        verify_bundle(&serde_json::to_string(&bundle_mismatch).unwrap()),
        Err(TcbError::ModuleHashMismatch { .. })
    ));

    // Scenarios C, D, E (SWM-002): Empty or omitted module_hash MUST FAIL CLOSED!
    for (m_hash, w_hash) in [
        (Some(""), matching_hash),
        (None, matching_hash),
        (Some(""), ""),
    ] {
        let b = create_signed_bundle(
            &signing_key,
            &pk_hex,
            m_hash,
            w_hash,
            None,
            1,
            100,
            vec!["pure".into()],
            vec!["pure".into()],
            vec![],
            None,
        );
        let res = verify_bundle(&serde_json::to_string(&b).unwrap());
        assert!(
            matches!(res, Err(TcbError::ModuleHashMismatch { .. })),
            "Empty/omitted module_hash MUST be rejected under SWM-002, got {res:?}"
        );
    }
}

#[test]
fn test_m7_empirical_bundle_tamper_resistance() {
    let (signing_key, pk_hex) = create_test_keypair();
    let legitimate_hash = "blake3:1234567890abcdef1234567890abcdef1234567890abcdef1234567890abcdef";

    let bundle = create_signed_bundle(
        &signing_key,
        &pk_hex,
        Some(legitimate_hash),
        legitimate_hash,
        None,
        2,
        1000,
        vec!["pure".into(), "io".into()],
        vec!["pure".into()],
        vec![],
        None,
    );

    let mut tampered_wire = bundle.clone();
    tampered_wire.wire_module.observed_effects = vec!["pure".into(), "net".into()];
    assert!(matches!(
        verify_bundle(&serde_json::to_string(&tampered_wire).unwrap()),
        Err(TcbError::CapabilityEscalation { ref unauthorized }) if unauthorized == "net"
    ));

    let mut tampered_gas = bundle.clone();
    tampered_gas.wire_module.claimed_gas = 600_000;
    assert!(matches!(
        verify_bundle(&serde_json::to_string(&tampered_gas).unwrap()),
        Err(TcbError::GasLimitExceeded {
            claimed: 600_000,
            limit: 500_000
        })
    ));

    let mut tampered_manifest = bundle.clone();
    tampered_manifest.manifest.max_gas_limit = 999_999;
    assert!(matches!(
        verify_bundle(&serde_json::to_string(&tampered_manifest).unwrap()),
        Err(TcbError::SignatureVerificationFailed)
    ));

    let mut tampered_caps = bundle;
    tampered_caps.manifest.allowed_capabilities = vec!["pure".into(), "net".into(), "ffi".into()];
    assert!(matches!(
        verify_bundle(&serde_json::to_string(&tampered_caps).unwrap()),
        Err(TcbError::SignatureVerificationFailed)
    ));
}

#[test]
fn test_m7_empirical_tier3_proof_and_invariant_linking() {
    let (signing_key, pk_hex) = create_test_keypair();
    let payload = b"m7_tier3_module_bytes";
    let mod_hash = format!("blake3:{}", blake3::hash(payload).to_hex());
    let payload_hex = Some(hex::encode(payload));

    let valid_proof = ProofCertificate {
        target_function: "safe_increment".into(),
        program_term: Term::con("skip_t"),
        precondition: Term::con("true_f"),
        postcondition: Term::con("true_f"),
        proof_term: Term::app(Term::con("hoare_skip"), Term::con("true_f")),
    };
    let triple_hash = compute_triple_commitment(
        &valid_proof.precondition,
        &valid_proof.program_term,
        &valid_proof.postcondition,
    )
    .unwrap();

    let inv = axiom_tcb::FormalInvariant {
        function_name: "safe_increment".into(),
        precondition: "true_f".into(),
        postcondition: "true_f".into(),
        required_tier: 3,
        triple_hash,
    };

    // Case 1: Valid Tier 3 bundle with proof & triple_hash matching formal_invariants
    let bundle_t3 = create_signed_bundle(
        &signing_key,
        &pk_hex,
        Some(&mod_hash),
        &mod_hash,
        payload_hex.clone(),
        3,
        500,
        vec!["pure".into()],
        vec!["pure".into()],
        vec![inv.clone()],
        Some(valid_proof.clone()),
    );
    assert!(verify_bundle(&serde_json::to_string(&bundle_t3).unwrap()).is_ok());

    // Case 2: Tier 3 bundle missing proof certificate
    let bundle_no_proof = create_signed_bundle(
        &signing_key,
        &pk_hex,
        Some(&mod_hash),
        &mod_hash,
        payload_hex.clone(),
        3,
        500,
        vec!["pure".into()],
        vec!["pure".into()],
        vec![inv.clone()],
        None,
    );
    assert!(matches!(
        verify_bundle(&serde_json::to_string(&bundle_no_proof).unwrap()),
        Err(TcbError::MissingProofForTier3)
    ));

    // Case 3: Tier 3 bundle with proof for unregistered target function
    let mut proof_unregistered = valid_proof;
    proof_unregistered.target_function = "unknown_func".into();
    let bundle_unreg = create_signed_bundle(
        &signing_key,
        &pk_hex,
        Some(&mod_hash),
        &mod_hash,
        payload_hex.clone(),
        3,
        500,
        vec!["pure".into()],
        vec!["pure".into()],
        vec![inv.clone()],
        Some(proof_unregistered),
    );
    assert!(matches!(
        verify_bundle(&serde_json::to_string(&bundle_unreg).unwrap()),
        Err(TcbError::MissingFormalInvariant { ref function_name }) if function_name == "unknown_func"
    ));

    // Case 4: Tier 3 bundle with invalid proof term (TypeMismatch)
    let invalid_proof = ProofCertificate {
        target_function: "safe_increment".into(),
        program_term: Term::con("skip_t"),
        precondition: Term::con("true_f"),
        postcondition: Term::con("false_f"),
        proof_term: Term::app(Term::con("hoare_skip"), Term::con("true_f")),
    };
    let bundle_invalid_proof = create_signed_bundle(
        &signing_key,
        &pk_hex,
        Some(&mod_hash),
        &mod_hash,
        payload_hex,
        3,
        500,
        vec!["pure".into()],
        vec!["pure".into()],
        vec![inv],
        Some(invalid_proof),
    );
    assert!(matches!(
        verify_bundle(&serde_json::to_string(&bundle_invalid_proof).unwrap()),
        Err(TcbError::TypeMismatch { .. })
    ));
}
