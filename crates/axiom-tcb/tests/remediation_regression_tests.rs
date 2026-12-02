#![forbid(unsafe_code)]

use axiom_tcb::create_default_axiom_signature;
use axiom_tcb::lf::check::{check_type, synthesize_type};
use axiom_tcb::lf::norm::{normalize_term, occurs_free, occurs_free_type};
use axiom_tcb::lf::syntax::{Term, Type};
use axiom_tcb::manifest::canonical::canonicalize_json;
use axiom_tcb::{
    compute_triple_commitment, verify_bundle, CertificateBundle, HumanTrustManifest,
    ProofCertificate, TcbError, WireModuleSummary,
};
use ed25519_dalek::{Signer, SigningKey};

#[test]
fn test_rev_tcb_001_elimination_of_axiom_tautology_and_sound_axioms() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // 1. Unsound axioms (axiom_tautology, le_zero, le_one_succ, subst_f) are eradicated
    for banned in [
        "axiom_tautology",
        "le_zero",
        "le_one_succ",
        "subst_f",
        "subst_refl",
        "imp_subst_refl",
    ] {
        assert!(
            sig.lookup_term(banned).is_none(),
            "Unsound constant '{banned}' MUST NOT exist in default axiom signature"
        );
    }

    let taut_term = Term::app(Term::con("axiom_tautology"), Term::con("true_f"));
    let err = synthesize_type(&sig, &ctx, &taut_term).unwrap_err();
    assert_eq!(err, TcbError::UnknownConstant("axiom_tautology".into()));

    // 2. Verified deductive axioms are registered and typecheck soundly
    let sound_axioms = [
        "ule_zero",
        "le_zero_pos_i64",
        "eq_refl",
        "eq_subst",
        "hoare_ret_imp",
        "hoare_let",
        "imp_refl",
        "imp_true_r",
        "and_elim_l",
        "and_elim_r",
    ];
    for ax in sound_axioms {
        assert!(
            sig.lookup_term(ax).is_some(),
            "Axiom '{ax}' must be registered in the LF signature"
        );
    }

    // Verify imp_refl: Π(P: formula). provable (imp_f P P)
    let p = Term::con("true_f");
    let imp_refl_app = Term::app(Term::con("imp_refl"), p.clone());
    let ty = synthesize_type(&sig, &ctx, &imp_refl_app).unwrap();
    let expected_imp_refl = Type::app(
        Type::con("provable"),
        Term::app(Term::app(Term::con("imp_f"), p.clone()), p.clone()),
    );
    assert_eq!(ty, expected_imp_refl);

    // Verify ule_zero: Π(e: expr). provable (ule_f (nat_t zero_n) e)
    let zero_e = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let ule_app = Term::app(Term::con("ule_zero"), zero_e);
    let ty_ule = synthesize_type(&sig, &ctx, &ule_app).unwrap();
    assert!(check_type(&sig, &ctx, &ule_app, &ty_ule).is_ok());
}

#[test]
fn test_rev_tcb_002_occurs_free_type_and_eta_soundness() {
    let dep_param_type = Type::app(Type::con("dep_type"), Term::var(0));
    assert!(occurs_free_type(&dep_param_type, 0));
    assert!(!occurs_free_type(&dep_param_type, 1));

    let inner_lam = Term::lam(dep_param_type.clone(), Term::var(0));
    assert!(occurs_free(&inner_lam, 0));

    let m = Term::app(Term::con("f"), inner_lam);
    assert!(occurs_free(&m, 0));

    let outer_lam = Term::lam(Type::con("nat"), Term::app(m.clone(), Term::var(0)));
    let norm = normalize_term(&outer_lam);
    assert_eq!(
        norm, outer_lam,
        "Eta-conversion must NOT trigger when var occurs in inner lambda's param_type"
    );
}

#[test]
fn test_rev_tcb_003_module_hash_mismatch_and_formal_invariants() {
    let signing_key = SigningKey::from_bytes(&[77u8; 32]);
    let pk_hex = format!(
        "ed25519:{}",
        hex::encode(signing_key.verifying_key().as_bytes())
    );
    let payload = b"rev_003_module_payload";
    let real_hash = format!("blake3:{}", blake3::hash(payload).to_hex());
    let triple_hash = compute_triple_commitment(
        &Term::con("true_f"),
        &Term::con("skip_t"),
        &Term::con("true_f"),
    )
    .unwrap();

    let manifest_val = serde_json::json!({
        "@context": "https://axiom-lang.org/spec/v0.1/trust.jsonld",
        "manifest_id": "rev_003_manifest",
        "module_hash": real_hash,
        "trust_tier": 3,
        "max_gas_limit": 50000,
        "allowed_capabilities": ["pure"],
        "tcb_checker_version": "0.1.0",
        "author_public_key": pk_hex,
        "formal_invariants": [
            {
                "function_name": "target_fn",
                "precondition": "true",
                "postcondition": "true",
                "required_tier": 3,
                "triple_hash": triple_hash
            }
        ]
    });

    let canonical_bytes = canonicalize_json(&manifest_val).unwrap();
    let sig = signing_key.sign(&canonical_bytes);
    let mut signed_val = manifest_val;
    signed_val.as_object_mut().unwrap().insert(
        "signature".into(),
        serde_json::Value::String(format!("ed25519:{}", hex::encode(sig.to_bytes()))),
    );

    let manifest: HumanTrustManifest = serde_json::from_value(signed_val).unwrap();

    // Case A: Module Hash Mismatch
    let wrong_hash = "blake3:2222222222222222222222222222222222222222222222222222222222222222";
    let bundle_hash_mismatch = CertificateBundle {
        wire_module: WireModuleSummary {
            module_hash: wrong_hash.into(),
            module_bytes_hex: Some(hex::encode(payload)),
            observed_effects: vec!["pure".into()],
            claimed_gas: 100,
        },
        manifest: manifest.clone(),
        proof: None,
        proofs: vec![],
    };
    let res = verify_bundle(&serde_json::to_string(&bundle_hash_mismatch).unwrap());
    match res {
        Err(TcbError::ModuleHashMismatch {
            manifest_hash,
            wire_hash,
        }) => {
            assert_eq!(manifest_hash, real_hash);
            assert_eq!(wire_hash, wrong_hash);
        }
        other => panic!("Expected ModuleHashMismatch, got {other:?}"),
    }

    // Case B: Tier 3 Proof target function missing from formal_invariants
    let fake_proof = ProofCertificate {
        target_function: "unregistered_fn".into(),
        program_term: Term::con("skip_t"),
        precondition: Term::con("true_f"),
        postcondition: Term::con("true_f"),
        proof_term: Term::app(Term::con("hoare_skip"), Term::con("true_f")),
    };
    let bundle_missing_inv = CertificateBundle {
        wire_module: WireModuleSummary {
            module_hash: real_hash,
            module_bytes_hex: Some(hex::encode(payload)),
            observed_effects: vec!["pure".into()],
            claimed_gas: 100,
        },
        manifest,
        proof: Some(fake_proof),
        proofs: vec![],
    };
    let res_inv = verify_bundle(&serde_json::to_string(&bundle_missing_inv).unwrap());
    match res_inv {
        Err(TcbError::MissingFormalInvariant { function_name }) => {
            assert_eq!(function_name, "unregistered_fn");
        }
        other => panic!("Expected MissingFormalInvariant, got {other:?}"),
    }
}

#[test]
fn test_rev_tcb_005_max_lf_recursion_depth_limit() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    let mut deep_term = Term::con("true_f");
    for _ in 0..300 {
        deep_term = Term::app(Term::con("not_f"), deep_term);
    }

    let res = synthesize_type(&sig, &ctx, &deep_term);
    assert_eq!(res.unwrap_err(), TcbError::RecursionLimitExceeded);
}
