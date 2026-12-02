#![forbid(unsafe_code)]

//! Comprehensive Empirical Adversarial Stress Test Suite for AXIOM TCB Soundness
//! 
//! Tests the 5 core adversarial dimensions for Track 1 verification hardening:
//! 1. Complete eradication and rejection of `axiom_tautology`
//! 2. Mathematical impossibility of proving `false_f` using LF signature constants
//! 3. Dependent lambda η-conversion de Bruijn index underflow prevention
//! 4. Cryptographic bundle tampering and module hash mismatch rejection
//! 5. LF deep recursion bounded recursion limit (> 256) preventing OS stack overflow

use axiom_tcb::lf::check::{check_type, synthesize_type};
use axiom_tcb::lf::norm::{normalize_term, normalize_type, occurs_free, occurs_free_type};
use axiom_tcb::lf::syntax::{Term, Type};
use axiom_tcb::manifest::canonical::canonicalize_json;
use axiom_tcb::{
    create_default_axiom_signature, verify_bundle, CertificateBundle, HumanTrustManifest,
    ProofCertificate, TcbError, WireModuleSummary,
};
use ed25519_dalek::{Signer, SigningKey};

fn create_test_keypair() -> (SigningKey, String) {
    let signing_key = SigningKey::from_bytes(&[99u8; 32]);
    let pk_hex = format!("ed25519:{}", hex::encode(signing_key.verifying_key().as_bytes()));
    (signing_key, pk_hex)
}

fn create_signed_bundle_with_hashes(
    signing_key: &SigningKey,
    pk_hex: &str,
    tier: u8,
    manifest_hash: &str,
    wire_hash: &str,
    target_function: &str,
    proof: Option<ProofCertificate>,
) -> CertificateBundle {
    let manifest_val = serde_json::json!({
        "@context": "https://axiom-lang.org/spec/v0.1/trust.jsonld",
        "manifest_id": "empirical_challenge_manifest",
        "module_hash": manifest_hash,
        "trust_tier": tier,
        "max_gas_limit": 100_000,
        "allowed_capabilities": ["pure"],
        "tcb_checker_version": "0.1.0",
        "author_public_key": pk_hex,
        "formal_invariants": [
            {
                "function_name": target_function,
                "precondition": "true",
                "postcondition": "true",
                "required_tier": tier
            }
        ]
    });

    let canonical_bytes = canonicalize_json(&manifest_val).unwrap();
    let sig = signing_key.sign(&canonical_bytes);
    let mut signed_val = manifest_val.clone();
    signed_val.as_object_mut().unwrap().insert(
        "signature".into(),
        serde_json::Value::String(format!("ed25519:{}", hex::encode(sig.to_bytes()))),
    );

    let manifest: HumanTrustManifest = serde_json::from_value(signed_val).unwrap();

    CertificateBundle {
        wire_module: WireModuleSummary {
            module_hash: wire_hash.into(),
            module_bytes_hex: None,
            observed_effects: vec!["pure".into()],
            claimed_gas: 50,
        },
        manifest,
        proof,
        proofs: vec![],
    }
}

// ============================================================================
// 1. EMPIRICAL ADVERSARIAL CHALLENGE: axiom_tautology Eradication & Rejection
// ============================================================================

#[test]
fn test_challenge_1_axiom_tautology_eradication() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // Challenge 1.1: Verify axiom_tautology is NOT in the default signature
    assert!(
        sig.lookup_term("axiom_tautology").is_none(),
        "CRITICAL SOUNDNESS BUG: axiom_tautology MUST NOT exist in default axiom signature!"
    );

    // Challenge 1.2: Attempt direct lookup and synthesis of axiom_tautology
    let taut_bare = Term::con("axiom_tautology");
    let err_bare = synthesize_type(&sig, &ctx, &taut_bare).unwrap_err();
    assert_eq!(err_bare, TcbError::UnknownConstant("axiom_tautology".into()));

    // Challenge 1.3: Attempt to apply axiom_tautology to false_f
    let taut_false = Term::app(Term::con("axiom_tautology"), Term::con("false_f"));
    let err_false = synthesize_type(&sig, &ctx, &taut_false).unwrap_err();
    assert_eq!(err_false, TcbError::UnknownConstant("axiom_tautology".into()));

    // Challenge 1.4: Attempt to check against provable(false_f)
    let provable_false_ty = Type::app(Type::con("provable"), Term::con("false_f"));
    let err_check = check_type(&sig, &ctx, &taut_false, &provable_false_ty).unwrap_err();
    assert_eq!(err_check, TcbError::UnknownConstant("axiom_tautology".into()));

    // Challenge 1.5: Attempt to smuggle axiom_tautology as consequence premise in hoare_conseq
    // Under vulnerable LF, an attacker proved `triple true_f skip_t false_f` by:
    // P = true_f, P' = false_f, Q' = false_f, Q = false_f, S = skip_t
    // Hpre : provable (imp_f true_f false_f)  <-- forged using axiom_tautology!
    // Htriple : triple false_f skip_t false_f  <-- hoare_skip false_f
    // Hpost : provable (imp_f false_f false_f)  <-- imp_refl false_f
    let smuggled_conseq = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(
                                    Term::con("hoare_conseq"),
                                    Term::con("true_f"),  // P
                                ),
                                Term::con("false_f"), // P'
                            ),
                            Term::con("false_f"), // Q'
                        ),
                        Term::con("false_f"), // Q
                    ),
                    Term::con("skip_t"), // S
                ),
                // Attacker attempts to forge true -> false via axiom_tautology
                Term::app(
                    Term::con("axiom_tautology"),
                    Term::app(Term::app(Term::con("imp_f"), Term::con("true_f")), Term::con("false_f")),
                ),
            ),
            // Htriple: triple false_f skip_t false_f
            Term::app(Term::con("hoare_skip"), Term::con("false_f")),
        ),
        // Hpost: provable (false_f -> false_f)
        Term::app(Term::con("imp_refl"), Term::con("false_f")),
    );

    let err_smuggled = synthesize_type(&sig, &ctx, &smuggled_conseq).unwrap_err();
    assert_eq!(err_smuggled, TcbError::UnknownConstant("axiom_tautology".into()));
}

// ============================================================================
// 2. EMPIRICAL ADVERSARIAL CHALLENGE: Impossibility of Proving false_f
// ============================================================================

#[test]
fn test_challenge_2_impossibility_of_proving_false_f() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();
    let provable_false = Type::app(Type::con("provable"), Term::con("false_f"));

    // 2.1 Challenge: Check every axiom in the signature that claims to produce `provable (...)`
    // Ensure NONE of them can have type `provable false_f`.
    let zero_e = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let candidate_axioms = [
        "imp_refl",
        "imp_true_r",
        "and_elim_l",
        "and_elim_r",
        "eq_refl",
        "ule_zero",
    ];

    for ax_name in &candidate_axioms {
        let candidate_term = match *ax_name {
            "imp_refl" => Term::app(Term::con(*ax_name), Term::con("false_f")),
            "imp_true_r" => Term::app(Term::con(*ax_name), Term::con("false_f")),
            "and_elim_l" => Term::app(
                Term::app(Term::con(*ax_name), Term::con("false_f")),
                Term::con("false_f"),
            ),
            "and_elim_r" => Term::app(
                Term::app(Term::con(*ax_name), Term::con("false_f")),
                Term::con("false_f"),
            ),
            "eq_refl" => Term::app(Term::con(*ax_name), zero_e.clone()),
            "ule_zero" => Term::app(Term::con(*ax_name), zero_e.clone()),
            _ => unreachable!(),
        };

        let synth_res = synthesize_type(&sig, &ctx, &candidate_term);
        assert!(synth_res.is_ok(), "Candidate {ax_name} should synthesize valid type");
        let synthesized_ty = synth_res.unwrap();

        // Must NOT match provable false_f
        assert_ne!(
            synthesized_ty, provable_false,
            "Axiom {ax_name} MUST NOT synthesize to provable false_f!"
        );

        // check_type against provable false_f MUST fail
        let check_res = check_type(&sig, &ctx, &candidate_term, &provable_false);
        assert!(
            check_res.is_err(),
            "Axiom {ax_name} MUST NOT check against provable false_f!"
        );
    }

    // 2.2 Challenge: Attempt to prove false implication `imp_f true_f false_f`
    let provable_imp_true_false = Type::app(
        Type::con("provable"),
        Term::app(
            Term::app(Term::con("imp_f"), Term::con("true_f")),
            Term::con("false_f"),
        ),
    );

    for ax_name in &candidate_axioms {
        let test_terms = vec![
            Term::app(Term::con(*ax_name), Term::con("true_f")),
            Term::app(
                Term::app(Term::con(*ax_name), Term::con("true_f")),
                Term::con("false_f"),
            ),
            Term::app(
                Term::app(Term::con(*ax_name), Term::con("false_f")),
                Term::con("true_f"),
            ),
        ];

        for t in test_terms {
            if let Ok(ty) = synthesize_type(&sig, &ctx, &t) {
                assert_ne!(
                    ty, provable_imp_true_false,
                    "No valid instantiation of {ax_name} may yield provable(true -> false)!"
                );
            }
        }
    }
}

// ============================================================================
// 3. EMPIRICAL ADVERSARIAL CHALLENGE: Dependent Lambda Eta-Conversion & Underflow
// ============================================================================

#[test]
fn test_challenge_3_dependent_lambda_eta_underflow_prevention() {
    // 3.1 Direct occurrence in Type::App parameter:
    // dep_type(var 0)
    let dep_app_ty = Type::app(Type::con("dep_vector"), Term::var(0));
    assert!(occurs_free_type(&dep_app_ty, 0));
    assert!(!occurs_free_type(&dep_app_ty, 1));

    // Inner lambda: λ (y : dep_vector(var 0)). var 0
    let inner_lam = Term::lam(dep_app_ty.clone(), Term::var(0));
    // var 0 of outer lambda occurs in inner_lam's param_type!
    assert!(occurs_free(&inner_lam, 0));

    // M = (f inner_lam)
    let m = Term::app(Term::con("f"), inner_lam);
    assert!(occurs_free(&m, 0));

    // outer = λ (x : nat). (M x)
    // Here, x is var(0) at the outer level. In (M x), the argument is var(0).
    // Pre-fix, occurs_free(M, 0) falsely returned false because it didn't check param_type!
    // That triggered shift_term(M, 0, -1), which decremented var(0) to -1 (u32::MAX underflow)!
    let outer = Term::lam(Type::con("nat"), Term::app(m.clone(), Term::var(0)));

    let norm = normalize_term(&outer);
    // Eta-reduction MUST be inhibited because var 0 occurs free in M!
    assert_eq!(
        norm, outer,
        "Eta-conversion MUST NOT reduce when variable occurs in embedded lambda param_type!"
    );

    // 3.2 Deeply nested occurrence in Type::Pi parameter:
    // Π (z : dep_vector(var 0)). nat
    let dep_pi_param = Type::pi(dep_app_ty.clone(), Type::con("nat"));
    assert!(occurs_free_type(&dep_pi_param, 0));

    let inner_lam_pi = Term::lam(dep_pi_param, Term::var(0));
    let m_pi = Term::app(Term::con("g"), inner_lam_pi);
    let outer_pi = Term::lam(Type::con("nat"), Term::app(m_pi, Term::var(0)));

    let norm_pi = normalize_term(&outer_pi);
    assert_eq!(
        norm_pi, outer_pi,
        "Eta-conversion MUST NOT reduce when variable occurs in Type::Pi parameter!"
    );

    // 3.3 Deeply nested occurrence in Type::Pi body (de Bruijn index increment):
    // Inside Type::Pi, target_idx must increment for the body:
    // Π (z : nat). dep_vector(var 1) -- here var 1 refers to outer var 0!
    let dep_pi_body = Type::pi(
        Type::con("nat"),
        Type::app(Type::con("dep_vector"), Term::var(1)),
    );
    assert!(occurs_free_type(&dep_pi_body, 0));
    assert!(!occurs_free_type(&dep_pi_body, 1)); // In the outer scope, it's var 0

    let inner_lam_pi_body = Term::lam(dep_pi_body, Term::var(0));
    let m_pi_body = Term::app(Term::con("h"), inner_lam_pi_body);
    let outer_pi_body = Term::lam(Type::con("nat"), Term::app(m_pi_body, Term::var(0)));

    let norm_pi_body = normalize_term(&outer_pi_body);
    assert_eq!(
        norm_pi_body, outer_pi_body,
        "Eta-conversion MUST NOT reduce when variable occurs in Type::Pi body!"
    );

    // 3.4 Control case: Normal eta-conversion MUST still work when variable does NOT occur
    // λ (x : nat). (const_fn x)  where const_fn = (f (λ (y : bool). y))
    let clean_inner = Term::lam(Type::con("bool"), Term::var(0));
    let clean_m = Term::app(Term::con("f"), clean_inner);
    assert!(!occurs_free(&clean_m, 0));

    let clean_outer = Term::lam(Type::con("nat"), Term::app(clean_m.clone(), Term::var(0)));
    let clean_norm = normalize_term(&clean_outer);
    assert_eq!(
        clean_norm, clean_m,
        "Clean eta-conversion MUST reduce λx. (M x) to M when x not free in M!"
    );
}

// ============================================================================
// 4. EMPIRICAL ADVERSARIAL CHALLENGE: Bundle Module Hash Tampering Rejection
// ============================================================================

#[test]
fn test_challenge_4_module_hash_mismatch_adversarial_rejection() {
    let (signing_key, pk_hex) = create_test_keypair();
    let legitimate_hash = "blake3:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef";

    // 4.1 Mutation: 1-bit alteration in wire_module hash
    let tampered_wire_hash = "blake3:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdee";
    let bundle_1bit = create_signed_bundle_with_hashes(
        &signing_key,
        &pk_hex,
        1,
        legitimate_hash,
        tampered_wire_hash,
        "fn_target",
        None,
    );
    let json_1bit = serde_json::to_string(&bundle_1bit).unwrap();
    let res_1bit = verify_bundle(&json_1bit);
    match res_1bit {
        Err(TcbError::ModuleHashMismatch { manifest_hash, wire_hash }) => {
            assert_eq!(manifest_hash, legitimate_hash);
            assert_eq!(wire_hash, tampered_wire_hash);
        }
        other => panic!("Expected ModuleHashMismatch on 1-bit tamper, got {other:?}"),
    }

    // 4.2 Mutation: Empty wire_module hash
    let bundle_empty = create_signed_bundle_with_hashes(
        &signing_key,
        &pk_hex,
        1,
        legitimate_hash,
        "",
        "fn_target",
        None,
    );
    let json_empty = serde_json::to_string(&bundle_empty).unwrap();
    let res_empty = verify_bundle(&json_empty);
    assert!(matches!(res_empty, Err(TcbError::ModuleHashMismatch { .. })));

    // 4.3 Mutation: Truncated hash prefix
    let bundle_trunc = create_signed_bundle_with_hashes(
        &signing_key,
        &pk_hex,
        1,
        legitimate_hash,
        "blake3:0123456789abcdef",
        "fn_target",
        None,
    );
    let json_trunc = serde_json::to_string(&bundle_trunc).unwrap();
    let res_trunc = verify_bundle(&json_trunc);
    assert!(matches!(res_trunc, Err(TcbError::ModuleHashMismatch { .. })));

    // 4.4 Adversarial attempt: Alter manifest hash to match wire hash without re-signing
    let mut bundle_manifest_tamper = create_signed_bundle_with_hashes(
        &signing_key,
        &pk_hex,
        1,
        legitimate_hash,
        tampered_wire_hash,
        "fn_target",
        None,
    );
    // Manually forge manifest module_hash to match the tampered wire hash
    bundle_manifest_tamper.manifest.module_hash = tampered_wire_hash.into();
    let json_forged = serde_json::to_string(&bundle_manifest_tamper).unwrap();
    let res_forged = verify_bundle(&json_forged);
    // Signature verification MUST reject this prior to module hash check
    assert!(
        matches!(res_forged, Err(TcbError::SignatureVerificationFailed)),
        "Forging manifest hash must fail Ed25519 signature validation!"
    );

    // 4.5 Tier 3 bundle with valid proof but mismatched module hash
    let fake_proof = ProofCertificate {
        target_function: "fn_target".into(),
        program_term: Term::con("skip_t"),
        precondition: Term::con("true_f"),
        postcondition: Term::con("true_f"),
        proof_term: Term::app(Term::con("hoare_skip"), Term::con("true_f")),
    };
    let bundle_t3_mismatch = create_signed_bundle_with_hashes(
        &signing_key,
        &pk_hex,
        3,
        legitimate_hash,
        tampered_wire_hash,
        "fn_target",
        Some(fake_proof),
    );
    let json_t3 = serde_json::to_string(&bundle_t3_mismatch).unwrap();
    let res_t3 = verify_bundle(&json_t3);
    assert!(
        matches!(res_t3, Err(TcbError::ModuleHashMismatch { .. })),
        "Tier 3 bundles MUST enforce ModuleHashMismatch before proof checking!"
    );
}

// ============================================================================
// 5. EMPIRICAL ADVERSARIAL CHALLENGE: Deep LF Expressions Recursion Limit (> 256)
// ============================================================================

#[test]
fn test_challenge_5_deep_recursion_limit_and_stack_safety() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // 5.1 Deeply nested Term::App (depth 300 > 256) checked via check_type
    let mut deep_term = Term::con("true_f");
    for _ in 0..300 {
        deep_term = Term::app(Term::con("not_f"), deep_term);
    }
    let exp_ty = Type::con("formula");

    let res_check = check_type(&sig, &ctx, &deep_term, &exp_ty);
    assert_eq!(
        res_check.unwrap_err(),
        TcbError::RecursionLimitExceeded,
        "check_type MUST fail with RecursionLimitExceeded on depth > 256!"
    );

    // 5.2 Deeply nested Term::Lam with corresponding Type::Pi (depth 300)
    let mut deep_lam = Term::con("skip_t");
    let mut deep_pi = Type::con("term");
    for _ in 0..300 {
        deep_lam = Term::lam(Type::con("formula"), deep_lam);
        deep_pi = Type::pi(Type::con("formula"), deep_pi);
    }

    let res_lam_check = check_type(&sig, &ctx, &deep_lam, &deep_pi);
    assert_eq!(
        res_lam_check.unwrap_err(),
        TcbError::RecursionLimitExceeded,
        "Deep lambda/pi hierarchy MUST fail cleanly with RecursionLimitExceeded without stack overflow!"
    );

    // 5.3 Normalization depth bound: deeply nested term (depth 500) must terminate cleanly
    let mut very_deep_term = Term::con("true_f");
    for _ in 0..500 {
        very_deep_term = Term::app(Term::con("not_f"), very_deep_term);
    }
    // normalize_term must return without stack overflow
    let norm_res = normalize_term(&very_deep_term);
    assert!(matches!(norm_res, Term::App { .. }));

    // 5.4 Normalization depth bound: deeply nested type (depth 500) must terminate cleanly
    let mut very_deep_type = Type::con("formula");
    for _ in 0..500 {
        very_deep_type = Type::pi(Type::con("formula"), very_deep_type);
    }
    let norm_type_res = normalize_type(&very_deep_type);
    assert!(matches!(norm_type_res, Type::Pi { .. }));

    // 5.5 Precise recursion limit boundary test:
    // MAX_LF_RECURSION_DEPTH is 256.
    // Construct term of depth 100 vs depth 260
    let mut depth_100_term = Term::con("true_f");
    for _ in 0..100 {
        depth_100_term = Term::app(Term::con("not_f"), depth_100_term);
    }
    let res_100 = synthesize_type(&sig, &ctx, &depth_100_term);
    assert!(
        res_100.is_ok(),
        "Term of depth 100 (<= 256) should synthesize successfully without recursion limit error"
    );

    let mut depth_260_term = Term::con("true_f");
    for _ in 0..260 {
        depth_260_term = Term::app(Term::con("not_f"), depth_260_term);
    }
    let res_260 = synthesize_type(&sig, &ctx, &depth_260_term);
    assert_eq!(
        res_260.unwrap_err(),
        TcbError::RecursionLimitExceeded,
        "Term of depth 260 (> 256) MUST trigger RecursionLimitExceeded"
    );
}
