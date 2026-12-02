#![forbid(unsafe_code)]

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_tcb::lf::syntax::{Term, Type};
use axiom_tcb::{
    check_type, hoare::create_default_axiom_signature, synthesize_type, verify_bundle, TcbError,
};
use axiom_verify::tier1::smt::{Z3Config, Z3ProcessDriver};
use axiom_verify::tier3::emitter::LfProofEmitter;
use axiom_verify::tier3::{BundleBuilder, KeyPair, ManifestParams};
use ed25519_dalek::Signer;

#[test]
fn test_adversarial_invalid_let_binding_shadowing_parameter() {
    // Adversarial function:
    // fn bad_let(x: i64) -> i64 req x == 0 ens ret == 0 { let y = 1; ret y }
    // x is param 0, initialized to 0.
    // let y = 1 binds y as Var(0) in body, x becomes Var(1).
    // The function returns y (1), so ret == 0 is mathematically FALSE!
    let x_param = WireExpr::Var(0);
    let y_local = WireExpr::Var(0); // Inside Let body, Var(0) is y!
    let ret_var = WireExpr::FreeVar("ret".into());
    let zero = WireExpr::ConstI64(0);
    let one = WireExpr::ConstI64(1);

    let req = WireExpr::Eq(Box::new(x_param), Box::new(zero.clone()));
    let ens = WireExpr::Eq(Box::new(ret_var), Box::new(zero.clone()));

    let body = WireExpr::Let(
        Box::new(one.clone()),
        Box::new(WireExpr::Ret(Box::new(y_local))),
    );

    let func = WireFunc::new(
        "bad_let",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![false], vec![req], vec![ens]);

    // 1. Full pipeline test (Tier 0 -> Tier 1 SMT -> Tier 3 Proof Emission)
    let mut driver = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");
    let full_res = LfProofEmitter::emit_function_proof(&mut driver, &func);
    println!("[Adversarial Bad Let Full Pipeline] Result: {full_res:?}");
    assert!(
        full_res.is_err(),
        "Tier 1 SMT VCgen MUST reject invalid program with postcondition violation!"
    );

    // 2. Verified emitter test (bypassing SMT)
    // After fixing subst_vacuous -> subst_vacuous_true and hardening derive_assign_seq_proof,
    // proof emission MUST fail closed because x appears in the intermediate condition!
    let verified_res = LfProofEmitter::emit_function_proof_verified(&func);
    println!("[Adversarial Bad Let Verified Emitter] Result: {verified_res:?}");
    assert!(
        verified_res.is_err(),
        "Verified emitter MUST reject invalid program where postcondition is violated across assignment!"
    );
    match verified_res.unwrap_err() {
        axiom_verify::VerificationError::Tier3ProofFailure { function_name, reason } => {
            assert_eq!(function_name, "bad_let");
            assert!(reason.contains("unable to derive sound LF proof"));
        }
        other => panic!("Expected Tier3ProofFailure, got {other:?}"),
    }
}

#[test]
fn test_adversarial_invalid_bundle_accepted_by_tcb() {
    // Demonstrates that forged/invalid certificates cannot be verified by axiom_tcb::verify_bundle:
    // 1. Proof emission fails closed:
    let x_param = WireExpr::Var(0);
    let y_local = WireExpr::Var(0);
    let ret_var = WireExpr::FreeVar("ret".into());
    let zero = WireExpr::ConstI64(0);
    let one = WireExpr::ConstI64(1);

    let req = WireExpr::Eq(Box::new(x_param), Box::new(zero.clone()));
    let ens = WireExpr::Eq(Box::new(ret_var), Box::new(zero.clone()));

    let body = WireExpr::Let(
        Box::new(one),
        Box::new(WireExpr::Ret(Box::new(y_local))),
    );

    let func = WireFunc::new(
        "bad_let_forge",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![false], vec![req], vec![ens]);

    let cert_res = LfProofEmitter::emit_function_proof_verified(&func);
    assert!(
        cert_res.is_err(),
        "Proof emission for invalid program must fail"
    );

    // 2. Standalone TCB verifier MUST reject forged bundle attempting to reference removed subst_vacuous
    let zero_e = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let one_e = Term::app(
        Term::con("nat_t"),
        Term::app(Term::con("pos_n"), Term::con("xH")),
    );
    let x_e = Term::app(Term::con("var"), Term::con("zero_n"));
    let forged_cert = axiom_tcb::ProofCertificate {
        target_function: "bad_let_forge".into(),
        precondition: Term::app(Term::app(Term::con("eq_f"), x_e.clone()), zero_e.clone()),
        postcondition: Term::app(
            Term::con("ret_post"),
            Term::lam(
                Type::con("expr"),
                Term::app(Term::app(Term::con("eq_f"), Term::var(0)), zero_e),
            ),
        ),
        program_term: Term::app(
            Term::app(
                Term::con("seq"),
                Term::app(Term::app(Term::con("assign"), Term::con("zero_n")), one_e),
            ),
            Term::app(Term::con("ret_stmt"), x_e),
        ),
        proof_term: Term::con("subst_vacuous"),
    };

    let module = WireModule {
        hash: [0x55; 32],
        decls: vec![WireDecl::Func(func)],
    };

    let keypair = KeyPair::from_seed([0x77; 32]);

    // 2a. BundleBuilder gate independently rejects forged certificate
    let builder_res = BundleBuilder::build_signed_tier3_bundle(
        &module,
        &keypair,
        Some(ManifestParams {
            manifest_id: Some("manifest_adversarial_forge".into()),
            max_gas_limit: Some(100_000),
            allowed_capabilities: vec![],
            resource_bounds: None,
            max_verification_latency_us: None,
        }),
        forged_cert.clone(),
    );
    assert!(
        builder_res.is_err(),
        "Bundle builder MUST reject forged certificate with unknown/invalid axiom"
    );

    // 2b. Standalone TCB verify_bundle independently rejects forged bundle JSON
    let payload = b"it2_forged_module_payload";
    let module_hash_str = format!("blake3:{}", blake3::hash(payload).to_hex());
    let th = axiom_tcb::compute_triple_commitment(
        &forged_cert.precondition,
        &forged_cert.program_term,
        &forged_cert.postcondition,
    )
    .unwrap();
    let pk_hex = keypair.public_key_hex();
    let unsigned_manifest = serde_json::json!({
        "@context": "https://axiom-lang.org/spec/v0.1/trust.jsonld",
        "manifest_id": "manifest_adversarial_forge",
        "trust_tier": 3,
        "max_gas_limit": 100_000,
        "allowed_capabilities": Vec::<String>::new(),
        "tcb_checker_version": "0.1.0",
        "author_public_key": pk_hex,
        "module_hash": module_hash_str,
        "formal_invariants": [{
            "function_name": "bad_let_forge",
            "precondition": format!("{:?}", forged_cert.precondition),
            "postcondition": format!("{:?}", forged_cert.postcondition),
            "required_tier": 3,
            "triple_hash": th
        }]
    });
    let canonical_bytes = axiom_tcb::manifest::canonical::canonicalize_json(&unsigned_manifest).unwrap();
    let signature = keypair.signing_key.sign(&canonical_bytes);
    let sig_hex = format!("ed25519:{}", hex::encode(signature.to_bytes()));

    let mut full_manifest = unsigned_manifest.clone();
    full_manifest
        .as_object_mut()
        .unwrap()
        .insert("signature".into(), serde_json::Value::String(sig_hex));

    let manifest: axiom_tcb::manifest::schema::HumanTrustManifest = serde_json::from_value(full_manifest).unwrap();

    let forged_bundle = axiom_tcb::bundle::CertificateBundle {
        wire_module: axiom_tcb::bundle::WireModuleSummary {
            module_hash: module_hash_str,
            module_bytes_hex: Some(hex::encode(payload)),
            observed_effects: vec!["pure".into()],
            claimed_gas: 42_000,
        },
        manifest,
        proof: Some(forged_cert),
        proofs: vec![],
    };

    let bundle_str = serde_json::to_string(&forged_bundle).unwrap();
    let report_res = verify_bundle(&bundle_str);
    println!("[Adversarial Forged Bundle TCB Result]: {report_res:?}");

    assert!(
        report_res.is_err(),
        "TCB MUST reject forged bundle referencing removed subst_vacuous"
    );
    match report_res.unwrap_err() {
        TcbError::UnknownConstant(c) => assert_eq!(c, "subst_vacuous"),
        other => panic!("Expected UnknownConstant('subst_vacuous'), got: {other:?}"),
    }
}

#[test]
fn test_adversarial_imp_trans_strictly_rejects_mismatched_premises() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    let zero_e = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let one_e = Term::app(
        Term::con("nat_t"),
        Term::app(Term::con("pos_n"), Term::con("xH")),
    );
    let p = Term::con("true_f");
    let q1 = Term::app(Term::app(Term::con("eq_f"), zero_e.clone()), zero_e);
    let q2 = Term::app(Term::app(Term::con("eq_f"), one_e.clone()), one_e);
    let r = Term::con("true_f");

    let h1_valid = Term::app(Term::con("imp_true_r"), q1.clone()); // provable (imp_f Q1 true_f)
    let h2_valid = Term::app(Term::con("imp_true_r"), q2.clone()); // provable (imp_f Q2 true_f)

    // Try to chain imp_trans P Q1 R where second premise is provable (imp_f Q2 R) with Q1 != Q2
    let mut bad_trans = Term::con("imp_trans");
    bad_trans = Term::app(bad_trans, q1.clone());
    bad_trans = Term::app(bad_trans, p.clone());
    bad_trans = Term::app(bad_trans, r.clone());
    bad_trans = Term::app(bad_trans, h1_valid);
    bad_trans = Term::app(bad_trans, h2_valid); // Mismatched! Expected imp_f P R, but got imp_f Q2 R

    let expected_type = Type::app(
        Type::con("provable"),
        Term::app(Term::app(Term::con("imp_f"), q1), r),
    );

    let res = check_type(&sig, &ctx, &bad_trans, &expected_type);
    println!("[imp_trans Mismatch Check]: {res:?}");
    assert!(
        res.is_err(),
        "TCB typechecker MUST strictly reject imp_trans with mismatched intermediate premises!"
    );
    match res.unwrap_err() {
        TcbError::TypeMismatch { .. } => {}
        other => panic!("Expected TypeMismatch, got {other:?}"),
    }
}

#[test]
fn test_adversarial_imp_subst_eq_strictly_rejects_mismatched_constants() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    let x = Term::app(Term::con("var"), Term::con("zero_n"));
    let c0 = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let c1 = Term::app(
        Term::con("nat_t"),
        Term::app(Term::con("pos_n"), Term::con("xH")),
    );

    // Valid eq_subst x c0 (λ z. eq_f z c0) has type:
    // provable (imp_f (and_f (eq_f x c0) (eq_f x c0)) (eq_f c0 c0))
    let pred = Term::lam(
        Type::con("expr"),
        Term::app(Term::app(Term::con("eq_f"), Term::var(0)), c0.clone()),
    );
    let proof = Term::app(
        Term::app(Term::app(Term::con("eq_subst"), x.clone()), c0.clone()),
        pred,
    );

    // Adversarially try to check against mismatched postcondition `eq_f c0 c1`
    let bad_expected = Type::app(
        Type::con("provable"),
        Term::app(
            Term::app(
                Term::con("imp_f"),
                Term::app(
                    Term::app(
                        Term::con("and_f"),
                        Term::app(Term::app(Term::con("eq_f"), x.clone()), c0.clone()),
                    ),
                    Term::app(Term::app(Term::con("eq_f"), x), c0.clone()),
                ),
            ),
            Term::app(Term::app(Term::con("eq_f"), c0), c1),
        ),
    );

    let res = check_type(&sig, &ctx, &proof, &bad_expected);
    println!("[eq_subst Mismatched Constant Check]: {res:?}");
    assert!(
        res.is_err(),
        "TCB typechecker MUST strictly reject eq_subst applied to mismatched constants!"
    );
    match res.unwrap_err() {
        TcbError::TypeMismatch { .. } => {}
        other => panic!("Expected TypeMismatch, got {other:?}"),
    }
}

#[test]
fn test_adversarial_invalid_assign_mut_rejected() {
    // fn bad_assign(x: i64) -> i64 req x == 0 ens ret == 0 { x = 1; ret x }
    let x_expr = WireExpr::Var(0);
    let ret_var = WireExpr::FreeVar("ret".into());
    let zero = WireExpr::ConstI64(0);
    let one = WireExpr::ConstI64(1);

    let req = WireExpr::Eq(Box::new(x_expr.clone()), Box::new(zero.clone()));
    let ens = WireExpr::Eq(Box::new(ret_var), Box::new(zero.clone()));

    let body = WireExpr::AssignMut(
        0,
        Box::new(one),
        Box::new(WireExpr::Ret(Box::new(x_expr))),
    );

    let func = WireFunc::new(
        "bad_assign",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![false], vec![req], vec![ens]);

    // Tier 1 SMT VCgen rejection
    let mut driver = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");
    let full_res = LfProofEmitter::emit_function_proof(&mut driver, &func);
    assert!(full_res.is_err(), "SMT VCgen must reject bad_assign");

    // Tier 3 verified emitter rejection
    let verified_res = LfProofEmitter::emit_function_proof_verified(&func);
    assert!(verified_res.is_err(), "Emitter must reject bad_assign proof synthesis");
    match verified_res.unwrap_err() {
        axiom_verify::VerificationError::Tier3ProofFailure { function_name, reason } => {
            assert_eq!(function_name, "bad_assign");
            assert!(reason.contains("unable to derive sound LF proof"));
        }
        other => panic!("Expected Tier3ProofFailure, got {other:?}"),
    }
}

#[test]
fn test_adversarial_subst_vacuous_eradicated_from_tcb_signature() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    for removed in [
        "subst_vacuous",
        "subst_vacuous_true",
        "subst_f",
        "le_zero",
        "le_one_succ",
    ] {
        assert!(
            sig.lookup_term(removed).is_none(),
            "{removed} MUST be completely absent from Σ_AXIOM"
        );
        let err = synthesize_type(&sig, &ctx, &Term::con(removed)).unwrap_err();
        assert_eq!(err, TcbError::UnknownConstant(removed.into()));
    }

    assert!(sig.lookup_term("hoare_let").is_some());
    assert!(sig.lookup_term("hoare_ret_true").is_some());
}

#[test]
fn test_adversarial_subst_vacuous_true_strictly_rejects_non_true_formulas() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    let x = Term::app(Term::con("var"), Term::con("zero_n"));
    let c0 = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let x_eq_0 = Term::app(Term::app(Term::con("eq_f"), x), c0.clone());

    let proof = Term::app(
        Term::app(Term::con("hoare_ret_true"), x_eq_0.clone()),
        c0.clone(),
    );

    let non_true_post = Term::app(
        Term::con("ret_post"),
        Term::lam(
            Type::con("expr"),
            Term::app(Term::app(Term::con("eq_f"), Term::var(0)), c0.clone()),
        ),
    );
    let bad_expected = Type::app(
        Type::app(
            Type::app(Type::con("triple"), x_eq_0),
            Term::app(Term::con("ret_stmt"), c0),
        ),
        non_true_post,
    );

    let res = check_type(&sig, &ctx, &proof, &bad_expected);
    assert!(
        res.is_err(),
        "TCB MUST reject hoare_ret_true when expected type requires non-true_f postcondition"
    );
    match res.unwrap_err() {
        TcbError::TypeMismatch { expected, found } => {
            assert!(expected.contains("ret_post") && found.contains("true_f"));
        }
        other => panic!("Expected TypeMismatch, got {other:?}"),
    }
}
