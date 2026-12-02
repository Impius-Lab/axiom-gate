#![forbid(unsafe_code)]

use axiom_codec::wire::ast::{WireExpr, WireFunc};
use axiom_tcb::lf::syntax::{Term, Type};
use axiom_tcb::{
    check_type, hoare::create_default_axiom_signature, synthesize_type, verify_bundle, TcbError,
};
use axiom_verify::tier1::smt::{Z3Config, Z3ProcessDriver};
use axiom_verify::tier3::emitter::LfProofEmitter;
use axiom_verify::tier3::KeyPair;
use ed25519_dalek::Signer;

#[test]
fn test_adversarial_subst_vacuous_true_type_sort_violations() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // hoare_ret_true : Π(P : formula). Π(e : expr). triple P (ret_stmt e) true_f
    // 1. Attempt to pass expr `nat_t zero_n` as first argument P (expected formula)
    let zero_e = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let bad_sort_arg0 = Term::app(Term::con("hoare_ret_true"), zero_e);
    let syn_res0 = synthesize_type(&sig, &ctx, &bad_sort_arg0);
    assert!(
        syn_res0.is_err(),
        "TCB must reject expr passed to formula parameter"
    );
    match syn_res0.unwrap_err() {
        TcbError::TypeMismatch { expected, found } => {
            assert!(expected.contains("formula") && found.contains("expr"));
        }
        other => panic!("Expected TypeMismatch, got {other:?}"),
    }

    // 2. Attempt to pass formula `false_f` as second argument e (expected expr)
    let bad_sort_arg1 = Term::app(
        Term::app(Term::con("hoare_ret_true"), Term::con("true_f")),
        Term::con("false_f"),
    );
    let syn_res1 = synthesize_type(&sig, &ctx, &bad_sort_arg1);
    assert!(
        syn_res1.is_err(),
        "TCB must reject formula passed to expr parameter"
    );
    match syn_res1.unwrap_err() {
        TcbError::TypeMismatch { expected, found } => {
            assert!(expected.contains("expr") && found.contains("formula"));
        }
        other => panic!("Expected TypeMismatch, got {other:?}"),
    }
}

#[test]
fn test_adversarial_subst_vacuous_true_cannot_prove_consequence_of_false_or_arbitrary_p() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    let zero_e = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let valid_proof = Term::app(
        Term::app(Term::con("hoare_ret_true"), Term::con("true_f")),
        zero_e.clone(),
    );

    // 1. Try to claim valid_proof proves false_f precondition triple
    let bad_expected_false = Type::app(
        Type::app(
            Type::app(Type::con("triple"), Term::con("false_f")),
            Term::app(Term::con("ret_stmt"), zero_e.clone()),
        ),
        Term::con("true_f"),
    );
    let res_false = check_type(&sig, &ctx, &valid_proof, &bad_expected_false);
    assert!(
        matches!(res_false, Err(TcbError::TypeMismatch { .. })),
        "TCB must reject hoare_ret_true checking against mismatched precondition"
    );

    // 2. Try to claim valid_proof proves false_f postcondition
    let bad_expected_post = Type::app(
        Type::app(
            Type::app(Type::con("triple"), Term::con("true_f")),
            Term::app(Term::con("ret_stmt"), zero_e),
        ),
        Term::con("false_f"),
    );
    let res_target = check_type(&sig, &ctx, &valid_proof, &bad_expected_post);
    assert!(
        matches!(res_target, Err(TcbError::TypeMismatch { .. })),
        "TCB must reject hoare_ret_true checking against false_f postcondition"
    );
}

#[test]
fn test_adversarial_subst_vacuous_true_imp_trans_cannot_forge_falsehood() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    let x = Term::app(Term::con("var"), Term::con("zero_n"));
    let zero = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let one = Term::app(
        Term::con("nat_t"),
        Term::app(Term::con("pos_n"), Term::con("xH")),
    );

    // Premise 1: imp_true_r (x == 0) : provable (imp_f (x == 0) true_f)
    let x_eq_0 = Term::app(Term::app(Term::con("eq_f"), x.clone()), zero);
    let x_eq_1 = Term::app(Term::app(Term::con("eq_f"), x), one);
    let h1 = Term::app(Term::con("imp_true_r"), x_eq_0.clone());
    let h2 = Term::app(Term::con("imp_refl"), Term::con("true_f"));

    // Valid imp_trans chain: provable (imp_f (x == 0) true_f)
    let mut trans_proof = Term::con("imp_trans");
    trans_proof = Term::app(trans_proof, x_eq_0.clone());
    trans_proof = Term::app(trans_proof, Term::con("true_f"));
    trans_proof = Term::app(trans_proof, Term::con("true_f"));
    trans_proof = Term::app(trans_proof, h1);
    trans_proof = Term::app(trans_proof, h2);

    let _syn_ty = synthesize_type(&sig, &ctx, &trans_proof).expect("Chaining should be well-typed");

    // Attacker wants to assert this proves: provable (imp_f (x == 0) (x == 1))
    let forged_goal = Type::app(
        Type::con("provable"),
        Term::app(Term::app(Term::con("imp_f"), x_eq_0), x_eq_1),
    );

    let check_res = check_type(&sig, &ctx, &trans_proof, &forged_goal);
    match check_res.unwrap_err() {
        TcbError::TypeMismatch { expected, found } => {
            assert!(expected.contains("eq_f") && found.contains("true_f"));
        }
        other => panic!("Expected TypeMismatch, got {other:?}"),
    }
}

#[test]
fn test_adversarial_mutated_assignment_matrix_fail_closed() {
    // Matrix of adversarial mutating programs to verify fail-closed behavior:
    // 1. bad_assign_nonzero: req x == 5, x = 6, ens ret == 5
    // 2. bad_assign_zero_to_one: req x == 0, x = 1, ens ret == 0
    // 3. bad_let_mut_reassign: req true, let mut x = 0, x = 1, ens ret == 0

    // Test Case 1: bad_assign_nonzero
    {
        let x_expr = WireExpr::Var(0);
        let ret_var = WireExpr::FreeVar("ret".into());
        let five = WireExpr::ConstI64(5);
        let six = WireExpr::ConstI64(6);

        let req = WireExpr::Eq(Box::new(x_expr.clone()), Box::new(five.clone()));
        let ens = WireExpr::Eq(Box::new(ret_var), Box::new(five));

        let body = WireExpr::AssignMut(
            0,
            Box::new(six),
            Box::new(WireExpr::Ret(Box::new(x_expr))),
        );

        let func = WireFunc::new(
            "bad_assign_nonzero",
            vec!["i64".into()],
            "i64",
            vec!["pure".into()],
            body,
        )
        .with_contracts(vec![false], vec![req], vec![ens]);

        let verified_res = LfProofEmitter::emit_function_proof_verified(&func);
        match verified_res.unwrap_err() {
            axiom_verify::VerificationError::Tier3ProofFailure { function_name, reason } => {
                assert_eq!(function_name, "bad_assign_nonzero");
                assert!(reason.contains("unable to derive sound LF proof"));
            }
            other => panic!("Expected Tier3ProofFailure, got {other:?}"),
        }
    }

    // Test Case 2: bad_assign_zero_to_one
    {
        let x_expr = WireExpr::Var(0);
        let ret_var = WireExpr::FreeVar("ret".into());
        let zero = WireExpr::ConstI64(0);
        let one = WireExpr::ConstI64(1);

        let req = WireExpr::Eq(Box::new(x_expr.clone()), Box::new(zero.clone()));
        let ens = WireExpr::Eq(Box::new(ret_var), Box::new(zero));

        let body = WireExpr::AssignMut(
            0,
            Box::new(one),
            Box::new(WireExpr::Ret(Box::new(x_expr))),
        );

        let func = WireFunc::new(
            "bad_assign_zero_to_one",
            vec!["i64".into()],
            "i64",
            vec!["pure".into()],
            body,
        )
        .with_contracts(vec![false], vec![req], vec![ens]);

        let verified_res = LfProofEmitter::emit_function_proof_verified(&func);
        match verified_res.unwrap_err() {
            axiom_verify::VerificationError::Tier3ProofFailure { function_name, reason } => {
                assert_eq!(function_name, "bad_assign_zero_to_one");
                assert!(reason.contains("unable to derive sound LF proof"));
            }
            other => panic!("Expected Tier3ProofFailure, got {other:?}"),
        }
    }

    // Test Case 3: bad_let_mut_reassign
    {
        let x_expr = WireExpr::Var(0);
        let ret_var = WireExpr::FreeVar("ret".into());
        let zero = WireExpr::ConstI64(0);
        let one = WireExpr::ConstI64(1);

        let req = WireExpr::ConstBool(true);
        let ens = WireExpr::Eq(Box::new(ret_var), Box::new(zero.clone()));

        // let mut x = 0; x = 1; ret x
        let body = WireExpr::LetMut(
            Box::new(zero),
            Box::new(WireExpr::AssignMut(
                0,
                Box::new(one),
                Box::new(WireExpr::Ret(Box::new(x_expr))),
            )),
        );

        let func = WireFunc::new(
            "bad_let_mut_reassign",
            vec!["i64".into()],
            "i64",
            vec!["pure".into()],
            body,
        )
        .with_contracts(vec![false], vec![req], vec![ens]);

        let mut driver = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");
        assert!(LfProofEmitter::emit_function_proof(&mut driver, &func).is_err());
        assert!(LfProofEmitter::emit_function_proof_verified(&func).is_err());
    }
}

#[test]
fn test_adversarial_forged_hoare_assign_tampered_state_rejected_by_tcb() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    let x = Term::app(Term::con("var"), Term::con("zero_n"));
    let zero = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let one = Term::app(
        Term::con("nat_t"),
        Term::app(Term::con("pos_n"), Term::con("xH")),
    );

    // Valid hoare_ret_imp (x == 0) one (λr. r == 1) ... cannot be checked against postcondition (λr. r == 0)!
    let pred_one = Term::lam(
        Type::con("expr"),
        Term::app(Term::app(Term::con("eq_f"), Term::var(0)), one.clone()),
    );
    let pred_zero = Term::lam(
        Type::con("expr"),
        Term::app(Term::app(Term::con("eq_f"), Term::var(0)), zero.clone()),
    );
    let p_pre = Term::app(Term::app(Term::con("eq_f"), x), zero);
    let h_imp = Term::app(Term::app(Term::con("eq_refl"), p_pre.clone()), one.clone());

    let valid_ret_proof = Term::app(
        Term::app(
            Term::app(
                Term::app(Term::con("hoare_ret_imp"), p_pre.clone()),
                one.clone(),
            ),
            pred_one,
        ),
        h_imp,
    );

    let bad_expected = Type::app(
        Type::app(
            Type::app(Type::con("triple"), p_pre),
            Term::app(Term::con("ret_stmt"), one),
        ),
        Term::app(Term::con("ret_post"), pred_zero),
    );

    let check_res = check_type(&sig, &ctx, &valid_ret_proof, &bad_expected);
    assert!(
        matches!(check_res, Err(TcbError::TypeMismatch { .. })),
        "TCB typechecker MUST reject forged postcondition mismatch: {check_res:?}"
    );
}

#[test]
fn test_adversarial_bundle_tampered_assignment_rejected_by_tcb() {
    // Forging a complete signed certificate bundle claiming { x == 0 } x = 1; ret x { ret == 0 }
    let x_trm = Term::app(Term::con("var"), Term::con("zero_n"));
    let zero_trm = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let one_trm = Term::app(
        Term::con("nat_t"),
        Term::app(Term::con("pos_n"), Term::con("xH")),
    );

    let forged_cert = axiom_tcb::ProofCertificate {
        target_function: "forged_assign".into(),
        precondition: Term::app(Term::app(Term::con("eq_f"), x_trm.clone()), zero_trm.clone()),
        postcondition: Term::app(
            Term::con("ret_post"),
            Term::lam(
                axiom_tcb::Type::con("expr"),
                Term::app(Term::app(Term::con("eq_f"), Term::var(0)), zero_trm),
            ),
        ),
        program_term: Term::app(
            Term::app(
                Term::con("seq"),
                Term::app(Term::app(Term::con("assign"), Term::con("zero_n")), one_trm),
            ),
            Term::app(Term::con("ret_stmt"), x_trm),
        ),
        // Forged proof term attempting to supply hoare_skip as the whole proof
        proof_term: Term::app(Term::con("hoare_skip"), Term::con("true_f")),
    };

    let keypair = KeyPair::from_seed([0x88; 32]);
    let payload = b"it3_forged_assign_payload";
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
        "manifest_id": "manifest_adversarial_tamper",
        "trust_tier": 3,
        "max_gas_limit": 100_000,
        "allowed_capabilities": Vec::<String>::new(),
        "tcb_checker_version": "0.1.0",
        "author_public_key": pk_hex,
        "module_hash": module_hash_str,
        "formal_invariants": [{
            "function_name": "forged_assign",
            "precondition": format!("{:?}", forged_cert.precondition),
            "postcondition": format!("{:?}", forged_cert.postcondition),
            "required_tier": 3,
            "triple_hash": th
        }]
    });

    let canonical_bytes = axiom_tcb::manifest::canonical::canonicalize_json(&unsigned_manifest).unwrap();
    let signature = keypair.signing_key.sign(&canonical_bytes);
    let sig_hex = format!("ed25519:{}", hex::encode(signature.to_bytes()));

    let mut full_manifest = unsigned_manifest;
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
            claimed_gas: 50_000,
        },
        manifest,
        proof: Some(forged_cert),
        proofs: vec![],
    };

    let bundle_str = serde_json::to_string(&forged_bundle).unwrap();
    let report_res = verify_bundle(&bundle_str);
    println!("[Adversarial Tampered Bundle TCB Result]: {report_res:?}");

    assert!(
        report_res.is_err(),
        "TCB MUST reject forged bundle with invalid proof term"
    );
    match report_res.unwrap_err() {
        TcbError::TypeMismatch { .. } => {}
        other => panic!("Expected TypeMismatch, got {other:?}"),
    }
}
