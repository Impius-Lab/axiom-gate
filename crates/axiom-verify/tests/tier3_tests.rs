//! Comprehensive Integration Tests for Tier 3 LF Proof Emitter & BundleBuilder

#![forbid(unsafe_code)]

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_tcb::hoare::create_default_axiom_signature;
use axiom_tcb::lf::syntax::{Term, Type};
use axiom_tcb::{check_type, verify_bundle, TcbError};
use axiom_verify::tier1::{Z3Config, Z3ProcessDriver};
use axiom_verify::tier3::{
    translate_expr_to_stmt, translate_expr_to_term, translate_formula, BundleBuilder, KeyPair,
    LfProofEmitter, ManifestParams,
};
use axiom_verify::VerificationError;
use std::time::Instant;

#[test]
fn test_lf_term_translation_primitives() {
    let zero_e = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let one_e = Term::app(
        Term::con("nat_t"),
        Term::app(Term::con("pos_n"), Term::con("xH")),
    );
    let two_e = Term::app(
        Term::con("nat_t"),
        Term::app(
            Term::con("pos_n"),
            Term::app(Term::con("xO"), Term::con("xH")),
        ),
    );
    let three_e = Term::app(
        Term::con("nat_t"),
        Term::app(
            Term::con("pos_n"),
            Term::app(Term::con("xI"), Term::con("xH")),
        ),
    );

    // 1. ConstUnit -> unit_t
    assert_eq!(
        translate_expr_to_term(&WireExpr::ConstUnit),
        Term::con("unit_t")
    );

    // 2. Binary bit-encoded naturals (SWM-018 injective O(log N) encoding)
    assert_eq!(translate_expr_to_term(&WireExpr::ConstI64(0)), zero_e);
    assert_eq!(translate_expr_to_term(&WireExpr::ConstI64(1)), one_e);
    assert_eq!(translate_expr_to_term(&WireExpr::ConstI64(2)), two_e);
    assert_eq!(translate_expr_to_term(&WireExpr::ConstI64(3)), three_e);
    assert_ne!(
        translate_expr_to_term(&WireExpr::ConstI64(17)),
        translate_expr_to_term(&WireExpr::ConstI64(18))
    );

    // 3. Distinct arithmetic operations (`add_t` != `sub_t` != `mul_t`)
    let add_expr = WireExpr::Add(
        Box::new(WireExpr::ConstI64(1)),
        Box::new(WireExpr::ConstI64(0)),
    );
    let sub_expr = WireExpr::Sub(
        Box::new(WireExpr::ConstI64(1)),
        Box::new(WireExpr::ConstI64(0)),
    );
    assert_eq!(
        translate_expr_to_term(&add_expr),
        Term::app(Term::app(Term::con("add_t"), one_e), zero_e)
    );
    assert_ne!(
        translate_expr_to_term(&add_expr),
        translate_expr_to_term(&sub_expr)
    );

    // 4. FreeVar("ret") -> HOAS bound variable Var(0)
    assert_eq!(
        translate_expr_to_term(&WireExpr::FreeVar("ret".into())),
        Term::var(0)
    );
}

#[test]
fn test_lf_formula_translation_relational() {
    let zero_e = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let one_e = Term::app(
        Term::con("nat_t"),
        Term::app(Term::con("pos_n"), Term::con("xH")),
    );

    // 1. Booleans
    assert_eq!(
        translate_formula(&WireExpr::ConstBool(true)),
        Term::con("true_f")
    );
    assert_eq!(
        translate_formula(&WireExpr::ConstBool(false)),
        Term::con("false_f")
    );

    // 2. Equality (==) -> eq_f
    let eq_expr = WireExpr::Eq(
        Box::new(WireExpr::FreeVar("ret".into())),
        Box::new(WireExpr::ConstI64(1)),
    );
    assert_eq!(
        translate_formula(&eq_expr),
        Term::app(Term::app(Term::con("eq_f"), Term::var(0)), one_e.clone())
    );

    // 3. Less than or equal (<=) -> le_f
    let le_expr = WireExpr::Le(
        Box::new(WireExpr::ConstI64(0)),
        Box::new(WireExpr::FreeVar("ret".into())),
    );
    assert_eq!(
        translate_formula(&le_expr),
        Term::app(Term::app(Term::con("le_f"), zero_e), Term::var(0))
    );

    // 4. Conjunction (&&) -> and_f
    let and_expr = WireExpr::Binary(
        "&&".into(),
        Box::new(WireExpr::ConstBool(true)),
        Box::new(eq_expr),
    );
    assert_eq!(
        translate_formula(&and_expr),
        Term::app(
            Term::app(Term::con("and_f"), Term::con("true_f")),
            Term::app(Term::app(Term::con("eq_f"), Term::var(0)), one_e)
        )
    );
}

#[test]
fn test_lf_stmt_translation_structure() {
    let zero_e = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let one_e = Term::app(
        Term::con("nat_t"),
        Term::app(Term::con("pos_n"), Term::con("xH")),
    );

    // 1. Ret(e) -> ret_stmt(e)
    let ret_one = WireExpr::Ret(Box::new(WireExpr::ConstI64(1)));
    assert_eq!(
        translate_expr_to_stmt(&ret_one),
        Term::app(Term::con("ret_stmt"), one_e.clone())
    );

    // 2. ConstUnit -> skip_t
    assert_eq!(
        translate_expr_to_stmt(&WireExpr::ConstUnit),
        Term::con("skip_t")
    );

    // 3. Gamma -> gamma C S1 S2
    let gamma = WireExpr::Gamma(
        Box::new(WireExpr::ConstBool(true)),
        Box::new(WireExpr::Ret(Box::new(WireExpr::ConstI64(1)))),
        Box::new(WireExpr::Ret(Box::new(WireExpr::ConstI64(0)))),
    );
    let expected_gamma = Term::app(
        Term::app(
            Term::app(Term::con("gamma"), Term::con("true_e")),
            Term::app(Term::con("ret_stmt"), one_e),
        ),
        Term::app(Term::con("ret_stmt"), zero_e.clone()),
    );
    assert_eq!(translate_expr_to_stmt(&gamma), expected_gamma);

    // 4. Block -> seq
    let block = WireExpr::Block(vec![
        WireExpr::ConstUnit,
        WireExpr::Ret(Box::new(WireExpr::ConstI64(0))),
    ]);
    let expected_block = Term::app(
        Term::app(Term::con("seq"), Term::con("skip_t")),
        Term::app(Term::con("ret_stmt"), zero_e),
    );
    assert_eq!(translate_expr_to_stmt(&block), expected_block);
}

#[test]
fn test_emit_hoare_ret_proof_verified_by_tcb() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // fn get_one() -> i64 ens ret == 1 { 1 }
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(
        Box::new(ret_var),
        Box::new(WireExpr::ConstI64(1)),
    );

    let func = WireFunc::new(
        "get_one",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::ConstI64(1),
    )
    .with_contracts(vec![], vec![], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func)
        .expect("Proof emission must succeed for verified get_one");

    assert_eq!(cert.target_function, "get_one");

    // Verify against expected LF type: triple Pre Program Post
    let expected_type = Type::app(
        Type::app(
            Type::app(Type::con("triple"), cert.precondition.clone()),
            cert.program_term.clone(),
        ),
        cert.postcondition.clone(),
    );

    let check_res = check_type(&sig, &ctx, &cert.proof_term, &expected_type);
    assert!(
        check_res.is_ok(),
        "TCB check_type MUST accept emitted proof: {:?}",
        check_res.err()
    );
}

#[test]
fn test_emit_hoare_gamma_branching_proof_verified_by_tcb() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // fn branch_choose(cond: bool) -> i64 ens ret >= 0 { if cond then 1 else 0 }
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Binary(
        ">=".into(),
        Box::new(ret_var),
        Box::new(WireExpr::ConstI64(0)),
    );

    let body = WireExpr::Gamma(
        Box::new(WireExpr::Var(0)),
        Box::new(WireExpr::Ret(Box::new(WireExpr::ConstI64(1)))),
        Box::new(WireExpr::Ret(Box::new(WireExpr::ConstI64(0)))),
    );

    let func = WireFunc::new(
        "branch_choose",
        vec!["bool".into()],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![false], vec![], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func)
        .expect("Proof emission must succeed for branch_choose");

    let expected_type = Type::app(
        Type::app(
            Type::app(Type::con("triple"), cert.precondition.clone()),
            cert.program_term.clone(),
        ),
        cert.postcondition.clone(),
    );

    assert!(check_type(&sig, &ctx, &cert.proof_term, &expected_type).is_ok());
}

#[test]
fn test_emit_hoare_seq_block_proof_verified_by_tcb() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // fn seq_block() -> i64 ens ret == 0 { unit; ret 0 }
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(
        Box::new(ret_var),
        Box::new(WireExpr::ConstI64(0)),
    );

    let body = WireExpr::Block(vec![
        WireExpr::ConstUnit,
        WireExpr::Ret(Box::new(WireExpr::ConstI64(0))),
    ]);

    let func = WireFunc::new(
        "seq_block",
        vec![],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![], vec![], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func)
        .expect("Proof emission must succeed for seq_block");

    let expected_type = Type::app(
        Type::app(
            Type::app(Type::con("triple"), cert.precondition.clone()),
            cert.program_term.clone(),
        ),
        cert.postcondition.clone(),
    );

    assert!(check_type(&sig, &ctx, &cert.proof_term, &expected_type).is_ok());
}

#[test]
fn test_unverified_function_rejected_before_proof_emission() {
    let mut prover = match Z3ProcessDriver::new(Z3Config::default()) {
        Ok(p) => p,
        Err(_) => {
            eprintln!("Skipping test: Z3 SMT solver not available on host");
            return;
        }
    };

    // fn faulty(x: i64) -> i64 req x > 0 ens ret < 0 { x }
    let x = WireExpr::Var(0);
    let ret_var = WireExpr::FreeVar("ret".into());
    let zero = WireExpr::ConstI64(0);

    let req = WireExpr::Binary(">".into(), Box::new(x.clone()), Box::new(zero.clone()));
    let ens = WireExpr::Binary("<".into(), Box::new(ret_var), Box::new(zero));

    let broken_func = WireFunc::new(
        "faulty",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        x,
    )
    .with_contracts(vec![false], vec![req], vec![ens]);

    let result = LfProofEmitter::emit_function_proof(&mut prover, &broken_func);
    assert!(
        matches!(result, Err(VerificationError::PostconditionViolation { .. })),
        "Unverified function violating contracts MUST be rejected before emitting proof"
    );
}

#[test]
fn test_build_signed_tier3_bundle_and_verify_tcb_sla() {
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(
        Box::new(ret_var),
        Box::new(WireExpr::ConstI64(1)),
    );

    let func = WireFunc::new(
        "compute_answer",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::ConstI64(1),
    )
    .with_contracts(vec![], vec![], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func).unwrap();

    let module = WireModule {
        hash: [77u8; 32],
        decls: vec![WireDecl::Func(func)],
    };

    let keypair = KeyPair::from_seed([101u8; 32]);
    let bundle = BundleBuilder::build_signed_tier3_bundle(
        &module,
        &keypair,
        Some(ManifestParams {
            manifest_id: Some("manifest_test_001".into()),
            max_gas_limit: Some(500_000),
            allowed_capabilities: vec![],
            resource_bounds: None,
            max_verification_latency_us: None,
        }),
        cert,
    )
    .expect("Building signed Tier 3 bundle must succeed");

    assert_eq!(bundle.manifest.trust_tier, 3);
    assert_eq!(bundle.manifest.manifest_id, "manifest_test_001");
    assert!(bundle.proof.is_some());

    // Serialize and test verify_bundle latency SLA (< 1.5 ms over 50 iterations)
    let bundle_str = serde_json::to_string(&bundle).unwrap();
    let iters = 50;
    let start = Instant::now();
    for _ in 0..iters {
        let report = verify_bundle(&bundle_str).unwrap();
        assert_eq!(report.status, "VERIFIED");
        assert_eq!(report.trust_tier, 3);
    }
    let elapsed = start.elapsed();
    let per_verification = elapsed / iters;
    println!("Tier 3 bundle verification average latency: {per_verification:?}");
    if !cfg!(debug_assertions) {
        assert!(
            per_verification.as_micros() < 1500,
            "Tier 3 bundle verification MUST complete in < 1.5 ms (was {per_verification:?})"
        );
    } else {
        assert!(
            per_verification.as_micros() < 10_000,
            "Tier 3 bundle verification MUST complete in < 10 ms in debug mode (was {per_verification:?})"
        );
    }
}

#[test]
fn test_tampered_proof_rejected_by_tcb() {
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(
        Box::new(ret_var),
        Box::new(WireExpr::ConstI64(1)),
    );

    let func = WireFunc::new(
        "tamper_target",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::ConstI64(1),
    )
    .with_contracts(vec![], vec![], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func).unwrap();
    let module = WireModule {
        hash: [88u8; 32],
        decls: vec![WireDecl::Func(func)],
    };
    let keypair = KeyPair::from_seed([102u8; 32]);

    let mut bundle = BundleBuilder::build_signed_tier3_bundle(&module, &keypair, None, cert).unwrap();

    // Tamper with the proof term: replace with dummy non-proof term
    bundle.proof.as_mut().unwrap().proof_term = Term::con("unit_t");

    let tampered_str = serde_json::to_string(&bundle).unwrap();
    let res = verify_bundle(&tampered_str);
    assert!(
        matches!(res, Err(TcbError::TypeMismatch { .. })),
        "TCB MUST reject tampered proof with TypeMismatch: {res:?}"
    );
}

#[test]
fn test_tampered_manifest_signature_rejected_by_tcb() {
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(
        Box::new(ret_var),
        Box::new(WireExpr::ConstI64(1)),
    );

    let func = WireFunc::new(
        "sig_target",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::ConstI64(1),
    )
    .with_contracts(vec![], vec![], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func).unwrap();
    let module = WireModule {
        hash: [99u8; 32],
        decls: vec![WireDecl::Func(func)],
    };
    let keypair = KeyPair::from_seed([103u8; 32]);

    let mut bundle = BundleBuilder::build_signed_tier3_bundle(&module, &keypair, None, cert).unwrap();

    // Tamper with signature: mutate bytes
    let mut sig = bundle.manifest.signature.clone();
    if sig.ends_with('0') {
        sig.replace_range(sig.len() - 1.., "1");
    } else {
        sig.replace_range(sig.len() - 1.., "0");
    }
    bundle.manifest.signature = sig;

    let tampered_str = serde_json::to_string(&bundle).unwrap();
    let res = verify_bundle(&tampered_str);
    assert!(
        matches!(res, Err(TcbError::SignatureVerificationFailed)),
        "TCB MUST reject tampered signature with SignatureVerificationFailed: {res:?}"
    );
}

#[test]
fn test_capability_escalation_rejected_by_tcb() {
    let func = WireFunc::new(
        "escalate",
        vec![],
        "unit",
        vec!["pure".into()],
        WireExpr::ConstUnit,
    );

    let cert = LfProofEmitter::emit_function_proof_verified(&func).unwrap();
    let module = WireModule {
        hash: [111u8; 32],
        decls: vec![WireDecl::Func(func)],
    };
    let keypair = KeyPair::from_seed([104u8; 32]);

    let mut bundle = BundleBuilder::build_signed_tier3_bundle(&module, &keypair, None, cert).unwrap();

    // Claim unauthorized effect 'net' without manifest grant
    bundle.wire_module.observed_effects.push("net".into());

    let bundle_str = serde_json::to_string(&bundle).unwrap();
    let res = verify_bundle(&bundle_str);
    assert!(
        matches!(res, Err(TcbError::CapabilityEscalation { .. })),
        "TCB MUST reject unauthorized capability escalation: {res:?}"
    );
}

#[test]
fn test_gas_limit_exceeded_rejected_by_tcb() {
    let func = WireFunc::new(
        "gas_hog",
        vec![],
        "unit",
        vec!["pure".into()],
        WireExpr::ConstUnit,
    );

    let cert = LfProofEmitter::emit_function_proof_verified(&func).unwrap();
    let module = WireModule {
        hash: [122u8; 32],
        decls: vec![WireDecl::Func(func)],
    };
    let keypair = KeyPair::from_seed([105u8; 32]);

    let mut bundle = BundleBuilder::build_signed_tier3_bundle(
        &module,
        &keypair,
        Some(ManifestParams {
            max_gas_limit: Some(50_000),
            ..Default::default()
        }),
        cert,
    )
    .unwrap();

    // Claim more gas than allowed
    bundle.wire_module.claimed_gas = 100_000;

    let bundle_str = serde_json::to_string(&bundle).unwrap();
    let res = verify_bundle(&bundle_str);
    assert!(
        matches!(res, Err(TcbError::GasLimitExceeded { .. })),
        "TCB MUST reject gas limit excess: {res:?}"
    );
}
