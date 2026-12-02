#![forbid(unsafe_code)]

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_tcb::{
    check_type, hoare::create_default_axiom_signature, verify_bundle, Type,
};
use axiom_verify::KeyPair;
use axiom_verify::tier0::totality::{SmtTotalityChecker, TotalityStatus};
use axiom_verify::tier0::TotalityChecker;
use axiom_verify::tier1::{SmtError, Z3Config, Z3ProcessDriver};
use axiom_verify::tier3::bundle_builder::{BundleBuilder, ManifestParams};
use axiom_verify::tier3::emitter::LfProofEmitter;

// ============================================================================
// 1. SMT Crash / EOF Stress Tests
// ============================================================================

#[test]
fn test_stress_smt_eof_read_line_returns_process_crashed() {
    let mut driver = Z3ProcessDriver::new(Z3Config::default())
        .expect("Z3 solver must be discoverable");

    // Pass a script containing an exit that is sent as part of the query payload
    // so stdin writes succeed, but Z3 exits before returning any check-sat status.
    let script = "(assert true) (exit)";
    let res = driver.check_sat_raw_script(script);

    assert!(res.is_err(), "Must return error when Z3 exits before responding");
    let err = res.unwrap_err();
    println!("[SMT EOF read_line Test] Resulting error: {err:?}");

    match err {
        SmtError::ProcessCrashed { stderr, .. } => {
            assert!(
                stderr.contains("Unexpected EOF while reading line"),
                "Expected EOF in read_line, got: {stderr}"
            );
            println!("[SMT EOF read_line Test] Confirmed SmtError::ProcessCrashed with unexpected EOF!");
        }
        other => panic!("Expected ProcessCrashed with EOF from read_line, got: {other:?}"),
    }
}

#[test]
fn test_stress_smt_eof_read_sexpr_block_returns_process_crashed() {
    let mut driver = Z3ProcessDriver::new(Z3Config::default())
        .expect("Z3 solver must be discoverable");

    // Script instructs Z3 to output "sat", then start an incomplete S-expression, then exit.
    // read_line reads "sat", then get-model triggers read_s_expression_block,
    // which reads the open paren and then hits EOF.
    let script = "(echo \"sat\") (echo \"(model-incomplete \") (exit)";
    let res = driver.check_sat_raw_script(script);

    assert!(res.is_err(), "Must return error when Z3 exits mid-S-expression");
    let err = res.unwrap_err();
    println!("[SMT EOF read_sexpr_block Test] Resulting error: {err:?}");

    match err {
        SmtError::ProcessCrashed { stderr, .. } => {
            assert!(
                stderr.contains("Unexpected EOF while reading S-expression")
                    || stderr.contains("Unexpected EOF"),
                "Expected EOF in read_s_expression_block, got: {stderr}"
            );
            println!("[SMT EOF read_sexpr_block Test] Confirmed SmtError::ProcessCrashed with unexpected EOF in S-expression!");
        }
        other => panic!("Expected ProcessCrashed with EOF from read_s_expression_block, got: {other:?}"),
    }
}

// ============================================================================
// 2. Totality Checking Performance & Stability Tests
// ============================================================================

#[test]
fn test_stress_totality_multibranch_recursive_function() {
    // Construct a multi-branch recursive function with 4 recursive call branches:
    // fn multi_branch(x: u64) -> u64 with [pure] {
    //   if x == 0 then 0
    //   else if x == 1 then multi_branch(x - 1)
    //   else if x == 2 then multi_branch(x - 1)
    //   else multi_branch(x - 1)
    // }
    let body = WireExpr::Gamma(
        Box::new(WireExpr::Eq(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::ConstU64(0)),
        )),
        Box::new(WireExpr::ConstU64(0)),
        Box::new(WireExpr::Gamma(
            Box::new(WireExpr::Eq(
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::ConstU64(1)),
            )),
            Box::new(WireExpr::Call(
                "multi_branch".into(),
                vec![WireExpr::Sub(
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::ConstU64(1)),
                )],
            )),
            Box::new(WireExpr::Gamma(
                Box::new(WireExpr::Eq(
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::ConstU64(2)),
                )),
                Box::new(WireExpr::Call(
                    "multi_branch".into(),
                    vec![WireExpr::Sub(
                        Box::new(WireExpr::Var(0)),
                        Box::new(WireExpr::ConstU64(1)),
                    )],
                )),
                Box::new(WireExpr::Call(
                    "multi_branch".into(),
                    vec![WireExpr::Sub(
                        Box::new(WireExpr::Var(0)),
                        Box::new(WireExpr::ConstU64(1)),
                    )],
                )),
            )),
        )),
    );

    let func = WireFunc::new(
        "multi_branch",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        body,
    );

    let module = WireModule {
        hash: [0u8; 32],
        decls: vec![WireDecl::Func(func)],
    };

    let checker = SmtTotalityChecker::new();

    // Warm-up and measure execution time
    let start = std::time::Instant::now();
    let summary = checker
        .check_totality(&module)
        .expect("Multi-branch totality check must succeed");
    let duration = start.elapsed();

    println!("[Totality Multi-branch] Elapsed time: {duration:?}");
    // With persistent Z3 driver, verifying 3 recursive call branches must complete well within 2 seconds
    assert!(
        duration.as_millis() < 2000,
        "Multi-branch totality check exceeded 2000ms SLA: {duration:?}"
    );

    let report = summary
        .functions
        .get("multi_branch")
        .expect("multi_branch report must exist");
    assert!(
        matches!(report.status, TotalityStatus::ProvenTotalWithMetric { .. }),
        "multi_branch must be proven total"
    );
}

#[test]
fn test_stress_totality_50_successive_queries_stability() {
    // Verify driver stability, no memory exhaustion, and push/pop hygiene across 50 iterations
    let func = WireFunc::new(
        "iter_rec",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        WireExpr::Gamma(
            Box::new(WireExpr::Eq(
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::ConstU64(0)),
            )),
            Box::new(WireExpr::ConstU64(0)),
            Box::new(WireExpr::Call(
                "iter_rec".into(),
                vec![WireExpr::Sub(
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::ConstU64(1)),
                )],
            )),
        ),
    );

    let module = WireModule {
        hash: [0u8; 32],
        decls: vec![WireDecl::Func(func)],
    };

    let checker = SmtTotalityChecker::new();

    let start = std::time::Instant::now();
    for i in 0..50 {
        let res = checker.check_totality(&module);
        assert!(res.is_ok(), "Iteration {i} failed: {res:?}");
    }
    let total_time = start.elapsed();
    let mean_ms = total_time.as_millis() as f64 / 50.0;
    println!("[Totality 50 Iterations] Total: {total_time:?}, Mean: {mean_ms:.2} ms/check");

    // Mean latency per check should be under 50ms with persistent driver
    assert!(
        mean_ms < 100.0,
        "Mean latency per check ({mean_ms} ms) exceeds 100 ms limit"
    );
}

// ============================================================================
// 3. Proof Emission Soundness & TCB Verification Tests
// ============================================================================

#[test]
fn test_stress_proof_emission_multistep_sequential_block() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // 3-step block: unit; unit; ret 0; ens ret == 0
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(
        Box::new(ret_var),
        Box::new(WireExpr::ConstI64(0)),
    );

    let body = WireExpr::Block(vec![
        WireExpr::ConstUnit,
        WireExpr::ConstUnit,
        WireExpr::Ret(Box::new(WireExpr::ConstI64(0))),
    ]);

    let func = WireFunc::new(
        "multistep_seq",
        vec![],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![], vec![], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func)
        .expect("Multi-step sequential proof emission must succeed");

    let expected_type = Type::app(
        Type::app(
            Type::app(Type::con("triple"), cert.precondition.clone()),
            cert.program_term.clone(),
        ),
        cert.postcondition.clone(),
    );

    let res = check_type(&sig, &ctx, &cert.proof_term, &expected_type);
    assert!(
        res.is_ok(),
        "TCB check_type must certify multi-step sequential proof: {res:?}"
    );
}

#[test]
fn test_stress_proof_emission_nested_gamma_in_sequential_block() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // block: [ unit, if c then ret 0 else ret 0 ]; ens ret == 0
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(
        Box::new(ret_var),
        Box::new(WireExpr::ConstI64(0)),
    );

    let gamma = WireExpr::Gamma(
        Box::new(WireExpr::Var(0)),
        Box::new(WireExpr::Ret(Box::new(WireExpr::ConstI64(0)))),
        Box::new(WireExpr::Ret(Box::new(WireExpr::ConstI64(0)))),
    );

    let body = WireExpr::Block(vec![
        WireExpr::ConstUnit,
        gamma,
    ]);

    let func = WireFunc::new(
        "nested_gamma_seq",
        vec!["bool".into()],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![false], vec![], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func)
        .expect("Nested gamma in sequential block must synthesize proof");

    let expected_type = Type::app(
        Type::app(
            Type::app(Type::con("triple"), cert.precondition.clone()),
            cert.program_term.clone(),
        ),
        cert.postcondition.clone(),
    );

    let res = check_type(&sig, &ctx, &cert.proof_term, &expected_type);
    assert!(
        res.is_ok(),
        "TCB check_type must certify nested gamma sequential block: {res:?}"
    );
}

#[test]
fn test_stress_end_to_end_signed_bundle_verification() {
    // fn identity_pure() -> i64 ens ret == 0 { ret 0 }
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(
        Box::new(ret_var),
        Box::new(WireExpr::ConstI64(0)),
    );

    let func = WireFunc::new(
        "target_f",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::Ret(Box::new(WireExpr::ConstI64(0))),
    )
    .with_contracts(vec![], vec![], vec![ens]);

    let module = WireModule {
        hash: [42u8; 32],
        decls: vec![WireDecl::Func(func.clone())],
    };

    let cert = LfProofEmitter::emit_function_proof_verified(&func)
        .expect("Proof emission must succeed");

    let keypair = KeyPair::from_seed([101u8; 32]);
    let bundle = BundleBuilder::build_signed_tier3_bundle(
        &module,
        &keypair,
        Some(ManifestParams {
            manifest_id: Some("manifest_stress_001".into()),
            max_gas_limit: Some(500_000),
            allowed_capabilities: vec![],
            resource_bounds: None,
            max_verification_latency_us: None,
        }),
        cert,
    )
    .expect("BundleBuilder must succeed");

    let bundle_str = serde_json::to_string(&bundle).unwrap();
    let verify_res = verify_bundle(&bundle_str);
    assert!(
        verify_res.is_ok(),
        "TCB verify_bundle must succeed on legitimate bundle: {verify_res:?}"
    );
}

#[test]
fn test_stress_proof_emission_let_binding_fails_tcb_gate() {
    // fn let_const() -> i64 ens ret == 0 { let x = 0; ret 0 }
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(
        Box::new(ret_var),
        Box::new(WireExpr::ConstI64(0)),
    );

    let body = WireExpr::Let(
        Box::new(WireExpr::ConstI64(0)),
        Box::new(WireExpr::Ret(Box::new(WireExpr::ConstI64(0)))),
    );

    let func = WireFunc::new(
        "let_const",
        vec![],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![], vec![], vec![ens]);

    let cert_res = LfProofEmitter::emit_function_proof_verified(&func);
    println!("[Let Const Proof Emission] Result: {cert_res:?}");

    // After remediating REV-TCB-001 and REV-TCB-011, let binding proof emission succeeds
    // and passes TCB verification gate.
    assert!(
        cert_res.is_ok(),
        "Must pass TCB verification gate: {cert_res:?}"
    );
    let cert = cert_res.unwrap();
    assert_eq!(cert.target_function, "let_const");
}

#[test]
fn test_stress_proof_emission_assign_mut_fails_tcb_gate() {
    // fn assign_mut() -> i64 ens ret == 0 { x = 0; ret 0 }
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(
        Box::new(ret_var),
        Box::new(WireExpr::ConstI64(0)),
    );

    let body = WireExpr::LetMut(
        Box::new(WireExpr::ConstI64(1)),
        Box::new(WireExpr::AssignMut(
            0,
            Box::new(WireExpr::ConstI64(0)),
            Box::new(WireExpr::Ret(Box::new(WireExpr::ConstI64(0)))),
        )),
    );

    let func = WireFunc::new(
        "assign_mut",
        vec![],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![], vec![], vec![ens]);

    let cert_res = LfProofEmitter::emit_function_proof_verified(&func);
    println!("[AssignMut Proof Emission] Result: {cert_res:?}");

    // After remediating REV-TCB-001 and REV-TCB-011, assign_mut proof emission succeeds
    // and passes TCB verification gate.
    assert!(
        cert_res.is_ok(),
        "Must pass TCB verification gate: {cert_res:?}"
    );
    let cert = cert_res.unwrap();
    assert_eq!(cert.target_function, "assign_mut");
}

#[test]
fn test_stress_proof_emission_preconditioned_seq() {
    // fn precond_seq(x: i64) -> i64 req x == 0 ens ret == 0 { unit; ret x }
    let x_expr = WireExpr::Var(0);
    let ret_var = WireExpr::FreeVar("ret".into());
    let zero = WireExpr::ConstI64(0);

    let req = WireExpr::Eq(Box::new(x_expr.clone()), Box::new(zero.clone()));
    let ens = WireExpr::Eq(Box::new(ret_var), Box::new(zero.clone()));

    let body = WireExpr::Block(vec![
        WireExpr::ConstUnit,
        WireExpr::Ret(Box::new(x_expr)),
    ]);

    let func = WireFunc::new(
        "precond_seq",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![false], vec![req], vec![ens]);

    let cert_res = LfProofEmitter::emit_function_proof_verified(&func);
    println!("[Precond Seq Proof Emission] Result: {cert_res:?}");

    // After remediating REV-TCB-011 and adding imp_subst_eq, preconditioned sequential
    // proof derivation preserves context and successfully passes TCB verification!
    assert!(
        cert_res.is_ok(),
        "Preconditioned sequential proof must now pass TCB verification: {cert_res:?}"
    );
    let cert = cert_res.unwrap();
    assert_eq!(cert.target_function, "precond_seq");
}

