#![forbid(unsafe_code)]

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_verify::tier0::totality::{SmtTotalityChecker, TotalityStatus};
use axiom_verify::tier0::TotalityChecker;
use axiom_verify::tier1::{SmtError, Z3Config, Z3ProcessDriver};
use axiom_verify::tier3::emitter::LfProofEmitter;

#[test]
fn test_rev_tcb_006_smt_eof_crash_error_detection() {
    let mut driver = Z3ProcessDriver::new(Z3Config::default())
        .expect("Z3 solver must be discoverable");

    // Send (exit) to cleanly terminate Z3 and close its pipe
    let _ = driver.send_raw_command("(exit)");

    // Give process a moment to exit and close stdout
    std::thread::sleep(std::time::Duration::from_millis(50));

    // Subsequent query must detect EOF and return ProcessCrashed rather than hanging indefinitely
    let res = driver.check_sat_raw_script("(assert true)");
    assert!(res.is_err(), "Must return error on EOF/crash");
    match res.unwrap_err() {
        SmtError::ProcessCrashed { stderr, .. } => {
            assert!(
                stderr.contains("Unexpected EOF"),
                "Expected EOF error message, got: {stderr}"
            );
        }
        SmtError::IoError { .. } => {}
        other => panic!("Expected ProcessCrashed/IoError on EOF, got {other:?}"),
    }
}

#[test]
fn test_rev_tcb_007_persistent_z3_totality_checker_reuse() {
    // Construct two pure recursive functions to verify that totality checker reuses driver session
    let func1 = WireFunc::new(
        "rec_fn_1",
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
                "rec_fn_1".into(),
                vec![WireExpr::Sub(
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::ConstU64(1)),
                )],
            )),
        ),
    );

    let func2 = WireFunc::new(
        "rec_fn_2",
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
                "rec_fn_2".into(),
                vec![WireExpr::Sub(
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::ConstU64(1)),
                )],
            )),
        ),
    );

    let module = WireModule {
        hash: [0u8; 32],
        decls: vec![WireDecl::Func(func1), WireDecl::Func(func2)],
    };

    let checker = SmtTotalityChecker::new();
    let summary = checker.check_totality(&module).expect("Totality checking must succeed");
    assert_eq!(summary.functions.len(), 2);
    for (_name, report) in summary.functions {
        assert!(matches!(report.status, TotalityStatus::ProvenTotalWithMetric { .. }));
    }
}

#[test]
fn test_rev_tcb_011_emitter_sequential_proof_preserves_context_and_verifies_in_tcb() {
    // Construct a function with sequential statements: let _ = unit; return 0;
    // Sequential proof derivation must propagate intermediate postconditions soundly without true_f context erasure!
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
        "seq_sound",
        vec![],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![], vec![], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func)
        .expect("Tier 3 proof emission for sequential function must succeed without axiom_tautology");

    assert_eq!(cert.target_function, "seq_sound");

    // Verify proof term directly with TCB typechecker
    let sig = axiom_tcb::hoare::create_default_axiom_signature();
    let ctx = Vec::new();
    let expected_type = axiom_tcb::Type::app(
        axiom_tcb::Type::app(
            axiom_tcb::Type::app(
                axiom_tcb::Type::con("triple"),
                cert.precondition.clone(),
            ),
            cert.program_term.clone(),
        ),
        cert.postcondition.clone(),
    );

    let check_res = axiom_tcb::check_type(&sig, &ctx, &cert.proof_term, &expected_type);
    assert!(
        check_res.is_ok(),
        "TCB typechecker MUST certify the emitted sequential proof without axiom_tautology: {check_res:?}"
    );
}

#[test]
fn test_rev_tcb_011_emitter_let_binding_proof_verifies_in_tcb() {
    // Function with let binding: let x = 42; ret 0; ens ret == 0
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(
        Box::new(ret_var),
        Box::new(WireExpr::ConstI64(0)),
    );

    let body = WireExpr::Let(
        Box::new(WireExpr::ConstI64(42)),
        Box::new(WireExpr::Ret(Box::new(WireExpr::ConstI64(0)))),
    );

    let func = WireFunc::new(
        "let_binding_sound",
        vec![],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![], vec![], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func)
        .expect("Tier 3 proof emission for let-binding function must succeed with subst_vacuous");

    assert_eq!(cert.target_function, "let_binding_sound");

    let sig = axiom_tcb::hoare::create_default_axiom_signature();
    let ctx = Vec::new();
    let expected_type = axiom_tcb::Type::app(
        axiom_tcb::Type::app(
            axiom_tcb::Type::app(
                axiom_tcb::Type::con("triple"),
                cert.precondition.clone(),
            ),
            cert.program_term.clone(),
        ),
        cert.postcondition.clone(),
    );

    let check_res = axiom_tcb::check_type(&sig, &ctx, &cert.proof_term, &expected_type);
    assert!(
        check_res.is_ok(),
        "TCB typechecker MUST certify let-binding proof: {check_res:?}"
    );
}

#[test]
fn test_rev_tcb_011_emitter_assign_mut_proof_verifies_in_tcb() {
    // Function with mutable assignment: x = 10; ret 0; ens ret == 0
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(
        Box::new(ret_var),
        Box::new(WireExpr::ConstI64(0)),
    );

    let body = WireExpr::LetMut(
        Box::new(WireExpr::ConstI64(0)),
        Box::new(WireExpr::AssignMut(
            0,
            Box::new(WireExpr::ConstI64(10)),
            Box::new(WireExpr::Ret(Box::new(WireExpr::ConstI64(0)))),
        )),
    );

    let func = WireFunc::new(
        "assign_mut_sound",
        vec![],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![], vec![], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func)
        .expect("Tier 3 proof emission for assign_mut function must succeed with subst_vacuous");

    assert_eq!(cert.target_function, "assign_mut_sound");

    let sig = axiom_tcb::hoare::create_default_axiom_signature();
    let ctx = Vec::new();
    let expected_type = axiom_tcb::Type::app(
        axiom_tcb::Type::app(
            axiom_tcb::Type::app(
                axiom_tcb::Type::con("triple"),
                cert.precondition.clone(),
            ),
            cert.program_term.clone(),
        ),
        cert.postcondition.clone(),
    );

    let check_res = axiom_tcb::check_type(&sig, &ctx, &cert.proof_term, &expected_type);
    assert!(
        check_res.is_ok(),
        "TCB typechecker MUST certify assign_mut proof: {check_res:?}"
    );
}

#[test]
fn test_rev_tcb_011_emitter_preconditioned_seq_verifies_in_tcb() {
    // Function returning preconditioned parameter: req x == 0; unit; ret x; ens ret == 0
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
        "precond_ret_var_sound",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![false], vec![req], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func)
        .expect("Tier 3 proof emission for preconditioned seq function must succeed with imp_subst_eq");

    assert_eq!(cert.target_function, "precond_ret_var_sound");

    let sig = axiom_tcb::hoare::create_default_axiom_signature();
    let ctx = Vec::new();
    let expected_type = axiom_tcb::Type::app(
        axiom_tcb::Type::app(
            axiom_tcb::Type::app(
                axiom_tcb::Type::con("triple"),
                cert.precondition.clone(),
            ),
            cert.program_term.clone(),
        ),
        cert.postcondition.clone(),
    );

    let check_res = axiom_tcb::check_type(&sig, &ctx, &cert.proof_term, &expected_type);
    assert!(
        check_res.is_ok(),
        "TCB typechecker MUST certify preconditioned seq proof: {check_res:?}"
    );
}
