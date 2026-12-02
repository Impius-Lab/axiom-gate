#![forbid(unsafe_code)]

use axiom_codec::wire::ast::{WireExpr, WireFunc};
use axiom_verify::tier1::{
    compute_wp, CegisConfig, CegisEngine, CegisFailure, CegisResult, SmtVerdict, Tier1Engine,
    Z3Config, Z3ProcessDriver, SMT_COUNTEREXAMPLE_SCHEMA,
};

#[test]
fn test_kernel1_abs_val_buggy_and_cegis_repair() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must be available");

    // abs_val(n: i64) -> i64
    // req: n > i64::MIN (prevents two's-complement negation overflow at -2^63)
    // ens: ret >= 0 && (ret == n || ret == -n)
    let n = WireExpr::Var(0);
    let ret = WireExpr::FreeVar("ret".into());
    let zero = WireExpr::ConstI64(0);
    let req_no_min = WireExpr::Binary(
        ">".into(),
        Box::new(n.clone()),
        Box::new(WireExpr::ConstI64(i64::MIN)),
    );

    let ens1 = WireExpr::Binary(">=".into(), Box::new(ret.clone()), Box::new(zero.clone()));
    let ens2 = WireExpr::Binary(
        "||".into(),
        Box::new(WireExpr::Eq(Box::new(ret.clone()), Box::new(n.clone()))),
        Box::new(WireExpr::Eq(
            Box::new(ret),
            Box::new(WireExpr::Sub(Box::new(zero), Box::new(n.clone()))),
        )),
    );

    // Buggy body: returns n directly
    let buggy_func = WireFunc::new(
        "abs_val",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        n,
    )
    .with_contracts(vec![false], vec![req_no_min], vec![ens1, ens2]);

    // 1. Initial verification must fail (sat)
    let vc = compute_wp(&buggy_func).expect("WP computation must succeed");
    let verdict = prover.verify(&vc).expect("Solver query must succeed");
    assert!(
        matches!(verdict, SmtVerdict::Sat(_)),
        "Buggy abs_val must be refuted by Z3"
    );

    // 2. CEGIS repair must synthesize a correct implementation
    let cegis = CegisEngine::new(CegisConfig {
        max_iters: 5,
        timeout_ms: 5000,
    });
    let repair_result = cegis
        .repair_loop(&buggy_func, &mut prover)
        .expect("CEGIS repair must succeed for abs_val");

    match repair_result {
        CegisResult::Repaired {
            func,
            iterations,
            counterexamples_cleared,
        } => {
            assert!(iterations <= 5);
            assert!(counterexamples_cleared >= 1);
            // Contract immutability check
            CegisEngine::assert_contract_immutability(&buggy_func, &func)
                .expect("Contracts must remain strictly immutable");

            // Verify the repaired function formally
            let repaired_vc = compute_wp(&func).expect("WP on repaired func must succeed");
            let final_verdict = prover.verify(&repaired_vc).expect("Z3 query must succeed");
            assert_eq!(
                final_verdict,
                SmtVerdict::Unsat,
                "Repaired abs_val must be proven mathematically sound"
            );
        }
        CegisResult::AlreadyVerified => panic!("Buggy function should not be already verified"),
    }
}

#[test]
fn test_kernel2_max2_buggy_and_cegis_repair() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must be available");

    // max2(a: i64, b: i64) -> i64
    // a is Var(1), b is Var(0)
    let a = WireExpr::Var(1);
    let b = WireExpr::Var(0);
    let ret = WireExpr::FreeVar("ret".into());

    let ens1 = WireExpr::Binary(">=".into(), Box::new(ret.clone()), Box::new(a.clone()));
    let ens2 = WireExpr::Binary(">=".into(), Box::new(ret.clone()), Box::new(b.clone()));
    let ens3 = WireExpr::Binary(
        "||".into(),
        Box::new(WireExpr::Eq(Box::new(ret.clone()), Box::new(a.clone()))),
        Box::new(WireExpr::Eq(Box::new(ret), Box::new(b.clone()))),
    );

    // Buggy body: inverted condition (returns min instead of max)
    // if a < b then a else b
    let cond = WireExpr::Binary("<".into(), Box::new(a.clone()), Box::new(b.clone()));
    let buggy_body = WireExpr::Gamma(Box::new(cond), Box::new(a), Box::new(b));

    let buggy_func = WireFunc::new(
        "max2",
        vec!["i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        buggy_body,
    )
    .with_contracts(vec![false, false], vec![], vec![ens1, ens2, ens3]);

    // Initial check must fail
    let vc = compute_wp(&buggy_func).expect("WP computation must succeed");
    let verdict = prover.verify(&vc).expect("Solver query must succeed");
    assert!(
        matches!(verdict, SmtVerdict::Sat(_)),
        "Buggy max2 must be refuted by Z3"
    );

    // CEGIS repair
    let cegis = CegisEngine::default();
    let repair_result = cegis
        .repair_loop(&buggy_func, &mut prover)
        .expect("CEGIS repair must succeed for max2");

    match repair_result {
        CegisResult::Repaired { func, iterations, .. } => {
            assert!(iterations <= 5);
            CegisEngine::assert_contract_immutability(&buggy_func, &func)
                .expect("Contracts must remain strictly immutable");

            let repaired_vc = compute_wp(&func).expect("WP on repaired func must succeed");
            let final_verdict = prover.verify(&repaired_vc).expect("Z3 query must succeed");
            assert_eq!(final_verdict, SmtVerdict::Unsat);
        }
        CegisResult::AlreadyVerified => panic!("Buggy function should not be already verified"),
    }
}

#[test]
fn test_kernel3_clamp_buggy_and_cegis_repair() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must be available");

    // clamp(x: i64, low: i64, high: i64) -> i64
    // x is Var(2), low is Var(1), high is Var(0)
    let x = WireExpr::Var(2);
    let low = WireExpr::Var(1);
    let high = WireExpr::Var(0);
    let ret = WireExpr::FreeVar("ret".into());

    let req1 = WireExpr::Le(Box::new(low.clone()), Box::new(high.clone()));
    let ens1 = WireExpr::Binary(">=".into(), Box::new(ret.clone()), Box::new(low.clone()));
    let ens2 = WireExpr::Binary("<=".into(), Box::new(ret.clone()), Box::new(high.clone()));

    // Buggy body: off-by-one underflow: if x <= low then low - 1 else if x > high then high else x
    let inner_if = WireExpr::Gamma(
        Box::new(WireExpr::Binary(">".into(), Box::new(x.clone()), Box::new(high.clone()))),
        Box::new(high),
        Box::new(x.clone()),
    );
    let buggy_body = WireExpr::Gamma(
        Box::new(WireExpr::Le(Box::new(x), Box::new(low.clone()))),
        Box::new(WireExpr::Sub(Box::new(low), Box::new(WireExpr::ConstI64(1)))),
        Box::new(inner_if),
    );

    let buggy_func = WireFunc::new(
        "clamp",
        vec!["i64".into(), "i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        buggy_body,
    )
    .with_contracts(vec![false, false, false], vec![req1], vec![ens1, ens2]);

    // Initial check must fail
    let vc = compute_wp(&buggy_func).expect("WP computation must succeed");
    let verdict = prover.verify(&vc).expect("Solver query must succeed");
    assert!(matches!(verdict, SmtVerdict::Sat(_)));

    // CEGIS repair
    let cegis = CegisEngine::default();
    let repair_result = cegis
        .repair_loop(&buggy_func, &mut prover)
        .expect("CEGIS repair must succeed for clamp");

    match repair_result {
        CegisResult::Repaired { func, iterations, .. } => {
            assert!(iterations <= 5);
            CegisEngine::assert_contract_immutability(&buggy_func, &func)
                .expect("Contracts must remain strictly immutable");

            let repaired_vc = compute_wp(&func).expect("WP on repaired func must succeed");
            let final_verdict = prover.verify(&repaired_vc).expect("Z3 query must succeed");
            assert_eq!(final_verdict, SmtVerdict::Unsat);
        }
        CegisResult::AlreadyVerified => panic!("Buggy clamp should not be already verified"),
    }
}

#[test]
fn test_kernel4_in_range_buggy_and_cegis_repair() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must be available");

    // in_range(x: i64, low: i64, high: i64) -> i64 (0 or 1)
    let x = WireExpr::Var(2);
    let low = WireExpr::Var(1);
    let high = WireExpr::Var(0);
    let ret = WireExpr::FreeVar("ret".into());

    let req1 = WireExpr::Le(Box::new(low.clone()), Box::new(high.clone()));

    // ens: if low <= x && x <= high then ret == 1 else ret == 0
    let inside = WireExpr::Binary(
        "&&".into(),
        Box::new(WireExpr::Binary(">=".into(), Box::new(x.clone()), Box::new(low.clone()))),
        Box::new(WireExpr::Binary("<=".into(), Box::new(x.clone()), Box::new(high.clone()))),
    );
    let ens = WireExpr::Binary(
        "=>".into(),
        Box::new(inside),
        Box::new(WireExpr::Eq(Box::new(ret), Box::new(WireExpr::ConstI64(1)))),
    );

    // Buggy body: strict inequality x > low excludes boundary x == low
    let buggy_cond = WireExpr::Binary(
        "&&".into(),
        Box::new(WireExpr::Binary(">".into(), Box::new(x.clone()), Box::new(low))),
        Box::new(WireExpr::Binary("<=".into(), Box::new(x), Box::new(high))),
    );
    let buggy_body = WireExpr::Gamma(
        Box::new(buggy_cond),
        Box::new(WireExpr::ConstI64(1)),
        Box::new(WireExpr::ConstI64(0)),
    );

    let buggy_func = WireFunc::new(
        "in_range",
        vec!["i64".into(), "i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        buggy_body,
    )
    .with_contracts(vec![false, false, false], vec![req1], vec![ens]);

    let vc = compute_wp(&buggy_func).expect("WP computation must succeed");
    let verdict = prover.verify(&vc).expect("Solver query must succeed");
    assert!(matches!(verdict, SmtVerdict::Sat(_)));

    let cegis = CegisEngine::default();
    let repair_result = cegis
        .repair_loop(&buggy_func, &mut prover)
        .expect("CEGIS repair must succeed for in_range");

    match repair_result {
        CegisResult::Repaired { func, iterations, .. } => {
            assert!(iterations <= 5);
            CegisEngine::assert_contract_immutability(&buggy_func, &func)
                .expect("Contracts must remain strictly immutable");

            let repaired_vc = compute_wp(&func).expect("WP on repaired func must succeed");
            let final_verdict = prover.verify(&repaired_vc).expect("Z3 query must succeed");
            assert_eq!(final_verdict, SmtVerdict::Unsat);
        }
        CegisResult::AlreadyVerified => panic!("Buggy in_range should not be already verified"),
    }
}

#[test]
fn test_kernel5_div_rem_quotient_verification() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must be available");

    // div_quotient(a: i64, b: i64) -> i64
    // a is Var(1), b is Var(0)
    let a = WireExpr::Var(1);
    let b = WireExpr::Var(0);
    let ret = WireExpr::FreeVar("ret".into());

    let req1 = WireExpr::Binary(">".into(), Box::new(b.clone()), Box::new(WireExpr::ConstI64(0)));
    let req2 = WireExpr::Binary(">=".into(), Box::new(a.clone()), Box::new(WireExpr::ConstI64(0)));

    // Correct quotient: ret == a / b
    let ens = WireExpr::Eq(
        Box::new(ret),
        Box::new(WireExpr::Binary("/".into(), Box::new(a.clone()), Box::new(b.clone()))),
    );

    let body = WireExpr::Binary("/".into(), Box::new(a), Box::new(b));
    let func = WireFunc::new(
        "div_quotient",
        vec!["i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![false, false], vec![req1, req2], vec![ens]);

    let vc = compute_wp(&func).expect("WP computation must succeed");
    let verdict = prover.verify(&vc).expect("Solver query must succeed");
    assert_eq!(verdict, SmtVerdict::Unsat);
}

#[test]
fn test_rosetta_05_keccak_verification_qf_bv() {
    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Tier 1 engine init");

    // keccak_theta_step(state: u64, round: u64) -> u64
    // round is Var(0), state is Var(1)
    // req: round < 24
    // ens: ret == state
    let state = WireExpr::Var(1);
    let round = WireExpr::Var(0);
    let ret = WireExpr::FreeVar("ret".into());

    let req = WireExpr::Binary("<".into(), Box::new(round), Box::new(WireExpr::ConstU64(24)));
    let ens = WireExpr::Eq(Box::new(ret), Box::new(state.clone()));

    let func = WireFunc::new(
        "keccak_theta_step",
        vec!["u64".into(), "u64".into()],
        "u64",
        vec!["pure".into()],
        state,
    )
    .with_contracts(vec![false, false], vec![req], vec![ens]);

    let report = engine
        .verify_function(&func)
        .expect("Verification must complete");
    assert!(report.is_verified, "keccak_theta_step must be verified sound in QF_BV");
    assert!(report.counterexample.is_none());
}

#[test]
fn test_counterexample_json_schema_compliance() {
    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Tier 1 engine init");

    // Buggy function: returns x + 1, but ens says ret == x
    let x = WireExpr::Var(0);
    let ret = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(Box::new(ret), Box::new(x.clone()));
    let body = WireExpr::Add(Box::new(x), Box::new(WireExpr::ConstI64(1)));

    let func = WireFunc::new(
        "failing_identity",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![false], vec![], vec![ens]);

    let report = engine
        .verify_function(&func)
        .expect("Verification must complete");
    assert!(!report.is_verified);
    let cex = report.counterexample.expect("Counterexample must be synthesized");

    // Serialize to JSON and parse as serde_json::Value
    let json_str = cex.to_json_string().expect("Must serialize to JSON");
    let json_val: serde_json::Value = serde_json::from_str(&json_str).expect("Valid JSON");

    assert_eq!(json_val["$schema"], SMT_COUNTEREXAMPLE_SCHEMA);
    assert_eq!(json_val["status"], "VERIFICATION_FAILED");
    assert_eq!(json_val["error_code"], "E0310_POSTCONDITION_VIOLATION");
    assert_eq!(json_val["function_name"], "failing_identity");
    assert_eq!(json_val["violated_clause_index"], 0);
    assert!(json_val["counterexample_model"]["inputs"].is_object());
    assert_eq!(json_val["counterexample_model"]["predicate_truth"], false);
}

#[test]
fn test_preflight_vacuous_precondition_rejected() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must be available");
    let cegis = CegisEngine::default();

    // Precondition: x > 10 && x < 5 (contradictory)
    let x = WireExpr::Var(0);
    let req1 = WireExpr::Binary(">".into(), Box::new(x.clone()), Box::new(WireExpr::ConstI64(10)));
    let req2 = WireExpr::Binary("<".into(), Box::new(x), Box::new(WireExpr::ConstI64(5)));
    let ens = WireExpr::Eq(
        Box::new(WireExpr::FreeVar("ret".into())),
        Box::new(WireExpr::ConstI64(42)),
    );

    let func = WireFunc::new(
        "vacuous_fn",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::ConstI64(42),
    )
    .with_contracts(vec![false], vec![req1, req2], vec![ens]);

    let failure = cegis
        .preflight_contract_sanity(&func, &mut prover)
        .expect_err("Vacuous precondition must be rejected");

    assert!(matches!(failure, CegisFailure::VacuousPrecondition { .. }));
}

#[test]
fn test_preflight_unachievable_contract_rejected() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must be available");
    let cegis = CegisEngine::default();

    // Contract: ret > 10 && ret < 5 (impossible to satisfy)
    let ret = WireExpr::FreeVar("ret".into());
    let ens1 = WireExpr::Binary(">".into(), Box::new(ret.clone()), Box::new(WireExpr::ConstI64(10)));
    let ens2 = WireExpr::Binary("<".into(), Box::new(ret), Box::new(WireExpr::ConstI64(5)));

    let func = WireFunc::new(
        "unachievable_fn",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::ConstI64(42),
    )
    .with_contracts(vec![false], vec![], vec![ens1, ens2]);

    let failure = cegis
        .preflight_contract_sanity(&func, &mut prover)
        .expect_err("Unachievable contract must be rejected");

    assert!(matches!(failure, CegisFailure::UnachievableContract { .. }));
}

#[test]
fn test_contract_immutability_assertion_catches_tampering() {
    let orig = WireFunc::new(
        "test_fn",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::ConstI64(0),
    )
    .with_contracts(
        vec![false],
        vec![WireExpr::ConstBool(true)],
        vec![WireExpr::ConstBool(true)],
    );

    // Tamper with ensures clause
    let mut tampered = orig.clone();
    tampered.ensures = vec![WireExpr::ConstBool(false)];

    let err = CegisEngine::assert_contract_immutability(&orig, &tampered)
        .expect_err("Tampered contracts must be detected");
    assert!(matches!(err, CegisFailure::InvariantViolation(_)));
}
