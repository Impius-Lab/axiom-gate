#![forbid(unsafe_code)]

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_verify::error::{ERR_EFFECT_ROW_VIOLATION, ERR_MISSING_CAPABILITY, ERR_NON_TERMINATING_PURE_FN};
use axiom_verify::tier0::{
    CapabilityChecker, EffectChecker, SmtTotalityChecker, StandardCapabilityChecker,
    StandardEffectChecker, Tier0Checker, TotalityChecker, TotalityStatus,
};
use std::time::Instant;

fn dummy_module(func: WireFunc) -> WireModule {
    WireModule {
        hash: [0u8; 32],
        decls: vec![WireDecl::Func(func)],
    }
}

#[test]
fn test_pure_function_with_arithmetic_passes() {
    let func = WireFunc::new(
        "add_pure",
        vec!["u64".into(), "u64".into()],
        "u64",
        vec!["pure".into()],
        WireExpr::Add(Box::new(WireExpr::Var(1)), Box::new(WireExpr::Var(0))),
    );

    let module = dummy_module(func);
    let effect_checker = StandardEffectChecker::new();
    let summary = effect_checker.check_effects(&module).expect("Pure arithmetic must pass");

    assert!(summary.functions.get("add_pure").unwrap().is_pure);
}

#[test]
fn test_pure_function_calling_io_rejected_with_e0301() {
    let func = WireFunc::new(
        "print_impure",
        vec!["u64".into()],
        "unit",
        vec!["pure".into()],
        WireExpr::DialectOp {
            dialect: "io".into(),
            op: "print".into(),
            args: vec![WireExpr::Var(0)],
            attrs: vec![],
        },
    );

    let module = dummy_module(func);
    let effect_checker = StandardEffectChecker::new();
    let err = effect_checker.check_effects(&module).expect_err("IO inside pure must fail");

    assert_eq!(err.error_code(), ERR_EFFECT_ROW_VIOLATION);
    let diag = err.to_diagnostic_graph();
    assert_eq!(diag.error_code, ERR_EFFECT_ROW_VIOLATION);
    assert_eq!(diag.status, "VERIFICATION_FAILED");
}

#[test]
fn test_scoped_region_alloc_discharged_at_boundary() {
    let body = WireExpr::RegionScope(
        "r1".into(),
        Box::new(WireExpr::Block(vec![
            WireExpr::RegionAlloc("r1".into(), "Cell".into(), vec![WireExpr::ConstU64(42)]),
            WireExpr::ConstU64(100),
        ])),
    );

    let func = WireFunc::new(
        "region_scratchpad",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        body,
    );

    let module = dummy_module(func);
    let effect_checker = StandardEffectChecker::new();
    let summary = effect_checker
        .check_effects(&module)
        .expect("Scoped region allocation should be discharged");

    let report = summary.functions.get("region_scratchpad").unwrap();
    assert!(report.is_pure);
    assert_eq!(report.discharged_regions, vec!["r1"]);
}

#[test]
fn test_privileged_effect_missing_capability_rejected_with_e0302() {
    let func = WireFunc::new(
        "read_file_unauthorized",
        vec!["u64".into()],
        "u64",
        vec!["fs".into()],
        WireExpr::ConstU64(0),
    );

    let module = dummy_module(func);
    let cap_checker = StandardCapabilityChecker::new();
    let err = cap_checker
        .check_capabilities(&module, None)
        .expect_err("Privileged effect without capability must fail");

    assert_eq!(err.error_code(), ERR_MISSING_CAPABILITY);
    let diag = err.to_diagnostic_graph();
    assert_eq!(diag.error_code, ERR_MISSING_CAPABILITY);
}

#[test]
fn test_privileged_effect_authorized_by_parameter_cap_passes() {
    let func = WireFunc::new(
        "read_file_authorized",
        vec!["u64".into(), "Cap<\"fs\">".into()],
        "u64",
        vec!["fs".into()],
        WireExpr::ConstU64(0),
    );

    let module = dummy_module(func);
    let cap_checker = StandardCapabilityChecker::new();
    let summary = cap_checker
        .check_capabilities(&module, None)
        .expect("Held Cap<fs> parameter must authorize fs effect");

    let report = summary.functions.get("read_file_authorized").unwrap();
    assert!(report.is_authorized);
}

#[test]
fn test_privileged_effect_authorized_by_manifest_passes() {
    let func = WireFunc::new(
        "network_call_manifest",
        vec!["u64".into()],
        "u64",
        vec!["net".into()],
        WireExpr::ConstU64(0),
    );

    let module = dummy_module(func);
    let cap_checker = StandardCapabilityChecker::new();
    let allowed = vec!["net".to_string()];
    let summary = cap_checker
        .check_capabilities(&module, Some(&allowed))
        .expect("Manifest allowed_capabilities must authorize effect");

    let report = summary.functions.get("network_call_manifest").unwrap();
    assert!(report.is_authorized);
}

#[test]
fn test_pure_non_terminating_recursion_rejected_with_e0303() {
    // Non-decreasing recursion: f(n) = f(n)
    let body = WireExpr::Call("divergent".into(), vec![WireExpr::Var(0)]);
    let func = WireFunc::new(
        "divergent",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        body,
    );

    let module = dummy_module(func);
    let checker = SmtTotalityChecker::new();
    let err = checker.check_totality(&module).expect_err("Non-decreasing recursion must fail");

    assert_eq!(err.error_code(), ERR_NON_TERMINATING_PURE_FN);
}

#[test]
fn test_pure_well_founded_recursion_passes_z3() {
    // Decreasing recursion: f(n) = if n <= 0 then 0 else f(n - 1)
    let cond = WireExpr::Le(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstU64(0)));
    let then_b = WireExpr::ConstU64(0);
    let else_b = WireExpr::Call(
        "countdown".into(),
        vec![WireExpr::Sub(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::ConstU64(1)),
        )],
    );

    let body = WireExpr::Gamma(Box::new(cond), Box::new(then_b), Box::new(else_b));
    let func = WireFunc::new(
        "countdown",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        body,
    );

    let module = dummy_module(func);
    let checker = SmtTotalityChecker::new();
    let summary = checker
        .check_totality(&module)
        .expect("Decreasing well-founded recursion must pass");

    let report = summary.functions.get("countdown").unwrap();
    assert!(report.is_pure);
    assert!(report.is_recursive);
    assert!(matches!(report.status, TotalityStatus::ProvenTotalWithMetric { .. }));
}

#[test]
fn test_tier0_performance_latency_sla() {
    let mut exprs = Vec::new();
    for i in 0..1000 {
        exprs.push(WireExpr::Add(
            Box::new(WireExpr::ConstU64(i)),
            Box::new(WireExpr::ConstU64(i + 1)),
        ));
    }

    let func = WireFunc::new(
        "sla_test",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        WireExpr::Block(exprs),
    );

    let module = dummy_module(func);
    let tier0 = Tier0Checker::new();

    let start = Instant::now();
    let report = tier0
        .verify_module(&module, None)
        .expect("Tier 0 check must pass");
    let elapsed = start.elapsed();

    assert_eq!(report.status, "PASSED");
    assert!(
        elapsed.as_millis() < 500,
        "Tier 0 verification took {elapsed:?}, expected < 500 ms"
    );
}
