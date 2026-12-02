#![forbid(unsafe_code)]

use axiom_codec::wire::ast::{WireExpr, WireFunc};
use axiom_verify::tier1::counterexample::ConcreteVal;
use axiom_verify::tier1::smt::{Z3Config, Z3ProcessDriver};
use axiom_verify::tier2::{
    ConcolicConfig, ConcolicEngine, DstConfig, DstEngine, FaultKind, FaultSchedule,
    SimulationOutcome, SplitMix64, VirtualClock,
};

#[test]
fn test_splitmix64_reproducibility_and_range() {
    let mut rng1 = SplitMix64::new(42);
    let mut rng2 = SplitMix64::new(42);

    for _ in 0..100 {
        assert_eq!(rng1.next_u64(), rng2.next_u64());
    }

    let mut rng3 = SplitMix64::new(999);
    for _ in 0..100 {
        let v = rng3.gen_range_i64(-50, 50);
        assert!((-50..50).contains(&v));
    }
}

#[test]
fn test_virtual_clock_monotonic_advance() {
    let mut clock = VirtualClock::new();
    assert_eq!(clock.current_tick(), 0);
    assert_eq!(clock.tick(), 1);
    assert_eq!(clock.advance(10), 11);
    assert_eq!(clock.current_tick(), 11);
}

#[test]
fn test_fault_schedule_deterministic_generation() {
    let sched1 = FaultSchedule::generate_deterministic(1337, 500, 10);
    let sched2 = FaultSchedule::generate_deterministic(1337, 500, 10);
    assert_eq!(sched1.point_faults, sched2.point_faults);
}

#[test]
fn test_dst_engine_10_000_deterministic_runs() {
    // abs_val(n: i64) -> i64
    let n = WireExpr::Var(0);
    let zero = WireExpr::ConstI64(0);
    let cond = WireExpr::Binary("<".into(), Box::new(n.clone()), Box::new(zero.clone()));
    let then_b = WireExpr::Unary("-".into(), Box::new(n.clone()));
    let else_b = n;
    let body = WireExpr::Gamma(Box::new(cond), Box::new(then_b), Box::new(else_b));

    let func = WireFunc::new("abs_val", vec!["i64".into()], "i64", vec!["pure".into()], body);

    let engine = DstEngine::new(DstConfig::default());
    let inputs = vec![ConcreteVal::I64(-42)];

    // Verify 10,000 runs produce identical trace BLAKE3 digests
    let is_reproducible = engine.verify_determinism_reproducibility(&func, &inputs, 12345, 10_000);
    assert!(is_reproducible, "10,000 runs on identical seed must produce 100% identical BLAKE3 digests");
}

#[test]
fn test_dst_engine_gas_exhaustion_fault_injection() {
    let body = WireExpr::Add(
        Box::new(WireExpr::ConstI64(1)),
        Box::new(WireExpr::ConstI64(2)),
    );
    let func = WireFunc::new("add", vec![], "i64", vec!["pure".into()], body);

    // Limit gas to 1 so execution exhausts gas
    let engine = DstEngine::new(DstConfig {
        gas_limit: 1,
        ..Default::default()
    });

    let report = engine.run_simulation(&func, &[], 1, &FaultSchedule::new());
    assert!(matches!(
        report.outcome,
        SimulationOutcome::FaultInjected {
            fault: FaultKind::GasExhaustion,
            ..
        }
    ));
}

#[test]
fn test_dst_engine_bit_flip_divergence() {
    let body = WireExpr::ConstI64(100);
    let func = WireFunc::new("const100", vec![], "i64", vec!["pure".into()], body);

    let engine = DstEngine::default();
    let clean_report = engine.run_simulation(&func, &[], 1, &FaultSchedule::new());

    // Schedule a bit flip at tick 1
    let schedule = FaultSchedule::new().with_point_fault(1, FaultKind::BitFlip);
    let flipped_report = engine.run_simulation(&func, &[], 1, &schedule);

    assert_ne!(clean_report.blake3_digest, flipped_report.blake3_digest);
    assert_eq!(clean_report.outcome, SimulationOutcome::Success(ConcreteVal::I64(100)));
    assert_eq!(flipped_report.outcome, SimulationOutcome::Success(ConcreteVal::I64(101)));
}

#[test]
fn test_concolic_fuzzing_abs_val_branch_coverage() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must be available");

    // abs_val(n: i64) -> i64
    let n = WireExpr::Var(0);
    let zero = WireExpr::ConstI64(0);
    let cond = WireExpr::Binary("<".into(), Box::new(n.clone()), Box::new(zero.clone()));
    let then_b = WireExpr::Unary("-".into(), Box::new(n.clone()));
    let else_b = n;
    let body = WireExpr::Gamma(Box::new(cond), Box::new(then_b), Box::new(else_b));

    let func = WireFunc::new("abs_val", vec!["i64".into()], "i64", vec!["pure".into()], body);

    let concolic = ConcolicEngine::new(ConcolicConfig {
        max_iterations: 10,
        target_coverage: 100,
        solver_timeout_ms: 2000,
    });

    let report = concolic.fuzz_with_prover(&func, &mut prover).expect("Concolic fuzzing must succeed");

    assert_eq!(report.total_branches, 2);
    assert_eq!(report.covered_branches, 2);
    assert_eq!(report.coverage_ratio, 1.0);
    assert!(report.uncovered_branch_names.is_empty());
}

#[test]
fn test_concolic_fuzzing_clamp_multi_branch_coverage() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must be available");

    // clamp(val: i64, min_v: i64, max_v: i64) -> i64
    // val is Var(2), min_v is Var(1), max_v is Var(0)
    let val = WireExpr::Var(2);
    let min_v = WireExpr::Var(1);
    let max_v = WireExpr::Var(0);

    let cond1 = WireExpr::Binary("<".into(), Box::new(val.clone()), Box::new(min_v.clone()));
    let cond2 = WireExpr::Binary(">".into(), Box::new(val.clone()), Box::new(max_v.clone()));

    let inner_gamma = WireExpr::Gamma(Box::new(cond2), Box::new(max_v.clone()), Box::new(val.clone()));
    let outer_gamma = WireExpr::Gamma(Box::new(cond1), Box::new(min_v.clone()), Box::new(inner_gamma));

    // requires: min_v <= max_v
    let req = WireExpr::Binary("<=".into(), Box::new(min_v.clone()), Box::new(max_v.clone()));

    let func = WireFunc::new(
        "clamp",
        vec!["i64".into(), "i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        outer_gamma,
    )
    .with_contracts(vec![false, false, false], vec![req], vec![]);

    let concolic = ConcolicEngine::new(ConcolicConfig {
        max_iterations: 20,
        target_coverage: 100,
        solver_timeout_ms: 2000,
    });

    let report = concolic.fuzz_with_prover(&func, &mut prover).expect("Concolic fuzzing must succeed");

    assert_eq!(report.total_branches, 4);
    assert_eq!(report.covered_branches, 4);
    assert!(report.coverage_ratio >= 0.95);
    assert_eq!(report.uncovered_branch_names.len(), 0);
}
