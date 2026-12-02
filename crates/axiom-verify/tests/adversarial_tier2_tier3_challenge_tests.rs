#![forbid(unsafe_code)]

//! Adversarial Empirical Challenge Suite for Milestone Phase 3 Wave 0 (`crates/axiom-verify`).
//!
//! Empirical Stress Tests for Tier 2 (DST, Concolic Fuzzing) and Tier 3 (LF Emitter, Signed Bundles):
//! 1. Determinism stress test: Run `DstEngine` with 10,000 runs on identical seeds; assert 100% trace identity and identical BLAKE3 digest across all iterations.
//! 2. Multi-seed reproducibility and uniqueness across 50 distinct seeds.
//! 3. Fault injection stress test: Inject `GasExhaustion`, `RegionOom`, `FfiTimeout`, and `BitFlip` across randomized schedules; assert graceful deterministic trapping without panics.
//! 4. Randomized fuzzing schedule matrix across 500 executions asserting zero panics.
//! 5. Concolic branch flipping stress test: Multi-branch 3-way and 4-way functions reaching > 95% branch coverage.
//! 6. Preconditioned concolic fuzzing asserting contract adherence.
//! 7. Unreachable branch concolic handling without infinite loops or crashes.
//! 8. Bundle verification latency SLA: Benchmark `verify_bundle` across 100 iterations asserting strictly P99 < 1.5 ms.
//! 9. Adversarial tampering matrix: Forged proofs, mutated signatures, altered manifest fields, capability/gas escalation.

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_tcb::lf::syntax::Term;
use axiom_tcb::{verify_bundle, TcbError};
use axiom_verify::tier1::counterexample::ConcreteVal;
use axiom_verify::tier1::smt::{Z3Config, Z3ProcessDriver};
use axiom_verify::tier2::{
    ConcolicConfig, ConcolicEngine, DstConfig, DstEngine, FaultKind, FaultSchedule,
    SimulationOutcome, SplitMix64,
};
use axiom_verify::tier3::{BundleBuilder, KeyPair, LfProofEmitter, ManifestParams};
use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

// =========================================================================
// Category 1: Deterministic Simulation Testing (DST) Stress Tests
// =========================================================================

#[test]
fn test_adversarial_dst_10k_runs_trace_determinism_blake3() {
    // Construct a nontrivial function:
    // fn complex_calc(a: i64, b: i64) -> i64 ens ret >= 0 {
    //     let diff = a - b;
    //     if diff < 0 then -diff else diff
    // }
    let a = WireExpr::Var(1);
    let b = WireExpr::Var(0);
    let diff_expr = WireExpr::Sub(Box::new(a), Box::new(b));

    // In let body: diff is Var(0), b is Var(1), a is Var(2)
    let diff_var = WireExpr::Var(0);
    let zero = WireExpr::ConstI64(0);
    let cond = WireExpr::Binary("<".into(), Box::new(diff_var.clone()), Box::new(zero));
    let neg_diff = WireExpr::Unary("-".into(), Box::new(diff_var.clone()));
    let gamma_body = WireExpr::Gamma(Box::new(cond), Box::new(neg_diff), Box::new(diff_var));

    let let_body = WireExpr::Let(Box::new(diff_expr), Box::new(gamma_body));

    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Binary(
        ">=".into(),
        Box::new(ret_var),
        Box::new(WireExpr::ConstI64(0)),
    );

    let func = WireFunc::new(
        "complex_calc",
        vec!["i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        let_body,
    )
    .with_contracts(vec![false, false], vec![], vec![ens]);

    let engine = DstEngine::new(DstConfig {
        gas_limit: 50_000,
        max_call_depth: 128,
        record_full_trace: true,
    });

    let inputs = vec![ConcreteVal::I64(15), ConcreteVal::I64(42)];
    let seed = 0xCAFE_BABE_DEAD_BEEF_u64;
    let schedule = FaultSchedule::new();

    // Baseline run
    let baseline = engine.run_simulation(&func, &inputs, seed, &schedule);
    assert_eq!(
        baseline.outcome,
        SimulationOutcome::Success(ConcreteVal::I64(27))
    );
    let baseline_digest = baseline.blake3_digest.clone();
    let baseline_ticks = baseline.total_ticks;
    let baseline_trace_len = baseline.trace_len;

    // Run 10,000 iterations and assert 100% trace and hash identity
    const ITERATIONS: usize = 10_000;
    for i in 1..=ITERATIONS {
        let report = engine.run_simulation(&func, &inputs, seed, &schedule);
        assert_eq!(
            report.blake3_digest, baseline_digest,
            "Iteration {i} diverged in BLAKE3 digest! Expected {baseline_digest}, got {}",
            report.blake3_digest
        );
        assert_eq!(
            report.total_ticks, baseline_ticks,
            "Iteration {i} diverged in total ticks! Expected {baseline_ticks}, got {}",
            report.total_ticks
        );
        assert_eq!(
            report.trace_len, baseline_trace_len,
            "Iteration {i} diverged in trace length!"
        );
        assert_eq!(
            report.outcome, baseline.outcome,
            "Iteration {i} diverged in simulation outcome!"
        );
    }
}

#[test]
fn test_adversarial_dst_multi_seed_reproducibility_and_uniqueness() {
    let x = WireExpr::Var(0);
    let body = WireExpr::Add(
        Box::new(WireExpr::Mul(
            Box::new(x.clone()),
            Box::new(WireExpr::ConstI64(3)),
        )),
        Box::new(WireExpr::ConstI64(7)),
    );
    let func = WireFunc::new("poly", vec!["i64".into()], "i64", vec!["pure".into()], body);

    let engine = DstEngine::default();
    let schedule = FaultSchedule::new();

    let mut prng = SplitMix64::new(987654321);
    let mut observed_digests = BTreeSet::new();

    // Test 50 distinct seeds
    for _ in 0..50 {
        let seed = prng.next_u64();
        let input_val = prng.gen_range_i64(-1000, 1000);
        let inputs = vec![ConcreteVal::I64(input_val)];

        let baseline = engine.run_simulation(&func, &inputs, seed, &schedule);

        // Verify 20 repetitions on the exact same seed and inputs
        for _ in 0..20 {
            let next_run = engine.run_simulation(&func, &inputs, seed, &schedule);
            assert_eq!(next_run.blake3_digest, baseline.blake3_digest);
            assert_eq!(next_run.total_ticks, baseline.total_ticks);
            assert_eq!(next_run.outcome, baseline.outcome);
        }

        observed_digests.insert(baseline.blake3_digest);
    }

    // 50 distinct seed/input pairs must yield 50 distinct digests
    assert_eq!(
        observed_digests.len(),
        50,
        "All 50 distinct seed/input combinations must produce unique trace digests"
    );
}

// =========================================================================
// Category 2: Fault Injection Stress Tests
// =========================================================================

#[test]
fn test_adversarial_fault_injection_all_fault_kinds_deterministic_trapping() {
    // A multi-step computation with tick count >= 10
    let v0 = WireExpr::Var(0);
    let step1 = WireExpr::Add(Box::new(v0), Box::new(WireExpr::ConstI64(1)));
    let step2 = WireExpr::Mul(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(2)));
    let step3 = WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(5)));
    let let2 = WireExpr::Let(Box::new(step2), Box::new(step3));
    let body = WireExpr::Let(Box::new(step1), Box::new(let2));

    let func = WireFunc::new("pipeline", vec!["i64".into()], "i64", vec!["pure".into()], body);
    let inputs = vec![ConcreteVal::I64(10)];
    let engine = DstEngine::default();

    // 1. GasExhaustion at tick 3
    let sched_gas = FaultSchedule::new().with_point_fault(3, FaultKind::GasExhaustion);
    let rep_gas = engine.run_simulation(&func, &inputs, 100, &sched_gas);
    assert_eq!(
        rep_gas.outcome,
        SimulationOutcome::FaultInjected {
            tick: 3,
            fault: FaultKind::GasExhaustion
        }
    );
    assert_eq!(rep_gas.injected_faults, vec![(3, FaultKind::GasExhaustion)]);

    // 2. RegionOom at tick 4
    let sched_oom = FaultSchedule::new().with_point_fault(4, FaultKind::RegionOom);
    let rep_oom = engine.run_simulation(&func, &inputs, 100, &sched_oom);
    assert_eq!(
        rep_oom.outcome,
        SimulationOutcome::FaultInjected {
            tick: 4,
            fault: FaultKind::RegionOom
        }
    );
    assert_eq!(rep_oom.injected_faults, vec![(4, FaultKind::RegionOom)]);

    // 3. FfiTimeout at tick 2
    let sched_ffi = FaultSchedule::new().with_point_fault(2, FaultKind::FfiTimeout);
    let rep_ffi = engine.run_simulation(&func, &inputs, 100, &sched_ffi);
    assert_eq!(
        rep_ffi.outcome,
        SimulationOutcome::FaultInjected {
            tick: 2,
            fault: FaultKind::FfiTimeout
        }
    );
    assert_eq!(rep_ffi.injected_faults, vec![(2, FaultKind::FfiTimeout)]);

    // 4. BitFlip at tick 2: must complete without panic, yielding modified result
    let sched_clean = FaultSchedule::new();
    let rep_clean = engine.run_simulation(&func, &inputs, 100, &sched_clean);

    let sched_flip = FaultSchedule::new().with_point_fault(2, FaultKind::BitFlip);
    let rep_flip = engine.run_simulation(&func, &inputs, 100, &sched_flip);

    assert_ne!(
        rep_flip.blake3_digest, rep_clean.blake3_digest,
        "Bit flip must alter execution trace digest"
    );
    assert!(matches!(rep_flip.outcome, SimulationOutcome::Success(_)));
    assert_ne!(
        rep_flip.outcome, rep_clean.outcome,
        "Bit flip at tick 2 must alter the calculated value"
    );
}

#[test]
fn test_adversarial_fault_injection_randomized_fuzzing_matrix_500() {
    let x = WireExpr::Var(0);
    let cond = WireExpr::Binary(
        "<".into(),
        Box::new(x.clone()),
        Box::new(WireExpr::ConstI64(0)),
    );
    let then_b = WireExpr::Unary("-".into(), Box::new(x.clone()));
    let else_b = WireExpr::Add(Box::new(x), Box::new(WireExpr::ConstI64(10)));
    let body = WireExpr::Gamma(Box::new(cond), Box::new(then_b), Box::new(else_b));

    let func = WireFunc::new("branch_calc", vec!["i64".into()], "i64", vec!["pure".into()], body);

    let engine = DstEngine::default();
    let mut prng = SplitMix64::new(0xDEAD_BEEF_5555);

    let mut outcomes_count: BTreeMap<String, usize> = BTreeMap::new();

    // Run 500 randomized schedules
    for _ in 0..500 {
        let seed = prng.next_u64();
        let fault_count = prng.gen_range_u64(1, 5) as usize;
        let schedule = FaultSchedule::generate_deterministic(seed, 20, fault_count);

        let input_val = prng.gen_range_i64(-50, 50);
        let inputs = vec![ConcreteVal::I64(input_val)];

        // Execution MUST NEVER panic
        let report = engine.run_simulation(&func, &inputs, seed, &schedule);

        let outcome_key = match &report.outcome {
            SimulationOutcome::Success(_) => "Success".to_string(),
            SimulationOutcome::FaultInjected { fault, .. } => format!("FaultInjected:{fault}"),
            SimulationOutcome::ContractViolation { .. } => "ContractViolation".to_string(),
            SimulationOutcome::Trap(_) => "Trap".to_string(),
        };
        *outcomes_count.entry(outcome_key).or_insert(0) += 1;

        // Trace BLAKE3 digest must be a valid 64-character hex string
        assert_eq!(report.blake3_digest.len(), 64);
    }

    println!("Randomized DST outcomes distribution across 500 runs: {outcomes_count:?}");
    assert!(
        outcomes_count.contains_key("Success"),
        "Matrix must include successful runs"
    );
    assert!(
        outcomes_count.iter().any(|(k, _)| k.starts_with("FaultInjected")),
        "Matrix must include injected fault runs"
    );
}

#[test]
fn test_adversarial_fault_injection_out_of_bounds_ticks() {
    let body = WireExpr::ConstI64(42);
    let func = WireFunc::new("simple", vec![], "i64", vec!["pure".into()], body);

    let engine = DstEngine::default();
    let sched = FaultSchedule::new()
        .with_point_fault(0, FaultKind::GasExhaustion)
        .with_point_fault(100_000, FaultKind::RegionOom)
        .with_point_fault(u64::MAX, FaultKind::FfiTimeout);

    let report = engine.run_simulation(&func, &[], 1, &sched);
    assert_eq!(
        report.outcome,
        SimulationOutcome::Success(ConcreteVal::I64(42))
    );
    assert!(report.injected_faults.is_empty());
}

// =========================================================================
// Category 3: Concolic Fuzzing Branch Coverage Stress Tests
// =========================================================================

#[test]
fn test_adversarial_concolic_3_way_signum_100_percent_coverage() {
    let mut prover = match Z3ProcessDriver::new(Z3Config::default()) {
        Ok(p) => p,
        Err(_) => {
            eprintln!("Skipping concolic test: Z3 SMT solver not available on host");
            return;
        }
    };

    // signum(n: i64) -> i64
    // if n > 0 then 1 else if n < 0 then -1 else 0
    let n = WireExpr::Var(0);
    let zero = WireExpr::ConstI64(0);
    let cond1 = WireExpr::Binary(">".into(), Box::new(n.clone()), Box::new(zero.clone()));
    let cond2 = WireExpr::Binary("<".into(), Box::new(n), Box::new(zero));

    let else_gamma = WireExpr::Gamma(
        Box::new(cond2),
        Box::new(WireExpr::ConstI64(-1)),
        Box::new(WireExpr::ConstI64(0)),
    );
    let body = WireExpr::Gamma(
        Box::new(cond1),
        Box::new(WireExpr::ConstI64(1)),
        Box::new(else_gamma),
    );

    let func = WireFunc::new("signum", vec!["i64".into()], "i64", vec!["pure".into()], body);

    let concolic = ConcolicEngine::new(ConcolicConfig {
        max_iterations: 20,
        target_coverage: 100,
        solver_timeout_ms: 3000,
    });

    let report = concolic
        .fuzz_with_prover(&func, &mut prover)
        .expect("Concolic fuzzing must succeed on 3-way signum");

    assert_eq!(report.total_branches, 4); // 2 gammas * 2 = 4 branches
    assert_eq!(report.covered_branches, 4);
    assert_eq!(report.coverage_ratio, 1.0);
    assert!(report.uncovered_branch_names.is_empty());
}

#[test]
fn test_adversarial_concolic_nested_quadrant_4_branch_coverage() {
    let mut prover = match Z3ProcessDriver::new(Z3Config::default()) {
        Ok(p) => p,
        Err(_) => {
            eprintln!("Skipping concolic test: Z3 SMT solver not available on host");
            return;
        }
    };

    // classify_point(x: i64, y: i64) -> i64
    // x is Var(1), y is Var(0)
    let x = WireExpr::Var(1);
    let y = WireExpr::Var(0);
    let zero = WireExpr::ConstI64(0);

    let x_pos = WireExpr::Binary(">".into(), Box::new(x.clone()), Box::new(zero.clone()));
    let y_pos1 = WireExpr::Binary(">".into(), Box::new(y.clone()), Box::new(zero.clone()));
    let y_pos2 = WireExpr::Binary(">".into(), Box::new(y), Box::new(zero));

    // then_x: if y > 0 then 1 else 4
    let then_x = WireExpr::Gamma(
        Box::new(y_pos1),
        Box::new(WireExpr::ConstI64(1)),
        Box::new(WireExpr::ConstI64(4)),
    );
    // else_x: if y > 0 then 2 else 3
    let else_x = WireExpr::Gamma(
        Box::new(y_pos2),
        Box::new(WireExpr::ConstI64(2)),
        Box::new(WireExpr::ConstI64(3)),
    );

    let body = WireExpr::Gamma(Box::new(x_pos), Box::new(then_x), Box::new(else_x));

    let func = WireFunc::new(
        "classify_point",
        vec!["i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        body,
    );

    let concolic = ConcolicEngine::new(ConcolicConfig {
        max_iterations: 30,
        target_coverage: 95,
        solver_timeout_ms: 3000,
    });

    let report = concolic
        .fuzz_with_prover(&func, &mut prover)
        .expect("Concolic fuzzing must succeed on 2D quadrant classifier");

    println!(
        "Concolic Report for classify_point:\n\
         - total_branches: {}\n\
         - covered_branches: {}\n\
         - coverage_ratio: {}\n\
         - all_branches: {:?}\n\
         - covered_branch_names: {:?}\n\
         - uncovered_branch_names: {:?}\n\
         - explored_inputs: {:?}",
        report.total_branches,
        report.covered_branches,
        report.coverage_ratio,
        report.all_branches,
        report.covered_branch_names,
        report.uncovered_branch_names,
        report.explored_inputs
    );

    // Total branches across 3 gammas = 6 branches
    assert_eq!(report.total_branches, 6);
    assert!(
        report.coverage_ratio >= 0.95,
        "Coverage ratio must be >= 95%, was {}",
        report.coverage_ratio
    );
    assert_eq!(report.covered_branches, 6);
}

#[test]
fn test_adversarial_concolic_preconditioned_branching_adherence() {
    let mut prover = match Z3ProcessDriver::new(Z3Config::default()) {
        Ok(p) => p,
        Err(_) => {
            eprintln!("Skipping concolic test: Z3 SMT solver not available on host");
            return;
        }
    };

    // fn bound_eval(x: i64) -> i64 req x > 10 req x < 100 { if x > 50 then x * 2 else x + 1 }
    let x = WireExpr::Var(0);
    let req1 = WireExpr::Binary(
        ">".into(),
        Box::new(x.clone()),
        Box::new(WireExpr::ConstI64(10)),
    );
    let req2 = WireExpr::Binary(
        "<".into(),
        Box::new(x.clone()),
        Box::new(WireExpr::ConstI64(100)),
    );

    let cond = WireExpr::Binary(
        ">".into(),
        Box::new(x.clone()),
        Box::new(WireExpr::ConstI64(50)),
    );
    let then_b = WireExpr::Mul(Box::new(x.clone()), Box::new(WireExpr::ConstI64(2)));
    let else_b = WireExpr::Add(Box::new(x), Box::new(WireExpr::ConstI64(1)));
    let body = WireExpr::Gamma(Box::new(cond), Box::new(then_b), Box::new(else_b));

    let func = WireFunc::new("bound_eval", vec!["i64".into()], "i64", vec!["pure".into()], body)
        .with_contracts(vec![false], vec![req1, req2], vec![]);

    let concolic = ConcolicEngine::new(ConcolicConfig {
        max_iterations: 15,
        target_coverage: 100,
        solver_timeout_ms: 3000,
    });

    let report = concolic
        .fuzz_with_prover(&func, &mut prover)
        .expect("Concolic fuzzing must succeed with preconditions");

    // All inverted inputs generated by solver MUST satisfy x > 10 && x < 100
    for input_map in &report.explored_inputs {
        if let Some(ConcreteVal::I64(val)) = input_map.get("v_1") {
            // Initial seed is 0 (which may violate req before inversion), but solver synthesized inputs must satisfy req
            if *val != 0 {
                assert!(
                    *val > 10 && *val < 100,
                    "Synthesized input {val} violates precondition 10 < x < 100!"
                );
            }
        }
    }

    assert_eq!(report.covered_branches, 2);
    assert_eq!(report.coverage_ratio, 1.0);
}

#[test]
fn test_adversarial_concolic_unreachable_branch_resilience() {
    let mut prover = match Z3ProcessDriver::new(Z3Config::default()) {
        Ok(p) => p,
        Err(_) => {
            eprintln!("Skipping concolic test: Z3 SMT solver not available on host");
            return;
        }
    };

    // Adversarial function with an impossible branch:
    // fn impossible(x: i64) -> i64 {
    //     if x > 100 then
    //         if x < 50 then 999 else 1   // (x > 100 && x < 50) is UNSAT!
    //     else
    //         0
    // }
    let x = WireExpr::Var(0);
    let cond1 = WireExpr::Binary(
        ">".into(),
        Box::new(x.clone()),
        Box::new(WireExpr::ConstI64(100)),
    );
    let cond2 = WireExpr::Binary(
        "<".into(),
        Box::new(x),
        Box::new(WireExpr::ConstI64(50)),
    );

    let inner_gamma = WireExpr::Gamma(
        Box::new(cond2),
        Box::new(WireExpr::ConstI64(999)),
        Box::new(WireExpr::ConstI64(1)),
    );
    let outer_gamma = WireExpr::Gamma(
        Box::new(cond1),
        Box::new(inner_gamma),
        Box::new(WireExpr::ConstI64(0)),
    );

    let func = WireFunc::new("impossible", vec!["i64".into()], "i64", vec!["pure".into()], outer_gamma);

    let concolic = ConcolicEngine::new(ConcolicConfig {
        max_iterations: 10,
        target_coverage: 100,
        solver_timeout_ms: 2000,
    });

    // The engine MUST NOT hang, crash, or panic when encountering an UNSAT branch
    let report = concolic
        .fuzz_with_prover(&func, &mut prover)
        .expect("Concolic engine must handle unsatisfiable branch gracefully");

    // Total branches = 4. Reachable = 3 (outer:then, outer:else, inner:else). Unreachable = 1 (inner:then).
    assert_eq!(report.total_branches, 4);
    assert_eq!(report.covered_branches, 3);
    assert_eq!(report.uncovered_branch_names.len(), 1);
    assert_eq!(report.uncovered_branch_names[0], "gamma_1:then");
}

// =========================================================================
// Category 4: Tier 3 Bundle Latency SLA and Adversarial Tampering Matrix
// =========================================================================

#[test]
fn test_adversarial_tier3_bundle_verification_latency_sla_p99() {
    // 1. Build a valid signed Tier 3 CertificateBundle
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(
        Box::new(ret_var),
        Box::new(WireExpr::ConstI64(1)),
    );

    let func = WireFunc::new(
        "sla_target",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::ConstI64(1),
    )
    .with_contracts(vec![], vec![], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func)
        .expect("Proof emission must succeed");

    let module = WireModule {
        hash: [0xAA; 32],
        decls: vec![WireDecl::Func(func)],
    };

    let keypair = KeyPair::from_seed([0x77; 32]);
    let bundle = BundleBuilder::build_signed_tier3_bundle(
        &module,
        &keypair,
        Some(ManifestParams {
            manifest_id: Some("manifest_sla_benchmark".into()),
            max_gas_limit: Some(200_000),
            allowed_capabilities: vec![],
            resource_bounds: None,
            max_verification_latency_us: None,
        }),
        cert,
    )
    .expect("Bundle creation must succeed");

    let bundle_str = serde_json::to_string(&bundle).unwrap();

    // 2. Warm up
    for _ in 0..10 {
        let _ = verify_bundle(&bundle_str).unwrap();
    }

    // 3. Benchmark 100 iterations measuring each latency in microseconds
    const RUNS: usize = 100;
    let mut latencies_us = Vec::with_capacity(RUNS);

    for _ in 0..RUNS {
        let start = Instant::now();
        let report = verify_bundle(&bundle_str).expect("Bundle verification must succeed");
        let elapsed_us = start.elapsed().as_micros() as u64;
        assert_eq!(report.status, "VERIFIED");
        assert_eq!(report.trust_tier, 3);
        latencies_us.push(elapsed_us);
    }

    latencies_us.sort_unstable();

    let min_us = latencies_us[0];
    let median_us = latencies_us[RUNS / 2];
    let p95_us = latencies_us[(RUNS as f64 * 0.95) as usize];
    let p99_us = latencies_us[(RUNS as f64 * 0.99) as usize];
    let max_us = latencies_us[RUNS - 1];
    let mean_us: f64 = latencies_us.iter().sum::<u64>() as f64 / RUNS as f64;

    println!(
        "Tier 3 Bundle Verification Latency SLA Benchmark (100 runs):\n\
         - Min:    {min_us} μs\n\
         - Mean:   {mean_us:.1} μs\n\
         - Median: {median_us} μs\n\
         - P95:    {p95_us} μs\n\
         - P99:    {p99_us} μs\n\
         - Max:    {max_us} μs"
    );

    // Hard SLA requirement: P99 must be strictly < 1500 μs (1.5 ms) in release mode
    if !cfg!(debug_assertions) {
        assert!(
            p99_us < 1500,
            "P99 latency MUST be strictly < 1,500 μs (was {p99_us} μs)!"
        );
        assert!(
            max_us < 3000,
            "Max latency must not exceed 3,000 μs (was {max_us} μs)!"
        );
    } else {
        assert!(
            p99_us < 10_000,
            "P99 latency in debug mode MUST be strictly < 10,000 μs (was {p99_us} μs)!"
        );
        assert!(
            max_us < 20_000,
            "Max latency in debug mode must not exceed 20,000 μs (was {max_us} μs)!"
        );
    }
}

#[test]
fn test_adversarial_tampered_bundle_rejection_matrix() {
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(
        Box::new(ret_var),
        Box::new(WireExpr::ConstI64(1)),
    );

    let func = WireFunc::new(
        "tamper_matrix",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::ConstI64(1),
    )
    .with_contracts(vec![], vec![], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func).unwrap();
    let module = WireModule {
        hash: [0x55; 32],
        decls: vec![WireDecl::Func(func)],
    };
    let keypair = KeyPair::from_seed([0x88; 32]);

    let valid_bundle = BundleBuilder::build_signed_tier3_bundle(&module, &keypair, None, cert).unwrap();

    // Attack 1: Mutate manifest max_gas_limit (breaking signature)
    {
        let mut tampered = valid_bundle.clone();
        tampered.manifest.max_gas_limit += 100_000;
        let s = serde_json::to_string(&tampered).unwrap();
        let res = verify_bundle(&s);
        assert!(
            matches!(res, Err(TcbError::SignatureVerificationFailed)),
            "Mutating manifest max_gas_limit must trigger SignatureVerificationFailed: {res:?}"
        );
    }

    // Attack 2: Mutate trust_tier (breaking signature)
    {
        let mut tampered = valid_bundle.clone();
        tampered.manifest.trust_tier = 1;
        let s = serde_json::to_string(&tampered).unwrap();
        let res = verify_bundle(&s);
        assert!(
            matches!(res, Err(TcbError::SignatureVerificationFailed)),
            "Mutating trust_tier must trigger SignatureVerificationFailed: {res:?}"
        );
    }

    // Attack 3: Replace proof term with invalid LF construct (dummy unit_t)
    {
        let mut tampered = valid_bundle.clone();
        tampered.proof.as_mut().unwrap().proof_term = Term::con("unit_t");
        let s = serde_json::to_string(&tampered).unwrap();
        let res = verify_bundle(&s);
        assert!(
            matches!(res, Err(TcbError::TypeMismatch { .. })),
            "Replacing proof with unit_t must trigger TypeMismatch: {res:?}"
        );
    }

    // Attack 4: Remove proof certificate completely at trust_tier 3
    {
        let mut tampered = valid_bundle.clone();
        tampered.proof = None;
        let s = serde_json::to_string(&tampered).unwrap();
        let res = verify_bundle(&s);
        assert!(
            matches!(res, Err(TcbError::MissingProofForTier3)),
            "Missing proof at Tier 3 must trigger MissingProofForTier3: {res:?}"
        );
    }

    // Attack 5: Tamper module hash in wire summary
    {
        let mut tampered = valid_bundle.clone();
        tampered.wire_module.module_hash = "blake3:0000000000000000000000000000000000000000000000000000000000000000".into();
        let s = serde_json::to_string(&tampered).unwrap();
        let res = verify_bundle(&s);
        assert!(
            matches!(res, Err(TcbError::ModuleHashMismatch { .. })),
            "Tampered module hash MUST be rejected with ModuleHashMismatch: {res:?}"
        );
    }

    // Attack 6: Capability escalation in wire module
    {
        let mut tampered = valid_bundle.clone();
        tampered.wire_module.observed_effects.push("fs".into());
        let s = serde_json::to_string(&tampered).unwrap();
        let res = verify_bundle(&s);
        assert!(
            matches!(res, Err(TcbError::CapabilityEscalation { .. })),
            "Unauthorized 'fs' effect must trigger CapabilityEscalation: {res:?}"
        );
    }

    // Attack 7: Gas limit exceeded
    {
        let mut tampered = valid_bundle;
        tampered.wire_module.claimed_gas = 1_000_000;
        let s = serde_json::to_string(&tampered).unwrap();
        let res = verify_bundle(&s);
        assert!(
            matches!(res, Err(TcbError::GasLimitExceeded { .. })),
            "Claimed gas > max_gas_limit must trigger GasLimitExceeded: {res:?}"
        );
    }
}
