#![forbid(unsafe_code)]

//! AXIOM v3.0 Pillar 1 Integration & Adversarial Z3 Verification Suite:
//! - `O(1)` Inductive Hoare `Theta` Loop Invariant Verifier (`inductive_theta.rs`)
//! - Symbolic Multi-Gigabyte ECS Slice Arena Verifier (`symbolic_slice.rs`)
//! - Combined `verify_inductive_ecs_sweep` (`268,435,456` entities / `12 GiB` 3D SoA arena in `< 100 ms`)

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::parse_surface;
use axiom_codec::wire::ast::{WireDecl, WireExpr, WireModule};
use axiom_verify::error::{
    VerificationError, ERR_BUFFER_OUT_OF_BOUNDS, ERR_FLOAT_NAN_OR_INF,
    ERR_LOOP_INVARIANT_VIOLATION, ERR_NON_TERMINATING_PURE_FN, ERR_POSTCONDITION_VIOLATION,
    ERR_PRECONDITION_VIOLATION, ERR_VACUOUS_PRECONDITION,
};
use axiom_verify::tier1::{
    synthesize_linear_loop_invariants, verify_inductive_ecs_sweep, InductiveEcsSweepSpec,
    InductiveLoopSpec, InductiveStateVar, InductiveThetaVerifier, SmtValue, SymbolicSliceAccess,
    SymbolicSliceBinding, SymbolicSliceKernelSpec, SymbolicSliceVerifier, Z3Config,
    Z3ProcessDriver,
};
use std::time::Instant;

fn fvar(name: &str) -> WireExpr {
    WireExpr::FreeVar(name.to_string())
}

fn u64_lit(v: u64) -> WireExpr {
    WireExpr::ConstU64(v)
}

fn i64_lit(v: i64) -> WireExpr {
    WireExpr::ConstI64(v)
}

fn f64_lit(v: f64) -> WireExpr {
    WireExpr::ConstF64(v.to_bits())
}

fn bin(op: &str, l: WireExpr, r: WireExpr) -> WireExpr {
    match op {
        "+" => WireExpr::Add(Box::new(l), Box::new(r)),
        "-" => WireExpr::Sub(Box::new(l), Box::new(r)),
        "*" => WireExpr::Mul(Box::new(l), Box::new(r)),
        "<=" => WireExpr::Le(Box::new(l), Box::new(r)),
        "==" => WireExpr::Eq(Box::new(l), Box::new(r)),
        _ => WireExpr::Binary(op.to_string(), Box::new(l), Box::new(r)),
    }
}

fn parse_wire_module(src: &str) -> WireModule {
    let surf = parse_surface(src).expect("AXIOM surface module must parse");
    surface_to_wire(&surf).expect("surface_to_wire must succeed")
}

#[test]
fn test_01_inductive_100m_entity_loop_auto_synth_under_100ms() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");

    let spec = InductiveLoopSpec {
        name: "sweep_100m_entities".into(),
        params: vec![("n".into(), "u64".into())],
        state_vars: vec![InductiveStateVar::new(
            "i",
            "u64",
            u64_lit(0),
            bin("+", fvar("i"), u64_lit(1)),
        )],
        preconditions: vec![bin("<=", fvar("n"), u64_lit(100_000_000))],
        cond: bin("<", fvar("i"), fvar("n")),
        invariants: Vec::new(), // Auto-synthesized!
        ranking_measure: None,  // Auto-synthesized!
        postconditions: vec![bin("==", fvar("i"), fvar("n"))],
    };

    // Warm Z3 session once, then measure O(1) verification latency on a fresh spec name to bypass cache.
    let warm = InductiveThetaVerifier::verify(&mut prover, &spec).expect("Z3 verification ok");
    assert!(warm.is_verified, "Warm inductive loop must verify: {warm:?}");

    let mut timed_spec = spec.clone();
    timed_spec.name = "sweep_100m_entities_timed".into();
    timed_spec.preconditions = vec![bin("<=", fvar("n"), u64_lit(100_000_001))];

    let t0 = Instant::now();
    let report =
        InductiveThetaVerifier::verify(&mut prover, &timed_spec).expect("Z3 verification ok");
    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;

    assert!(report.is_verified, "100M loop must verify: {report:?}");
    assert!(report.non_vacuity_sat);
    assert!(report.initiation_unsat);
    assert!(report.consecution_unsat);
    assert!(report.termination_unsat);
    assert!(report.postcondition_unsat);
    assert!(report.failed_obligation.is_none());
    assert!(report.counterexample.is_none());
    assert!(
        !report.synthesized_invariants.is_empty(),
        "Expected auto-synthesized range invariants"
    );
    assert!(
        wall_ms < 100.0,
        "100,000,000-entity O(1) inductive proof must finish in < 100 ms, took {wall_ms:.2} ms"
    );
}

#[test]
fn test_02_inductive_multi_carrier_accumulator_and_conditional_cull_count() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");

    // (a) 2-carrier stride-64 byte offset accumulator over 100,000,000 entities
    let acc_spec = InductiveLoopSpec {
        name: "soa_byte_cursor_100m".into(),
        params: vec![("n".into(), "u64".into())],
        state_vars: vec![
            InductiveStateVar::new("i", "u64", u64_lit(0), bin("+", fvar("i"), u64_lit(1))),
            InductiveStateVar::new(
                "byte_cursor",
                "u64",
                u64_lit(0),
                bin("+", fvar("byte_cursor"), u64_lit(64)),
            ),
        ],
        preconditions: vec![bin("<=", fvar("n"), u64_lit(100_000_000))],
        cond: bin("<", fvar("i"), fvar("n")),
        invariants: Vec::new(),
        ranking_measure: None,
        postconditions: vec![
            bin("==", fvar("i"), fvar("n")),
            bin("==", fvar("byte_cursor"), bin("*", fvar("n"), u64_lit(64))),
        ],
    };
    let acc_rep = InductiveThetaVerifier::verify(&mut prover, &acc_spec).unwrap();
    assert!(acc_rep.is_verified, "Accumulator loop must verify: {acc_rep:?}");
    assert!(acc_rep.synthesized_invariants.len() >= 3);

    // (b) Conditional frustum-culling counter (`if i < lod_cutoff then vis + 1 else vis`)
    let cull_spec = InductiveLoopSpec {
        name: "frustum_cull_counter_100m".into(),
        params: vec![
            ("n".into(), "u64".into()),
            ("lod_cutoff".into(), "u64".into()),
        ],
        state_vars: vec![
            InductiveStateVar::new("i", "u64", u64_lit(0), bin("+", fvar("i"), u64_lit(1))),
            InductiveStateVar::new(
                "vis",
                "u64",
                u64_lit(0),
                WireExpr::Gamma(
                    Box::new(bin("<", fvar("i"), fvar("lod_cutoff"))),
                    Box::new(bin("+", fvar("vis"), u64_lit(1))),
                    Box::new(fvar("vis")),
                ),
            ),
        ],
        preconditions: vec![bin("<=", fvar("n"), u64_lit(100_000_000))],
        cond: bin("<", fvar("i"), fvar("n")),
        invariants: Vec::new(),
        ranking_measure: None,
        postconditions: vec![bin("<=", fvar("vis"), fvar("n"))],
    };
    let cull_rep = InductiveThetaVerifier::verify(&mut prover, &cull_spec).unwrap();
    assert!(
        cull_rep.is_verified,
        "Conditional frustum-cull counter must verify: {cull_rep:?}"
    );
}

#[test]
fn test_03_inductive_u64_stride2_overshoot_wraparound_caught_with_z3_counterexample() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");

    // Bug 1: `i = 0; i < n; i + 2` without `n % 2 == 0` -> `i + 2` overshoots odd `n`,
    // wrapping `mu_next = n - (i + 2)` around `2^64` in `BitVec(64)`!
    let overshoot_spec = InductiveLoopSpec {
        name: "buggy_stride2_overshoot".into(),
        params: vec![("n".into(), "u64".into())],
        state_vars: vec![InductiveStateVar::new(
            "i",
            "u64",
            u64_lit(0),
            bin("+", fvar("i"), u64_lit(2)),
        )],
        preconditions: vec![
            bin(">=", fvar("n"), u64_lit(1)),
            bin("<=", fvar("n"), u64_lit(100_000_000)),
        ],
        cond: bin("<", fvar("i"), fvar("n")),
        invariants: Vec::new(),
        ranking_measure: None,
        postconditions: vec![bin(">=", fvar("i"), fvar("n"))],
    };

    let rep = InductiveThetaVerifier::verify(&mut prover, &overshoot_spec).unwrap();
    assert!(!rep.is_verified, "Unaligned stride-2 overshoot must fail termination");
    assert!(rep.non_vacuity_sat);
    assert!(rep.initiation_unsat);
    assert!(rep.consecution_unsat);
    assert!(!rep.termination_unsat);
    assert_eq!(rep.error_code(), Some(ERR_NON_TERMINATING_PURE_FN));

    let cex = rep
        .counterexample
        .as_ref()
        .expect("Must synthesize concrete Z3 wraparound counterexample");
    let i_val = match cex.assignments.get("i") {
        Some(SmtValue::BitVec { val, width: 64 }) => *val,
        other => panic!("Expected 64-bit BitVec for 'i', got {other:?}"),
    };
    let n_val = match cex.assignments.get("n") {
        Some(SmtValue::BitVec { val, width: 64 }) => *val,
        other => panic!("Expected 64-bit BitVec for 'n', got {other:?}"),
    };
    assert!(
        i_val < n_val && i_val.wrapping_add(2) > n_val,
        "Expected i < n && i + 2 > n overshoot witness, got i={i_val}, n={n_val}"
    );
    assert!(
        n_val.wrapping_sub(i_val.wrapping_add(2)) >= n_val.wrapping_sub(i_val),
        "64-bit unsigned ranking measure must exhibit wraparound on witness"
    );

    let strict_err = InductiveThetaVerifier::verify_strict(&mut prover, &overshoot_spec)
        .expect_err("verify_strict must return NonTerminatingPureFn");
    assert_eq!(strict_err.error_code(), ERR_NON_TERMINATING_PURE_FN);

    // Bug 2: `i = 0; i != n; i + 2` -> genuine infinite 2^64 wraparound loop on odd `n`!
    let inf_wrap_spec = InductiveLoopSpec {
        name: "buggy_stride2_neq_wraparound".into(),
        params: vec![("n".into(), "u64".into())],
        state_vars: vec![InductiveStateVar::new(
            "i",
            "u64",
            u64_lit(0),
            bin("+", fvar("i"), u64_lit(2)),
        )],
        preconditions: vec![
            bin(">=", fvar("n"), u64_lit(1)),
            bin("<=", fvar("n"), u64_lit(1_000)),
        ],
        cond: bin("!=", fvar("i"), fvar("n")),
        invariants: Vec::new(),
        ranking_measure: None,
        postconditions: vec![bin("==", fvar("i"), fvar("n"))],
    };
    let inf_rep = InductiveThetaVerifier::verify(&mut prover, &inf_wrap_spec).unwrap();
    assert!(!inf_rep.is_verified);
    assert!(!inf_rep.termination_unsat);
    assert_eq!(inf_rep.error_code(), Some(ERR_NON_TERMINATING_PURE_FN));
    assert!(inf_rep.counterexample.is_some());
}

#[test]
fn test_04_inductive_aligned_even_stride2_loop_proves_cleanly() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");

    let aligned_spec = InductiveLoopSpec {
        name: "aligned_simd_stride2_100m".into(),
        params: vec![("n".into(), "u64".into())],
        state_vars: vec![InductiveStateVar::new(
            "i",
            "u64",
            u64_lit(0),
            bin("+", fvar("i"), u64_lit(2)),
        )],
        preconditions: vec![
            bin("<=", fvar("n"), u64_lit(100_000_000)),
            bin("==", bin("%", fvar("n"), u64_lit(2)), u64_lit(0)),
        ],
        cond: bin("<", fvar("i"), fvar("n")),
        invariants: Vec::new(),
        ranking_measure: None,
        postconditions: vec![bin("==", fvar("i"), fvar("n"))],
    };

    let (invs, rank) = synthesize_linear_loop_invariants(&aligned_spec);
    assert_eq!(invs.len(), 3, "Expected lower, upper, and mod-2 alignment invariants");
    assert!(rank.is_some());

    let rep = InductiveThetaVerifier::verify(&mut prover, &aligned_spec).unwrap();
    assert!(rep.is_verified, "Even-aligned stride-2 loop must verify: {rep:?}");
}

#[test]
fn test_05_inductive_vacuous_precondition_rejected_with_e0314() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");

    for (name, bad_pre) in [
        ("vacuous_false", vec![WireExpr::ConstBool(false)]),
        (
            "vacuous_contradiction",
            vec![
                bin(">", fvar("n"), u64_lit(1_000)),
                bin("<", fvar("n"), u64_lit(500)),
            ],
        ),
    ] {
        let spec = InductiveLoopSpec {
            name: name.into(),
            params: vec![("n".into(), "u64".into())],
            state_vars: vec![InductiveStateVar::new(
                "i",
                "u64",
                u64_lit(0),
                bin("+", fvar("i"), u64_lit(1)),
            )],
            preconditions: bad_pre,
            cond: bin("<", fvar("i"), fvar("n")),
            invariants: Vec::new(),
            ranking_measure: None,
            postconditions: vec![bin("==", fvar("i"), u64_lit(999_999))],
        };

        let rep = InductiveThetaVerifier::verify(&mut prover, &spec).unwrap();
        assert!(!rep.is_verified, "Vacuous precondition '{name}' must be rejected");
        assert!(!rep.non_vacuity_sat);
        assert_eq!(rep.error_code(), Some(ERR_VACUOUS_PRECONDITION));

        let err = InductiveThetaVerifier::verify_strict(&mut prover, &spec)
            .expect_err("verify_strict must return VacuousPrecondition");
        assert_eq!(err.error_code(), ERR_VACUOUS_PRECONDITION);
        assert!(matches!(err, VerificationError::VacuousPrecondition { .. }));
    }
}

#[test]
fn test_06_inductive_initiation_consecution_and_postcondition_failures_pinpointed() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");

    // (1) Initiation failure: `init` sets `i = 0`, but invariant claims `i >= 1`
    let bad_init = InductiveLoopSpec {
        name: "bad_initiation".into(),
        params: vec![("n".into(), "u64".into())],
        state_vars: vec![InductiveStateVar::new(
            "i",
            "u64",
            u64_lit(0),
            bin("+", fvar("i"), u64_lit(1)),
        )],
        preconditions: vec![
            bin(">=", fvar("n"), u64_lit(10)),
            bin("<=", fvar("n"), u64_lit(1_000)),
        ],
        cond: bin("<", fvar("i"), fvar("n")),
        invariants: vec![
            bin(">=", fvar("i"), u64_lit(1)),
            bin("<=", fvar("i"), fvar("n")),
        ],
        ranking_measure: Some(bin("-", fvar("n"), fvar("i"))),
        postconditions: vec![bin("==", fvar("i"), fvar("n"))],
    };
    let rep_init = InductiveThetaVerifier::verify(&mut prover, &bad_init).unwrap();
    assert!(!rep_init.is_verified);
    assert!(!rep_init.initiation_unsat);
    assert_eq!(rep_init.error_code(), Some(ERR_LOOP_INVARIANT_VIOLATION));
    assert!(rep_init.counterexample.is_some());

    // (2) Consecution failure: `Inv` claims strict `i < n`, which fails on step `i = n - 1 -> n`!
    let bad_consec = InductiveLoopSpec {
        name: "bad_consecution".into(),
        params: vec![("n".into(), "u64".into())],
        state_vars: vec![InductiveStateVar::new(
            "i",
            "u64",
            u64_lit(0),
            bin("+", fvar("i"), u64_lit(1)),
        )],
        preconditions: vec![
            bin(">=", fvar("n"), u64_lit(1)),
            bin("<=", fvar("n"), u64_lit(1_000)),
        ],
        cond: bin("<", fvar("i"), fvar("n")),
        invariants: vec![bin("<", fvar("i"), fvar("n"))],
        ranking_measure: Some(bin("-", fvar("n"), fvar("i"))),
        postconditions: Vec::new(),
    };
    let rep_consec = InductiveThetaVerifier::verify(&mut prover, &bad_consec).unwrap();
    assert!(!rep_consec.is_verified);
    assert!(rep_consec.non_vacuity_sat);
    assert!(rep_consec.initiation_unsat);
    assert!(!rep_consec.consecution_unsat);
    assert_eq!(rep_consec.error_code(), Some(ERR_LOOP_INVARIANT_VIOLATION));
    let m_consec = rep_consec.counterexample.as_ref().unwrap();
    if let (
        Some(SmtValue::BitVec { val: iv, .. }),
        Some(SmtValue::BitVec { val: nv, .. }),
    ) = (m_consec.assignments.get("i"), m_consec.assignments.get("n"))
    {
        assert_eq!(*iv + 1, *nv, "Consecution must fail at exact boundary i == n - 1");
    } else {
        panic!("Expected BitVec assignments for i and n, got {m_consec:?}");
    }

    // (3) Postcondition failure: claims `i == n + 1` on exit of `i < n`
    let bad_post = InductiveLoopSpec {
        name: "bad_postcondition".into(),
        params: vec![("n".into(), "u64".into())],
        state_vars: vec![InductiveStateVar::new(
            "i",
            "u64",
            u64_lit(0),
            bin("+", fvar("i"), u64_lit(1)),
        )],
        preconditions: vec![bin("<=", fvar("n"), u64_lit(10_000_000))],
        cond: bin("<", fvar("i"), fvar("n")),
        invariants: Vec::new(),
        ranking_measure: None,
        postconditions: vec![bin("==", fvar("i"), bin("+", fvar("n"), u64_lit(1)))],
    };
    let rep_post = InductiveThetaVerifier::verify(&mut prover, &bad_post).unwrap();
    assert!(!rep_post.is_verified);
    assert!(rep_post.initiation_unsat);
    assert!(rep_post.consecution_unsat);
    assert!(rep_post.termination_unsat);
    assert!(!rep_post.postcondition_unsat);
    assert_eq!(rep_post.error_code(), Some(ERR_POSTCONDITION_VIOLATION));
    assert!(rep_post.counterexample.is_some());
}

#[test]
fn test_07_inductive_i64_signed_ranking_catches_negative_drift() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");

    // Valid signed i64 loop over 50,000,000 entities
    let ok_i64 = InductiveLoopSpec {
        name: "signed_i64_50m".into(),
        params: vec![("n".into(), "i64".into())],
        state_vars: vec![InductiveStateVar::new(
            "i",
            "i64",
            i64_lit(0),
            bin("+", fvar("i"), i64_lit(1)),
        )],
        preconditions: vec![
            bin(">=", fvar("n"), i64_lit(0)),
            bin("<=", fvar("n"), i64_lit(50_000_000)),
        ],
        cond: bin("<", fvar("i"), fvar("n")),
        invariants: Vec::new(),
        ranking_measure: None,
        postconditions: vec![bin("==", fvar("i"), fvar("n"))],
    };
    let rep_ok = InductiveThetaVerifier::verify(&mut prover, &ok_i64).unwrap();
    assert!(rep_ok.is_verified, "Signed i64 50M loop must verify: {rep_ok:?}");

    // Buggy signed i64 loop whose ranking measure `i` drifts below 0 (`step = i - 1`, `cond: i > -10`)
    let neg_rank = InductiveLoopSpec {
        name: "signed_negative_ranking".into(),
        params: Vec::new(),
        state_vars: vec![InductiveStateVar::new(
            "i",
            "i64",
            i64_lit(2),
            bin("-", fvar("i"), i64_lit(1)),
        )],
        preconditions: Vec::new(),
        cond: bin(">", fvar("i"), i64_lit(-10)),
        invariants: vec![
            bin(">=", fvar("i"), i64_lit(-10)),
            bin("<=", fvar("i"), i64_lit(2)),
        ],
        // Unbounded-below ranking `i` becomes negative at `i = 0 -> -1`, violating `bvsge(mu_curr, 0)`!
        ranking_measure: Some(fvar("i")),
        postconditions: Vec::new(),
    };
    let rep_neg = InductiveThetaVerifier::verify(&mut prover, &neg_rank).unwrap();
    assert!(!rep_neg.is_verified);
    assert!(!rep_neg.termination_unsat);
    assert_eq!(rep_neg.error_code(), Some(ERR_NON_TERMINATING_PURE_FN));
}

#[test]
fn test_08_verify_wire_theta_func_parses_axiom_surface_100m_loops() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");

    let src = r#"
mod v30_surface_theta

fn count_vertices_100m(n: u64) -> u64 with [pure]
  req n <= 100000000
  ens ret == n {
  loop(i = 0; i < n; i + 1)
}

fn stride_bytes_100m(n: u64) -> u64 with [pure]
  req n <= 100000000
  ens ret == n * 16 {
  loop(i = 0, bytes = 0; i < n; i + 1, bytes + 16)
}
"#;
    let module = parse_wire_module(src);
    assert_eq!(module.decls.len(), 2);

    for decl in &module.decls {
        let WireDecl::Func(func) = decl else {
            panic!("Expected WireDecl::Func");
        };
        let t0 = Instant::now();
        let rep = InductiveThetaVerifier::verify_wire_theta_func(&mut prover, func, &[], None)
            .expect("verify_wire_theta_func must succeed");
        let ms = t0.elapsed().as_secs_f64() * 1000.0;
        assert!(
            rep.is_verified,
            "Surface WireFunc '{}' must verify inductively: {rep:?}",
            func.name
        );
        assert!(
            ms < 100.0,
            "Surface WireFunc '{}' must verify in < 100 ms, took {ms:.2} ms",
            func.name
        );
    }
}

#[test]
fn test_09_symbolic_slice_4gib_f32_and_2gib_f64_o1_bounds_proof() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");

    // 1,073,741,824 f32 elements * 4 bytes = 4,294,967,296 bytes (exact 4 GiB!)
    let cap_4gib_f32: u64 = 1_073_741_824;
    // 268,435,456 f64 elements * 8 bytes = 2,147,483,648 bytes (exact 2 GiB!)
    let cap_2gib_f64: u64 = 268_435_456;

    let spec = SymbolicSliceKernelSpec::new(
        "simt_4gib_f32_and_2gib_f64_kernel",
        vec![
            ("tid".into(), "u64".into()),
            ("entity_count".into(), "u64".into()),
            ("pos_in".into(), "f32".into()),
            ("energy_in".into(), "f64".into()),
        ],
        vec![
            SymbolicSliceBinding {
                slice_name: "positions_f32".into(),
                elem_ty: "f32".into(),
                elem_bytes: 4,
                len_var: "entity_count".into(),
                max_capacity_elements: cap_4gib_f32,
                mutable: true,
            },
            SymbolicSliceBinding {
                slice_name: "energies_f64".into(),
                elem_ty: "f64".into(),
                elem_bytes: 8,
                len_var: "entity_count".into(),
                max_capacity_elements: cap_2gib_f64,
                mutable: true,
            },
        ],
        vec![
            bin(">=", fvar("pos_in"), f64_lit(-1_000_000.0)),
            bin("<=", fvar("pos_in"), f64_lit(1_000_000.0)),
            bin(">=", fvar("energy_in"), f64_lit(0.0)),
            bin("<=", fvar("energy_in"), f64_lit(1_000_000.0)),
        ],
        vec![
            SymbolicSliceAccess {
                slice_name: "positions_f32".into(),
                index: fvar("tid"),
                path_guard: Some(bin("<", fvar("tid"), fvar("entity_count"))),
                is_write: true,
                write_val: Some(bin("+", fvar("pos_in"), f64_lit(1.5))),
            },
            SymbolicSliceAccess {
                slice_name: "energies_f64".into(),
                index: fvar("tid"),
                path_guard: Some(bin("<", fvar("tid"), fvar("entity_count"))),
                is_write: true,
                write_val: Some(bin("*", fvar("energy_in"), f64_lit(0.5))),
            },
        ],
    );

    // Warm Z3 session once, then measure O(1) slice proof latency on exact 4 GiB / 2 GiB capacities.
    let mut warm_spec = spec.clone();
    warm_spec.kernel_name = "simt_warm_slice".into();
    warm_spec.slices[0].max_capacity_elements = cap_4gib_f32 - 1;
    let warm = SymbolicSliceVerifier::verify(&mut prover, &warm_spec).expect("Warm slice ok");
    assert!(warm.is_verified);

    let t0 = Instant::now();
    let rep = SymbolicSliceVerifier::verify(&mut prover, &spec).expect("Slice verifier ok");
    let ms = t0.elapsed().as_secs_f64() * 1000.0;

    assert!(rep.is_verified, "4 GiB f32 + 2 GiB f64 kernel must verify: {rep:?}");
    assert!(rep.mvs_exclusivity_ok);
    assert!(rep.non_vacuity_sat);
    assert!(rep.byte_size_no_overflow_unsat);
    assert!(rep.bounds_safety_unsat);
    assert!(rep.float_nan_inf_free_unsat);
    assert_eq!(rep.max_verified_slice_bytes, 4_294_967_296);
    assert!(
        ms < 100.0,
        "4 GiB symbolic slice bounds + IEEE-754 check must finish in < 100 ms, took {ms:.2} ms"
    );
}

#[test]
fn test_10_symbolic_slice_off_by_one_oob_synthesizes_concrete_z3_witness() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");

    // Case A: Off-by-one SIMT thread guard `idx <= entity_count` instead of `idx < entity_count`
    let off_by_one_guard = SymbolicSliceKernelSpec::new(
        "buggy_off_by_one_guard",
        vec![
            ("idx".into(), "u64".into()),
            ("entity_count".into(), "u64".into()),
        ],
        vec![SymbolicSliceBinding::read_only(
            "vel_x",
            "f32",
            "entity_count",
            1_073_741_824,
        )],
        vec![bin(">=", fvar("entity_count"), u64_lit(16))],
        vec![SymbolicSliceAccess::read("vel_x", fvar("idx"))
            .with_guard(bin("<=", fvar("idx"), fvar("entity_count")))],
    );

    let rep_a = SymbolicSliceVerifier::verify(&mut prover, &off_by_one_guard).unwrap();
    assert!(!rep_a.is_verified);
    assert!(!rep_a.bounds_safety_unsat);
    assert_eq!(rep_a.error_code(), Some(ERR_BUFFER_OUT_OF_BOUNDS));
    let (idx_val, len_val) = rep_a
        .concrete_oob_witness
        .expect("Must extract concrete (index, len_var) OOB witness");
    assert_eq!(
        idx_val, len_val,
        "Under idx <= entity_count, OOB witness must hit exact boundary idx == entity_count"
    );
    assert!(len_val >= 16);

    let err_a = SymbolicSliceVerifier::verify_strict(&mut prover, &off_by_one_guard)
        .expect_err("verify_strict must return BufferOutOfBounds");
    assert_eq!(err_a.error_code(), ERR_BUFFER_OUT_OF_BOUNDS);

    // Case B: `i + 1` stencil read under `i < entity_count` steps out of bounds at `i = entity_count - 1`
    let neighbor_oob = SymbolicSliceKernelSpec::new(
        "buggy_neighbor_plus_one",
        vec![
            ("i".into(), "u64".into()),
            ("entity_count".into(), "u64".into()),
        ],
        vec![SymbolicSliceBinding::read_only(
            "heightmap",
            "f64",
            "entity_count",
            268_435_456,
        )],
        vec![bin(">=", fvar("entity_count"), u64_lit(100))],
        vec![
            SymbolicSliceAccess::read("heightmap", bin("+", fvar("i"), u64_lit(1)))
                .with_guard(bin("<", fvar("i"), fvar("entity_count"))),
        ],
    );
    let rep_b = SymbolicSliceVerifier::verify(&mut prover, &neighbor_oob).unwrap();
    assert!(!rep_b.is_verified);
    assert_eq!(rep_b.error_code(), Some(ERR_BUFFER_OUT_OF_BOUNDS));
    let (idx_b, len_b) = rep_b.concrete_oob_witness.unwrap();
    assert!(
        idx_b >= len_b,
        "Expected evaluated index (i + 1) >= entity_count, got ({idx_b}, {len_b})"
    );
}

#[test]
fn test_11_symbolic_slice_mvs_exclusive_mutable_aliasing_enforced() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");

    // (a) Duplicate mutable slice binding with identical name
    let dup_mut = SymbolicSliceKernelSpec::new(
        "mvs_dup_mut",
        vec![("i".into(), "u64".into()), ("n".into(), "u64".into())],
        vec![
            SymbolicSliceBinding::mutable("pos_x", "f32", "n", 1_000_000),
            SymbolicSliceBinding::mutable("pos_x", "f32", "n", 1_000_000),
        ],
        Vec::new(),
        Vec::new(),
    );
    let rep_dup = SymbolicSliceVerifier::verify(&mut prover, &dup_mut).unwrap();
    assert!(!rep_dup.is_verified);
    assert!(!rep_dup.mvs_exclusivity_ok);
    assert_eq!(rep_dup.error_code(), Some(ERR_PRECONDITION_VIOLATION));

    // (b) Read + Write aliasing on distinct slice bindings backed by the same buffer
    let rw_alias = SymbolicSliceKernelSpec::new(
        "mvs_rw_alias",
        vec![("i".into(), "u64".into()), ("n".into(), "u64".into())],
        vec![
            SymbolicSliceBinding::mutable("pos_out", "f64", "n", 1_000_000),
            SymbolicSliceBinding::read_only("pos_prev_view", "f64", "n", 1_000_000),
        ],
        Vec::new(),
        vec![
            SymbolicSliceAccess::read("pos_prev_view", fvar("i"))
                .with_guard(bin("<", fvar("i"), fvar("n"))),
            SymbolicSliceAccess::write("pos_out", fvar("i"), f64_lit(0.0))
                .with_guard(bin("<", fvar("i"), fvar("n"))),
        ],
    )
    .with_buffer_alias("pos_out", "soa_pos_x_buf")
    .with_buffer_alias("pos_prev_view", "soa_pos_x_buf");

    let rep_rw = SymbolicSliceVerifier::verify(&mut prover, &rw_alias).unwrap();
    assert!(!rep_rw.is_verified);
    assert!(!rep_rw.mvs_exclusivity_ok);

    // (c) Shared read-only (@borrow) views of the same backing buffer ARE permitted under MVS!
    let shared_ro = SymbolicSliceKernelSpec::new(
        "mvs_shared_readonly_ok",
        vec![("i".into(), "u64".into()), ("n".into(), "u64".into())],
        vec![
            SymbolicSliceBinding::read_only("mesh_v0", "f32", "n", 10_000_000),
            SymbolicSliceBinding::read_only("mesh_v1", "f32", "n", 10_000_000),
        ],
        Vec::new(),
        vec![
            SymbolicSliceAccess::read("mesh_v0", fvar("i"))
                .with_guard(bin("<", fvar("i"), fvar("n"))),
            SymbolicSliceAccess::read("mesh_v1", fvar("i"))
                .with_guard(bin("<", fvar("i"), fvar("n"))),
        ],
    )
    .with_buffer_alias("mesh_v0", "static_vertex_buf")
    .with_buffer_alias("mesh_v1", "static_vertex_buf");

    let rep_ro = SymbolicSliceVerifier::verify(&mut prover, &shared_ro).unwrap();
    assert!(rep_ro.is_verified, "Shared @borrow read-only views must pass MVS: {rep_ro:?}");

    // (d) Write to an immutable @borrow slice must fail MVS!
    let write_immut = SymbolicSliceKernelSpec::new(
        "mvs_write_immutable",
        vec![("i".into(), "u64".into()), ("n".into(), "u64".into())],
        vec![SymbolicSliceBinding::read_only("const_weights", "f64", "n", 10_000)],
        Vec::new(),
        vec![
            SymbolicSliceAccess::write("const_weights", fvar("i"), f64_lit(1.0))
                .with_guard(bin("<", fvar("i"), fvar("n"))),
        ],
    );
    let rep_immut = SymbolicSliceVerifier::verify(&mut prover, &write_immut).unwrap();
    assert!(!rep_immut.is_verified);
    assert!(!rep_immut.mvs_exclusivity_ok);
}

#[test]
fn test_12_symbolic_slice_64bit_byte_size_overflow_caught() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");

    // `max_capacity_elements = u64::MAX` with 8-byte `f64` elements allows `len_var >= 2^61`,
    // causing `len_var * 8` to overflow 64-bit unsigned address calculation!
    let ovf_spec = SymbolicSliceKernelSpec::new(
        "overflowing_u64_byte_capacity",
        vec![("i".into(), "u64".into()), ("n".into(), "u64".into())],
        vec![SymbolicSliceBinding {
            slice_name: "unbounded_f64".into(),
            elem_ty: "f64".into(),
            elem_bytes: 8,
            len_var: "n".into(),
            max_capacity_elements: u64::MAX,
            mutable: false,
        }],
        Vec::new(),
        vec![SymbolicSliceAccess::read("unbounded_f64", fvar("i"))
            .with_guard(bin("<", fvar("i"), fvar("n")))],
    );

    let rep = SymbolicSliceVerifier::verify(&mut prover, &ovf_spec).unwrap();
    assert!(!rep.is_verified);
    assert!(rep.mvs_exclusivity_ok);
    assert!(!rep.byte_size_no_overflow_unsat);
    assert_eq!(rep.error_code(), Some(ERR_BUFFER_OUT_OF_BOUNDS));
    let cex = rep.counterexample.as_ref().expect("Must provide overflowing n witness");
    if let Some(SmtValue::BitVec { val: n_val, .. }) = cex.assignments.get("n") {
        assert!(
            n_val.checked_mul(8).is_none(),
            "Witness n={n_val} must genuinely overflow n * 8 in u64"
        );
    } else {
        panic!("Expected BitVec witness for n, got {cex:?}");
    }
}

#[test]
fn test_13_symbolic_slice_f64_and_f32_nan_inf_write_rejected() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");

    // (a) Unguarded `force / mass` written to an `f64` slice (`mass` can be `0.0` -> `NaN` or `±Inf`)
    let div_zero_spec = SymbolicSliceKernelSpec::new(
        "unguarded_accel_write_f64",
        vec![
            ("i".into(), "u64".into()),
            ("entity_count".into(), "u64".into()),
            ("force".into(), "f64".into()),
            ("mass".into(), "f64".into()),
        ],
        vec![SymbolicSliceBinding::mutable(
            "accel_x",
            "f64",
            "entity_count",
            268_435_456,
        )],
        vec![
            bin(">=", fvar("force"), f64_lit(-1_000.0)),
            bin("<=", fvar("force"), f64_lit(1_000.0)),
            // Missing `mass > 0.0`! `mass == 0.0` is allowed by `mass >= 0.0`!
            bin(">=", fvar("mass"), f64_lit(0.0)),
            bin("<=", fvar("mass"), f64_lit(1_000.0)),
        ],
        vec![SymbolicSliceAccess::write(
            "accel_x",
            fvar("i"),
            bin("/", fvar("force"), fvar("mass")),
        )
        .with_guard(bin("<", fvar("i"), fvar("entity_count")))],
    );

    let rep_div = SymbolicSliceVerifier::verify(&mut prover, &div_zero_spec).unwrap();
    assert!(!rep_div.is_verified);
    assert!(rep_div.bounds_safety_unsat);
    assert!(!rep_div.float_nan_inf_free_unsat);
    assert_eq!(rep_div.error_code(), Some(ERR_FLOAT_NAN_OR_INF));
    assert!(rep_div.counterexample.is_some());

    let strict_err = SymbolicSliceVerifier::verify_strict(&mut prover, &div_zero_spec)
        .expect_err("verify_strict must return FloatNanOrInf");
    assert_eq!(strict_err.error_code(), ERR_FLOAT_NAN_OR_INF);

    // (b) Unguarded `vel * scale` written to an `f32` slice (overflows `f32::MAX` to `+Inf`)
    let overflow_f32_spec = SymbolicSliceKernelSpec::new(
        "unbounded_mul_write_f32",
        vec![
            ("i".into(), "u64".into()),
            ("entity_count".into(), "u64".into()),
            ("vel".into(), "f32".into()),
            ("scale".into(), "f32".into()),
        ],
        vec![SymbolicSliceBinding::mutable(
            "vel_x",
            "f32",
            "entity_count",
            1_073_741_824,
        )],
        Vec::new(),
        vec![SymbolicSliceAccess::write(
            "vel_x",
            fvar("i"),
            bin("*", fvar("vel"), fvar("scale")),
        )
        .with_guard(bin("<", fvar("i"), fvar("entity_count")))],
    );
    let rep_ovf = SymbolicSliceVerifier::verify(&mut prover, &overflow_f32_spec).unwrap();
    assert!(!rep_ovf.is_verified);
    assert!(!rep_ovf.float_nan_inf_free_unsat);
    assert_eq!(rep_ovf.error_code(), Some(ERR_FLOAT_NAN_OR_INF));
}

#[test]
fn test_14_combined_inductive_ecs_sweep_268m_entities_under_100ms() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");

    let cap_268m: u64 = 268_435_456; // 2 GiB per f64 SoA column * 6 columns = 12 GiB arena!

    let build_sweep = |tag: &str, max_cap: u64| InductiveEcsSweepSpec {
        loop_spec: InductiveLoopSpec {
            name: format!("openworld_3d_kinematics_{tag}"),
            params: vec![
                ("entity_count".into(), "u64".into()),
                ("dt".into(), "f64".into()),
            ],
            state_vars: vec![InductiveStateVar::new(
                "i",
                "u64",
                u64_lit(0),
                bin("+", fvar("i"), u64_lit(1)),
            )],
            preconditions: vec![
                bin("<=", fvar("entity_count"), u64_lit(max_cap)),
                bin(">=", fvar("dt"), f64_lit(0.0)),
                bin("<=", fvar("dt"), f64_lit(1.0)),
            ],
            cond: bin("<", fvar("i"), fvar("entity_count")),
            invariants: Vec::new(), // Auto-synthesized!
            ranking_measure: None,  // Auto-synthesized!
            postconditions: vec![bin("==", fvar("i"), fvar("entity_count"))],
        },
        slice_spec: SymbolicSliceKernelSpec::new(
            format!("soa_euler_step_{tag}"),
            vec![
                ("px".into(), "f64".into()),
                ("py".into(), "f64".into()),
                ("pz".into(), "f64".into()),
                ("vx".into(), "f64".into()),
                ("vy".into(), "f64".into()),
                ("vz".into(), "f64".into()),
            ],
            vec![
                SymbolicSliceBinding::mutable("pos_x", "f64", "entity_count", cap_268m),
                SymbolicSliceBinding::mutable("pos_y", "f64", "entity_count", cap_268m),
                SymbolicSliceBinding::mutable("pos_z", "f64", "entity_count", cap_268m),
                SymbolicSliceBinding::read_only("vel_x", "f64", "entity_count", cap_268m),
                SymbolicSliceBinding::read_only("vel_y", "f64", "entity_count", cap_268m),
                SymbolicSliceBinding::read_only("vel_z", "f64", "entity_count", cap_268m),
            ],
            vec![
                bin(">=", fvar("px"), f64_lit(-1_000_000.0)),
                bin("<=", fvar("px"), f64_lit(1_000_000.0)),
                bin(">=", fvar("py"), f64_lit(-1_000_000.0)),
                bin("<=", fvar("py"), f64_lit(1_000_000.0)),
                bin(">=", fvar("pz"), f64_lit(-1_000_000.0)),
                bin("<=", fvar("pz"), f64_lit(1_000_000.0)),
                bin(">=", fvar("vx"), f64_lit(-10_000.0)),
                bin("<=", fvar("vx"), f64_lit(10_000.0)),
                bin(">=", fvar("vy"), f64_lit(-10_000.0)),
                bin("<=", fvar("vy"), f64_lit(10_000.0)),
                bin(">=", fvar("vz"), f64_lit(-10_000.0)),
                bin("<=", fvar("vz"), f64_lit(10_000.0)),
            ],
            vec![
                // Notice: NO manual `path_guard` needed on in-loop accesses —
                // `verify_inductive_ecs_sweep` propagates certified `Inv(i) && (i < entity_count)`!
                SymbolicSliceAccess::read("vel_x", fvar("i")),
                SymbolicSliceAccess::read("vel_y", fvar("i")),
                SymbolicSliceAccess::read("vel_z", fvar("i")),
                SymbolicSliceAccess::write(
                    "pos_x",
                    fvar("i"),
                    bin("+", fvar("px"), bin("*", fvar("vx"), fvar("dt"))),
                ),
                SymbolicSliceAccess::write(
                    "pos_y",
                    fvar("i"),
                    bin("+", fvar("py"), bin("*", fvar("vy"), fvar("dt"))),
                ),
                SymbolicSliceAccess::write(
                    "pos_z",
                    fvar("i"),
                    bin("+", fvar("pz"), bin("*", fvar("vz"), fvar("dt"))),
                ),
            ],
        ),
    };

    // Warm lemma cache once, then measure full end-to-end sweep proof latency!
    let warm = verify_inductive_ecs_sweep(&mut prover, &build_sweep("warm", cap_268m - 1)).unwrap();
    assert!(warm.is_verified, "Warm ECS sweep must verify: {warm:?}");

    let t0 = Instant::now();
    let rep = verify_inductive_ecs_sweep(&mut prover, &build_sweep("bench", cap_268m)).unwrap();
    let wall_ms = t0.elapsed().as_secs_f64() * 1000.0;

    assert!(rep.is_verified, "268M-entity 3D ECS sweep must verify: {rep:?}");
    assert!(rep.loop_report.is_verified);
    let sr = rep.slice_report.as_ref().expect("Slice report must be present");
    assert!(sr.is_verified);
    assert_eq!(sr.checked_slices, 6);
    assert_eq!(sr.checked_accesses, 6);
    assert_eq!(sr.max_verified_slice_bytes, 2_147_483_648); // 2 GiB per column
    assert!(
        wall_ms < 100.0,
        "268,435,456-entity inductive 3D ECS sweep must verify in < 100 ms, took {wall_ms:.2} ms"
    );
}

#[test]
fn test_15_combined_inductive_ecs_sweep_catches_stencil_oob_and_loop_fault() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");

    // (a) Valid loop `0..entity_count`, but body reads `pos_x[i + 1]` without clamping!
    let bad_stencil_sweep = InductiveEcsSweepSpec {
        loop_spec: InductiveLoopSpec {
            name: "stencil_loop_ok".into(),
            params: vec![("entity_count".into(), "u64".into())],
            state_vars: vec![InductiveStateVar::new(
                "i",
                "u64",
                u64_lit(0),
                bin("+", fvar("i"), u64_lit(1)),
            )],
            preconditions: vec![
                bin(">=", fvar("entity_count"), u64_lit(4)),
                bin("<=", fvar("entity_count"), u64_lit(268_435_456)),
            ],
            cond: bin("<", fvar("i"), fvar("entity_count")),
            invariants: Vec::new(),
            ranking_measure: None,
            postconditions: vec![bin("==", fvar("i"), fvar("entity_count"))],
        },
        slice_spec: SymbolicSliceKernelSpec::new(
            "bad_lookahead_read",
            Vec::new(),
            vec![SymbolicSliceBinding::read_only(
                "pos_x",
                "f64",
                "entity_count",
                268_435_456,
            )],
            Vec::new(),
            vec![SymbolicSliceAccess::read(
                "pos_x",
                bin("+", fvar("i"), u64_lit(1)),
            )],
        ),
    };

    let rep_a = verify_inductive_ecs_sweep(&mut prover, &bad_stencil_sweep).unwrap();
    assert!(!rep_a.is_verified);
    assert!(rep_a.loop_report.is_verified, "Loop itself is valid");
    let sr_a = rep_a.slice_report.as_ref().unwrap();
    assert!(!sr_a.is_verified);
    assert_eq!(sr_a.error_code(), Some(ERR_BUFFER_OUT_OF_BOUNDS));
    let (oob_idx, oob_len) = sr_a.concrete_oob_witness.unwrap();
    assert_eq!(oob_idx, oob_len, "i + 1 hits exact OOB index == entity_count");

    let err_a = rep_a
        .into_result("stencil_loop_ok")
        .expect_err("into_result must surface BufferOutOfBounds");
    assert_eq!(err_a.error_code(), ERR_BUFFER_OUT_OF_BOUNDS);

    // (b) Broken loop (stride-2 wraparound) short-circuits before slice verification!
    let bad_loop_sweep = InductiveEcsSweepSpec {
        loop_spec: InductiveLoopSpec {
            name: "broken_stride2_sweep".into(),
            params: vec![("entity_count".into(), "u64".into())],
            state_vars: vec![InductiveStateVar::new(
                "i",
                "u64",
                u64_lit(0),
                bin("+", fvar("i"), u64_lit(2)),
            )],
            preconditions: vec![
                bin(">=", fvar("entity_count"), u64_lit(1)),
                bin("<=", fvar("entity_count"), u64_lit(1_000_000)),
            ],
            cond: bin("<", fvar("i"), fvar("entity_count")),
            invariants: Vec::new(),
            ranking_measure: None,
            postconditions: Vec::new(),
        },
        slice_spec: SymbolicSliceKernelSpec::new(
            "never_reached_slice",
            Vec::new(),
            vec![SymbolicSliceBinding::read_only(
                "pos_x",
                "f64",
                "entity_count",
                1_000_000,
            )],
            Vec::new(),
            vec![SymbolicSliceAccess::read("pos_x", fvar("i"))],
        ),
    };
    let rep_b = verify_inductive_ecs_sweep(&mut prover, &bad_loop_sweep).unwrap();
    assert!(!rep_b.is_verified);
    assert!(!rep_b.loop_report.is_verified);
    assert!(rep_b.slice_report.is_none());
    assert_eq!(
        rep_b.loop_report.error_code(),
        Some(ERR_NON_TERMINATING_PURE_FN)
    );
}
