#![forbid(unsafe_code)]

//! Wave 1 / Frontier 1A (`v10-f1a-lang`) Stratified Verification & Execution Tests:
//! - Structured `type` records (`RecordConstruct`, `FieldAccess`, struct params & struct return `ret.field`)
//! - Exhaustive `match / case` destructuring & literal dispatch
//! - Bounded `loop` (`core.theta` 1-carrier, multi-carrier, struct-carrier, and `> 32` inductive loops)
//! - `[pure]` Verified Recursion (`sum_to`, `fib`, plus soundness rejection of buggy contracts & non-terminating loops/recursion)
//! - End-to-end Tier 0 + Tier 1 Z3 `QF_BV` + Tier 3 PCC (`axiom_tcb::verify_bundle` < 1.5 ms) + `WireInterpreter` execution!

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::parse_surface;
use axiom_runtime::{RuntimeValue, WireInterpreter};
use axiom_tcb::verify_bundle;
use axiom_verify::{
    BundleBuilder, KeyPair, Tier0Checker, Tier1Engine, Z3Config, Z3ProcessDriver,
};
use std::time::Instant;

fn parse_wire(src: &str) -> axiom_codec::wire::ast::WireModule {
    let surf = parse_surface(src).expect("Surface AXIOM must parse");
    surface_to_wire(&surf).expect("surface_to_wire must succeed")
}

fn assert_tiers_0_1_3_pass(module: &axiom_codec::wire::ast::WireModule) {
    // Tier 0: Effect rows + totality ranking metrics
    Tier0Checker::new()
        .verify_module(module, None)
        .expect("Tier 0 totality & effect verification must pass");

    // Tier 1: Dijkstra WP + Z3 QF_BV
    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 driver must start");
    let t1 = engine
        .verify_module(module)
        .expect("Tier 1 VCgen must run cleanly");
    assert_eq!(
        t1.status, "PASSED",
        "Expected Tier 1 PASSED, got report: {t1:?}"
    );

    // Tier 3: LF PCC certificate generation + <2,000 LoC TCB verification in < 1.5 ms
    let mut driver = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");
    let kp = KeyPair::from_seed([0xA1; 32]);
    let bundle = BundleBuilder::prove_and_build_tier3_module_bundle(&mut driver, module, &kp, None)
        .expect("Tier 3 LF proof emitter must mint valid PCC bundle");
    let bundle_json = serde_json::to_string(&bundle).expect("Bundle must serialize");

    // Warmup & measure standalone TCB verification latency (min of 5 runs to filter OS scheduling jitter)
    let cert_count = bundle.proofs.len().max(1);
    let tcb_report = verify_bundle(&bundle_json).expect("Standalone TCB must verify PCC bundle");
    let mut best_ms = f64::MAX;
    for _ in 0..5 {
        let t0 = Instant::now();
        let rep = verify_bundle(&bundle_json).expect("Standalone TCB must verify PCC bundle");
        assert_eq!(rep.status, "VERIFIED");
        best_ms = best_ms.min(t0.elapsed().as_secs_f64() * 1000.0);
    }
    let per_cert_ms = best_ms / (cert_count as f64);
    assert_eq!(tcb_report.status, "VERIFIED");
    assert_eq!(tcb_report.trust_tier, 3);
    assert!(
        per_cert_ms < 1.5,
        "Tier 3 TCB verification must complete in < 1.5 ms/cert, actual: {per_cert_ms:.3} ms/cert ({best_ms:.3} ms total for {cert_count} certs)"
    );
}

#[test]
fn test_f1a_structs_and_match_destructuring_verify_tcb_and_execute() {
    let src = r#"
mod f1a_struct_match

type Pair = { a: u64, b: u64 }

fn pair_sum(p: Pair) -> u64 with [pure]
  req p.a <= 1000000
  req p.b <= 1000000
  ens ret == p.a + p.b {
  p.a + p.b
}

fn swap_pair(p: Pair) -> Pair with [pure]
  ens ret.a == p.b
  ens ret.b == p.a {
  match p {
    case Pair { a: x, b: y } => Pair { a: y, b: x }
  }
}

fn dispatch_code(op: u64, p: Pair) -> u64 with [pure]
  req p.a <= 1000
  req p.b <= 1000
  ens ret <= 2000 {
  match op {
    case 0 => p.a,
    case 1 => p.b,
    case _ => p.a + p.b
  }
}

fn run_demo(x: u64, y: u64) -> u64 with [pure]
  req x <= 500
  req y <= 500
  ens ret == y + x {
  let orig = Pair { a: x, b: y };
  let flipped = swap_pair(orig);
  match flipped {
    case Pair { a, b } => a + b
  }
}
"#;

    let module = parse_wire(src);
    assert_tiers_0_1_3_pass(&module);

    let mut interp = WireInterpreter::new(&module);
    let val = interp
        .eval_func("run_demo", vec![RuntimeValue::U64(17), RuntimeValue::U64(25)])
        .expect("WireInterpreter must execute struct + match + call");
    assert_eq!(val, RuntimeValue::U64(42));
}

#[test]
fn test_f1a_bounded_loops_single_multivar_struct_and_inductive_verify_and_execute() {
    let src = r#"
mod f1a_verified_loops

type State = { i: u64, acc: u64 }

fn count_up_bounded(n: u64) -> u64 with [pure]
  req n <= 20
  ens ret == n {
  loop(i = 0; i < n; i + 1)
}

fn triangle_sum_loop(n: u64) -> u64 with [pure]
  req n <= 16
  ens ret * 2 == n * (n - 1) {
  loop(i = 0, acc = 0; i < n; i + 1, acc + i)
}

fn struct_loop_counter(n: u64) -> u64 with [pure]
  req n <= 16
  ens ret == n {
  let done: State = loop(s = State { i: 0, acc: 0 }; s.i < n; State { i: s.i + 1, acc: s.acc + 1 });
  done.acc
}

fn inductive_large_bound_loop(n: u64) -> u64 with [pure]
  req n <= 1000000
  ens ret == n {
  loop(i = 0; i < n; i + 1)
}
"#;

    let module = parse_wire(src);
    assert_tiers_0_1_3_pass(&module);

    let mut interp = WireInterpreter::new(&module);
    assert_eq!(
        interp
            .eval_func("triangle_sum_loop", vec![RuntimeValue::U64(10)])
            .unwrap(),
        RuntimeValue::U64(45)
    );
    assert_eq!(
        interp
            .eval_func("struct_loop_counter", vec![RuntimeValue::U64(12)])
            .unwrap(),
        RuntimeValue::U64(12)
    );
}

#[test]
fn test_f1a_pure_verified_recursion_verify_tcb_and_execute() {
    let src = r#"
mod f1a_verified_recursion

fn sum_to(n: u64) -> u64 with [pure]
  req n <= 1000
  ens ret * 2 == n * (n + 1) {
  if n == 0 then {
    0
  } else {
    n + sum_to(n - 1)
  }
}

fn countdown_zero(n: u64) -> u64 with [pure]
  req n <= 500
  ens ret == 0 {
  if n == 0 then {
    0
  } else {
    countdown_zero(n - 1)
  }
}
"#;

    let module = parse_wire(src);
    assert_tiers_0_1_3_pass(&module);

    let mut interp = WireInterpreter::new(&module);
    assert_eq!(
        interp
            .eval_func("sum_to", vec![RuntimeValue::U64(10)])
            .unwrap(),
        RuntimeValue::U64(55)
    );
    assert_eq!(
        interp
            .eval_func("countdown_zero", vec![RuntimeValue::U64(25)])
            .unwrap(),
        RuntimeValue::U64(0)
    );
}

#[test]
fn test_f1a_negative_soundness_rejects_buggy_struct_loop_and_recursion() {
    // 1. Buggy struct postcondition (`p.a + p.b` claimed `== p.a + p.a`) MUST fail Tier 1 Z3
    let bad_struct = parse_wire(
        r#"
mod bad_struct_mod
type Pair = { a: u64, b: u64 }
fn bad_sum(p: Pair) -> u64 with [pure]
  ens ret == p.a + p.a {
  p.a + p.b
}
"#,
    );
    let mut engine = Tier1Engine::new(Z3Config::default()).unwrap();
    let rep1 = engine.verify_module(&bad_struct).unwrap();
    assert_eq!(rep1.status, "FAILED", "Buggy struct contract must fail Tier 1");

    // 2. Non-terminating `[pure]` loop (`i + 0`) MUST fail Tier 0 totality
    let bad_loop = parse_wire(
        r#"
mod bad_loop_mod
fn inf_loop(n: u64) -> u64 with [pure]
  req n > 0 {
  loop(i = 0; i < n; i + 0)
}
"#,
    );
    assert!(
        Tier0Checker::new().verify_module(&bad_loop, None).is_err(),
        "Non-decreasing [pure] loop must be rejected by Tier 0 totality"
    );

    // 3. Non-decreasing `[pure]` recursion (`bad_rec(n)`) MUST fail Tier 0 totality
    let bad_rec = parse_wire(
        r#"
mod bad_rec_mod
fn bad_rec(n: u64) -> u64 with [pure]
  ens ret == 42 {
  if n == 0 then 42 else bad_rec(n)
}
"#,
    );
    assert!(
        Tier0Checker::new().verify_module(&bad_rec, None).is_err(),
        "Non-decreasing [pure] recursion must be rejected by Tier 0 totality"
    );

    // 4. Terminating recursion with wrong base case (`1` instead of `0`) MUST fail Tier 1 Z3
    let wrong_rec_contract = parse_wire(
        r#"
mod bad_rec_vc
fn wrong_sum(n: u64) -> u64 with [pure]
  req n <= 100
  ens ret * 2 == n * (n + 1) {
  if n == 0 then 1 else n + wrong_sum(n - 1)
}
"#,
    );
    let rep_rec = engine.verify_module(&wrong_rec_contract).unwrap();
    assert_eq!(
        rep_rec.status, "FAILED",
        "Recursive function with wrong base case must fail Tier 1 inductive contract check"
    );
}
