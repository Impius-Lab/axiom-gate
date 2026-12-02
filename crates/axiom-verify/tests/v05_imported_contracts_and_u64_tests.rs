#![forbid(unsafe_code)]

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::parse_surface;
use axiom_tcb::verify_bundle;
use axiom_verify::{
    BundleBuilder, KeyPair, Tier0Checker, Tier1Engine, VerificationError, Z3Config,
    Z3ProcessDriver,
};

fn parse_wire_mod(src: &str) -> axiom_codec::wire::ast::WireModule {
    let surface = parse_surface(src).expect("Surface AXIOM should parse");
    surface_to_wire(&surface).expect("Surface-to-Wire lowering should succeed")
}

#[test]
fn test_v05_extern_import_tier0_effect_propagation_and_tier1_tier3_pcc() {
    let valid_caller_src = r#"
mod multi_caller

fn geom_math__aabb_min(a: u64, b: u64) -> u64 with [pure]
  ens ret <= a
  ens ret <= b {
  extern_import()
}

fn axiom_std__clamp_u64(x: u64, lo: u64, hi: u64) -> u64 with [pure]
  req lo <= hi
  ens ret >= lo
  ens ret <= hi {
  extern_import()
}

fn crypto_math__fnv1a_step(hash: u64, byte_val: u64) -> u64 with [pure]
  ens ret == (hash ^ byte_val) * 1099511628211 {
  extern_import()
}

fn bounded_box_edge(raw_x: u64, cap: u64) -> u64 with [pure]
  req cap >= 10
  ens ret <= cap {
  let c = axiom_std__clamp_u64(raw_x, 10, cap);
  geom_math__aabb_min(c, cap)
}

fn hash_clamped_coord(raw_x: u64) -> u64 with [pure]
  ens ret == (14695981039346656037 ^ axiom_std__clamp_u64(raw_x, 0, 255)) * 1099511628211 {
  let byte_v = axiom_std__clamp_u64(raw_x, 0, 255);
  crypto_math__fnv1a_step(14695981039346656037, byte_v)
}
"#;

    let module = parse_wire_mod(valid_caller_src);

    // 1. Tier 0 effect & totality verification passes cleanly
    let t0 = Tier0Checker::new()
        .verify_module(&module, None)
        .expect("Tier 0 must accept pure extern_import contracts and callers");
    assert!(t0.effect_summary.module_observed.len() <= 1);

    // 2. Tier 1 Z3 QF_UFBV verification passes for callers while skipping stub bodies (0 obligations on stubs)
    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 process should start");
    let t1 = engine
        .verify_module(&module)
        .expect("Tier 1 QF_UFBV must run cleanly");
    assert_eq!(t1.status, "PASSED");
    assert_eq!(t1.functions["geom_math__aabb_min"].obligations_count, 0);
    assert_eq!(t1.functions["axiom_std__clamp_u64"].obligations_count, 0);
    assert_eq!(t1.functions["crypto_math__fnv1a_step"].obligations_count, 0);
    assert!(t1.functions["bounded_box_edge"].is_verified);
    assert!(t1.functions["bounded_box_edge"].obligations_count > 0);
    assert!(t1.functions["hash_clamped_coord"].is_verified);
    assert!(t1.functions["hash_clamped_coord"].obligations_count > 0);

    // 3. Tier 3 LF Proof-Carrying Code bundle minting & standalone <2,000 LoC TCB check
    let mut driver = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 should start");
    let kp = KeyPair::from_seed([0x55; 32]);
    let bundle =
        BundleBuilder::prove_and_build_tier3_module_bundle(&mut driver, &module, &kp, None)
            .expect("Tier 3 LF emitter must mint valid PCC bundle for multi-module callers");

    let bundle_json = serde_json::to_string(&bundle).unwrap();
    let t0_tcb = std::time::Instant::now();
    let tcb_report = verify_bundle(&bundle_json).expect("TCB must accept multi-module PCC bundle");
    let elapsed_us = t0_tcb.elapsed().as_micros();
    assert_eq!(tcb_report.status, "VERIFIED");
    assert_eq!(tcb_report.trust_tier, 3);
    assert!(
        elapsed_us < 15_000,
        "TCB verification exceeded latency bound: {elapsed_us} us"
    );
}

#[test]
fn test_v05_extern_import_precondition_and_effect_violations_rejected() {
    // Effect violation: `[pure]` caller invoking `[io]` imported contract stub
    let bad_effect_src = r#"
mod bad_eff

fn host_log__write_u64(v: u64) -> u64 with [io] {
  extern_import()
}

fn sneaky_pure(x: u64) -> u64 with [pure] {
  host_log__write_u64(x)
}
"#;
    let bad_eff_mod = parse_wire_mod(bad_effect_src);
    let eff_err = Tier0Checker::new()
        .verify_module(&bad_eff_mod, None)
        .expect_err("Pure caller invoking [io] extern_import must fail Tier 0");
    assert!(matches!(
        eff_err,
        VerificationError::EffectRowViolation { .. }
    ));

    // Precondition violation: caller calls `axiom_std__clamp_u64(x, 100, 50)` violating `req lo <= hi`
    let bad_pre_src = r#"
mod bad_pre

fn axiom_std__clamp_u64(x: u64, lo: u64, hi: u64) -> u64 with [pure]
  req lo <= hi
  ens ret >= lo
  ens ret <= hi {
  extern_import()
}

fn broken_caller(x: u64) -> u64 with [pure]
  ens ret <= 50 {
  axiom_std__clamp_u64(x, 100, 50)
}
"#;
    let bad_pre_mod = parse_wire_mod(bad_pre_src);
    let mut engine = Tier1Engine::new(Z3Config::default()).unwrap();
    let pre_rep = engine
        .verify_module(&bad_pre_mod)
        .expect("Tier 1 engine should return structured failure report");
    assert_eq!(pre_rep.status, "FAILED");
    assert!(!pre_rep.functions["broken_caller"].is_verified);
    assert!(pre_rep.functions["broken_caller"].counterexample.is_some());
}

#[test]
fn test_v05_bounded_u64_tier3_lf_rules_verify_in_tcb() {
    let u64_suite_src = r#"
mod bounded_u64_suite

fn sat_sub_u64(a: u64, b: u64) -> u64 with [pure]
  ens ret <= a
  ens a < b || ret == a - b
  ens a >= b || ret == 0 {
  if a >= b then {
    a - b
  } else {
    0
  }
}

fn mod_add_u64(a: u64, b: u64, m: u64) -> u64 with [pure]
  req m > 0
  req a < m
  req b < m
  ens ret < m {
  if a >= m - b then {
    a - (m - b)
  } else {
    a + b
  }
}

fn mod_sub_u64(a: u64, b: u64, m: u64) -> u64 with [pure]
  req m > 0
  req a < m
  req b < m
  ens ret < m {
  if a >= b then {
    a - b
  } else {
    (a + m) - b
  }
}

fn bump_end_u64(off: u64, sz: u64, cap: u64) -> u64 with [pure]
  req off <= cap
  req sz <= cap - off
  ens ret <= cap
  ens ret >= off {
  off + sz
}
"#;

    let module = parse_wire_mod(u64_suite_src);
    let mut driver = Z3ProcessDriver::new(Z3Config::default()).unwrap();
    let kp = KeyPair::from_seed([0x77; 32]);
    let bundle =
        BundleBuilder::prove_and_build_tier3_module_bundle(&mut driver, &module, &kp, None)
            .expect("All bounded-u64 kernels must synthesize Tier 3 LF proofs");
    let json = serde_json::to_string(&bundle).unwrap();
    let report = verify_bundle(&json).expect("TCB must verify bounded-u64 bundle");
    assert_eq!(report.status, "VERIFIED");
}
