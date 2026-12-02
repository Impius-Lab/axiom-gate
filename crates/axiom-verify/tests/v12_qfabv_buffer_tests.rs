#![forbid(unsafe_code)]

//! AXIOM v1.2.0 Pillar 1A: Verified `QF_AUFBV` Linear Memory Buffers (`crates/axiom-verify`)
//!
//! Covers:
//! - Tier 0: `mem_load_u64` permitted in `[pure]` and `[mem]`; `mem_store_u64` requires `[mem]`
//!   and `"mem"` in `allowed_capabilities` when TCB/manifest capability subset checking is active.
//! - Tier 1: `LINEAR_MEM_MAX_WORDS = 65_536`, `SmtSort::ArrayBv64`, `SmtLogic::QfAufbv`,
//!   mandatory `bvult(idx, #x0000000000010000)` (`E0209_BUFFER_OUT_OF_BOUNDS`) with concrete
//!   Z3 counterexample extraction (`idx >= 65536`), read-after-write, frame preservation (`i != j`),
//!   `Gamma` `(ite cond mem_then mem_else)`, and `K = 32` `Theta` scan/fill loops.
//! - Tier 3: Symbolic `MemOverlay` in `LfProofEmitter` + `< 1.5 ms` `axiom_tcb::verify_bundle`
//!   with `crates/axiom-tcb` completely frozen.
//! - Self-host preservation: `fixtures/selfhost/05_binwire_wasm_compiler.axiom` (`wasm_mem_load_u8`
//!   / `wasm_mem_store_u8`) passes Tier 0 + Tier 1 unchanged.

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::parse_surface;
use axiom_tcb::{verify_bundle, TcbError};
use axiom_verify::error::{
    VerificationError, ERR_BUFFER_OUT_OF_BOUNDS, ERR_EFFECT_ROW_VIOLATION,
};
use axiom_verify::tier0::Tier0Checker;
use axiom_verify::tier1::{
    DijkstraWpEngine, SmtLogic, SmtSort, Tier1Engine, VCGen, Z3Config, Z3ProcessDriver,
    LINEAR_MEM_MAX_WORDS,
};
use axiom_verify::tier3::{BundleBuilder, KeyPair, LfProofEmitter, ManifestParams};
use std::path::PathBuf;
use std::time::Instant;

fn parse_wire(src: &str) -> axiom_codec::wire::ast::WireModule {
    let surf = parse_surface(src).expect("AXIOM surface module must parse");
    surface_to_wire(&surf).expect("surface_to_wire must succeed")
}

fn verify_tier3_bundle_under_sla(
    module: &axiom_codec::wire::ast::WireModule,
    allowed_capabilities: Vec<String>,
) {
    let mut driver = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");
    let kp = KeyPair::from_seed([0x42; 32]);
    let params = ManifestParams {
        allowed_capabilities,
        ..Default::default()
    };
    let bundle =
        BundleBuilder::prove_and_build_tier3_module_bundle(&mut driver, module, &kp, Some(params))
            .expect("Tier 3 LF proof emitter must mint valid PCC bundle");
    let bundle_json = serde_json::to_string(&bundle).expect("Bundle must serialize");

    let cert_count = bundle.proofs.len().max(1);
    let warm = verify_bundle(&bundle_json).expect("Standalone TCB must verify PCC bundle");
    assert_eq!(warm.status, "VERIFIED");
    assert_eq!(warm.trust_tier, 3);

    let mut best_ms = f64::MAX;
    for _ in 0..5 {
        let t0 = Instant::now();
        let rep = verify_bundle(&bundle_json).expect("Standalone TCB must verify PCC bundle");
        assert_eq!(rep.status, "VERIFIED");
        best_ms = best_ms.min(t0.elapsed().as_secs_f64() * 1000.0);
    }
    let per_cert_ms = best_ms / (cert_count as f64);
    assert!(
        per_cert_ms < 1.5,
        "Tier 3 TCB verification must complete in < 1.5 ms/cert, got {per_cert_ms:.3} ms/cert"
    );
}

#[test]
fn test_v12_linear_mem_constants_and_smtlib2_qf_aufbv_emission() {
    assert_eq!(LINEAR_MEM_MAX_WORDS, 65_536);
    assert_eq!(
        SmtSort::ArrayBv64.smt_name(),
        "(Array (_ BitVec 64) (_ BitVec 64))"
    );
    assert_eq!(SmtLogic::QfAufbv.smt_name(), "QF_AUFBV");

    let src = r#"
mod v12_smt_shape

fn store_word(idx: u64, val: u64) -> u64 with [mem]
  req idx < 65536
  ens mem_load_u64(idx) == val
  ens ret == val {
  mem_store_u64(idx, val)
}
"#;
    let module = parse_wire(src);
    let func = match &module.decls[0] {
        axiom_codec::wire::ast::WireDecl::Func(f) => f,
        other => panic!("Expected WireDecl::Func, got {other:?}"),
    };
    let vcgen = DijkstraWpEngine::for_func_in_module(func, &module);
    let vcs = vcgen.generate_vcs(func).expect("VCGen must succeed");
    assert!(vcs.len() >= 3, "Expected bounds VC + 2 ensures VCs");
    for vc in &vcs {
        assert_eq!(vc.logic, SmtLogic::QfAufbv);
        assert!(
            vc.smt_lib2.contains("(set-logic QF_AUFBV)"),
            "Expected QF_AUFBV header in:\n{}",
            vc.smt_lib2
        );
        assert!(
            vc.smt_lib2
                .contains("(declare-const __mem_0 (Array (_ BitVec 64) (_ BitVec 64)))"),
            "Expected __mem_0 array declaration in:\n{}",
            vc.smt_lib2
        );
        assert!(
            !vc.smt_lib2.contains("__mem_post"),
            "__mem_post placeholder must be substituted out in:\n{}",
            vc.smt_lib2
        );
    }
    assert!(
        vcs[0].smt_lib2.contains("(bvult ") && vcs[0].smt_lib2.contains("#x0000000000010000"),
        "Expected mandatory bvult(..., #x0000000000010000) bounds check in:\n{}",
        vcs[0].smt_lib2
    );
    assert!(
        vcs[1].smt_lib2.contains("(select (store __mem_0 "),
        "Expected read-over-write (select (store __mem_0 ...)) in:\n{}",
        vcs[1].smt_lib2
    );
}

#[test]
fn test_v12_store_read_after_write_frame_gamma_and_tcb_capability_gate() {
    let src = r#"
mod v12_mem_rw_and_frame

fn write_and_verify(idx: u64, val: u64) -> u64 with [mem]
  req idx < 65536
  ens mem_load_u64(idx) == val
  ens ret == val {
  mem_store_u64(idx, val)
}

fn overwrite_seq(idx: u64, v1: u64, v2: u64) -> u64 with [mem]
  req idx < 65536
  ens mem_load_u64(idx) == v2
  ens ret == v2 {
  mem_store_u64(idx, v1);
  mem_store_u64(idx, v2);
  mem_load_u64(idx)
}

fn preserve_disjoint_word(i: u64, j: u64, val: u64) -> u64 with [mem]
  req i < 65536
  req j < 65536
  req i != j
  ens mem_load_u64(i) == val
  ens ret == mem_load_u64(j) {
  let prior_j = mem_load_u64(j);
  let _ = mem_store_u64(i, val);
  prior_j
}

fn conditional_write(flag: bool, idx: u64, a: u64, b: u64) -> u64 with [mem]
  req idx < 65536
  ens !flag || mem_load_u64(idx) == a
  ens flag || mem_load_u64(idx) == b
  ens ret == mem_load_u64(idx) {
  if flag then mem_store_u64(idx, a) else mem_store_u64(idx, b)
}
"#;
    let module = parse_wire(src);
    Tier0Checker::new()
        .verify_module(&module, None)
        .expect("Tier 0 must pass for [mem] functions");

    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 driver must start");
    let t1 = engine
        .verify_module(&module)
        .expect("Tier 1 QF_AUFBV verification must succeed");
    assert_eq!(t1.status, "PASSED", "Expected PASSED, got: {t1:?}");

    // Without `"mem"` in `allowed_capabilities`, TCB capability subset check MUST reject!
    let mut driver = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");
    let kp = KeyPair::from_seed([0x19; 32]);
    let unauth_err = BundleBuilder::prove_and_build_tier3_module_bundle(
        &mut driver,
        &module,
        &kp,
        Some(ManifestParams {
            allowed_capabilities: Vec::new(),
            ..Default::default()
        }),
    )
    .expect_err("Missing 'mem' capability in manifest must be rejected by TCB");
    assert!(
        unauth_err.to_string().contains("mem") || format!("{unauth_err:?}").contains("mem"),
        "Expected unauthorized 'mem' capability error, got: {unauth_err:?}"
    );
    let _ = TcbError::CapabilityEscalation {
        unauthorized: "mem".into(),
    };

    // With `"mem"` granted in `allowed_capabilities`, Tier 3 bundle verifies in < 1.5 ms/cert!
    verify_tier3_bundle_under_sla(&module, vec!["mem".into()]);
}

#[test]
fn test_v12_pure_scan_loops_and_bounded_mem_fill_loop_verify_and_tcb() {
    let pure_src = r#"
mod v12_pure_mem_scan

fn read_pair_sum(base: u64) -> u64 with [pure]
  req base < 65535
  req mem_load_u64(base) <= 1000
  req mem_load_u64(base + 1) <= 1000
  ens ret == mem_load_u64(base) + mem_load_u64(base + 1)
  ens ret <= 2000 {
  mem_load_u64(base) + mem_load_u64(base + 1)
}

fn scan_sum_bounded(n: u64) -> u64 with [pure]
  req n <= 16
  ens ret >= 0 {
  loop(i = 0, acc = 0; i < n; i + 1, acc + mem_load_u64(i))
}

fn find_word_bounded(n: u64, needle: u64) -> u64 with [pure]
  req n <= 16
  ens ret <= n {
  loop(i = 0; i < n && mem_load_u64(i) != needle; i + 1)
}

fn scan_large_inductive(n: u64) -> u64 with [pure]
  req n <= 1024
  ens ret == n {
  loop(i = 0; i < n; {
    let _ = mem_load_u64(i);
    i + 1
  })
}
"#;
    let pure_mod = parse_wire(pure_src);
    Tier0Checker::new()
        .verify_module(&pure_mod, None)
        .expect("mem_load_u64 must be permitted in [pure] functions");
    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 driver must start");
    let pure_rep = engine
        .verify_module(&pure_mod)
        .expect("Tier 1 must verify pure scan loops");
    assert_eq!(pure_rep.status, "PASSED", "Got: {pure_rep:?}");
    // Pure module requires zero ambient capabilities in TCB manifest!
    verify_tier3_bundle_under_sla(&pure_mod, Vec::new());

    let fill_src = r#"
mod v12_mem_fill_loop

fn fill_four_words(val: u64) -> u64 with [mem]
  ens mem_load_u64(0) == val
  ens mem_load_u64(1) == val
  ens mem_load_u64(2) == val
  ens mem_load_u64(3) == val
  ens ret == 4 {
  loop(i = 0; i < 4; {
    let _ = mem_store_u64(i, val);
    i + 1
  })
}
"#;
    let fill_mod = parse_wire(fill_src);
    Tier0Checker::new()
        .verify_module(&fill_mod, None)
        .expect("Tier 0 must pass for [mem] fill loop");
    let fill_rep = engine
        .verify_module(&fill_mod)
        .expect("Tier 1 must verify K=32 unrolled fill loop");
    assert_eq!(fill_rep.status, "PASSED", "Got: {fill_rep:?}");
    verify_tier3_bundle_under_sla(&fill_mod, vec!["mem".into()]);
}

#[test]
fn test_v12_tier0_rejects_mem_store_without_mem_effect() {
    let bad_pure = parse_wire(
        r#"
mod v12_bad_pure_store

fn illegal_store(idx: u64, val: u64) -> u64 with [pure]
  req idx < 65536 {
  mem_store_u64(idx, val)
}
"#,
    );
    let err_pure = Tier0Checker::new()
        .verify_module(&bad_pure, None)
        .expect_err("mem_store_u64 inside [pure] must fail Tier 0");
    assert_eq!(err_pure.error_code(), ERR_EFFECT_ROW_VIOLATION);
    match err_pure {
        VerificationError::EffectRowViolation {
            observed_effect,
            is_pure,
            ..
        } => {
            assert_eq!(observed_effect, "mem");
            assert!(is_pure);
        }
        other => panic!("Expected EffectRowViolation, got {other:?}"),
    }

    let bad_io = parse_wire(
        r#"
mod v12_bad_io_store

fn illegal_io_store(idx: u64, val: u64) -> u64 with [io]
  req idx < 65536 {
  mem_store_u64(idx, val)
}
"#,
    );
    let err_io = Tier0Checker::new()
        .verify_module(&bad_io, None)
        .expect_err("mem_store_u64 inside [io] without [mem] must fail Tier 0");
    assert_eq!(err_io.error_code(), ERR_EFFECT_ROW_VIOLATION);
}

#[test]
fn test_v12_tier1_and_tier3_reject_missing_bounds_with_e0209_counterexample() {
    let oob_store_src = r#"
mod v12_oob_store

fn unchecked_store(idx: u64, val: u64) -> u64 with [mem]
  ens ret == val {
  mem_store_u64(idx, val)
}
"#;
    let oob_store_mod = parse_wire(oob_store_src);
    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 driver must start");
    let rep = engine
        .verify_module(&oob_store_mod)
        .expect("Tier 1 engine must complete");
    assert_eq!(rep.status, "FAILED");
    let fn_rep = rep.functions.get("unchecked_store").unwrap();
    assert!(!fn_rep.is_verified);
    let cex = fn_rep
        .counterexample
        .as_ref()
        .expect("Must synthesize E0209 counterexample");
    assert_eq!(cex.error_code, ERR_BUFFER_OUT_OF_BOUNDS);
    let offending_idx = cex
        .counterexample_model
        .inputs
        .get("v_1")
        .and_then(|v| v.as_u64())
        .expect("Counterexample must report concrete offending idx (v_1)");
    assert!(
        offending_idx >= LINEAR_MEM_MAX_WORDS,
        "Expected offending idx >= 65536, got {offending_idx}"
    );

    // Tier 3 LfProofEmitter must also reject with E0209_BUFFER_OUT_OF_BOUNDS!
    let mut driver = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must start");
    let t3_err = LfProofEmitter::emit_module_proofs(&mut driver, &oob_store_mod)
        .expect_err("Tier 3 emitter must reject out-of-bounds store");
    assert_eq!(t3_err.error_code(), ERR_BUFFER_OUT_OF_BOUNDS);

    // Even a function with ZERO `ens` clauses must still fail E0209 when `req idx < 65536` is missing!
    let oob_no_ens = parse_wire(
        r#"
mod v12_oob_no_ens

fn unchecked_load(idx: u64) -> u64 with [pure] {
  mem_load_u64(idx)
}
"#,
    );
    let rep_load = engine
        .verify_module(&oob_no_ens)
        .expect("Tier 1 engine must complete");
    assert_eq!(rep_load.status, "FAILED");
    let load_cex = rep_load
        .functions
        .get("unchecked_load")
        .unwrap()
        .counterexample
        .as_ref()
        .expect("Must report E0209 counterexample even with empty ensures");
    assert_eq!(load_cex.error_code, ERR_BUFFER_OUT_OF_BOUNDS);
    let load_idx = load_cex
        .counterexample_model
        .inputs
        .get("v_1")
        .and_then(|v| v.as_u64())
        .expect("Must report concrete offending idx");
    assert!(load_idx >= LINEAR_MEM_MAX_WORDS);

    // Loop whose upper bound exceeds 65536 must also fail E0209!
    let oob_loop = parse_wire(
        r#"
mod v12_oob_loop

fn scan_past_arena(n: u64) -> u64 with [pure]
  req n <= 100000
  ens ret == n {
  loop(i = 0; i < n; {
    let _ = mem_load_u64(i);
    i + 1
  })
}
"#,
    );
    let rep_loop = engine
        .verify_module(&oob_loop)
        .expect("Tier 1 engine must complete");
    assert_eq!(rep_loop.status, "FAILED");
    let loop_cex = rep_loop
        .functions
        .get("scan_past_arena")
        .unwrap()
        .counterexample
        .as_ref()
        .expect("Must report E0209 on scan loop exceeding 65536");
    assert_eq!(loop_cex.error_code, ERR_BUFFER_OUT_OF_BOUNDS);
    let loop_n = loop_cex
        .counterexample_model
        .inputs
        .get("v_1")
        .and_then(|v| v.as_u64())
        .expect("Must report offending loop bound n > 65536");
    assert!(
        loop_n > LINEAR_MEM_MAX_WORDS,
        "Expected offending loop bound n > 65536, got {loop_n}"
    );
}

#[test]
fn test_v12_preserves_selfhost_05_wasm_mem_u8_compatibility() {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();
    let fixture_path = root.join("fixtures/selfhost/05_binwire_wasm_compiler.axiom");
    let src = std::fs::read_to_string(&fixture_path)
        .expect("05_binwire_wasm_compiler.axiom fixture must exist");
    let module = parse_wire(&src);

    Tier0Checker::new()
        .verify_module(&module, None)
        .expect("Selfhost 05_binwire_wasm_compiler.axiom must pass Tier 0 unchanged");
    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 driver must start");
    let rep = engine
        .verify_module(&module)
        .expect("Selfhost 05_binwire_wasm_compiler.axiom must pass Tier 1 unchanged");
    assert_eq!(rep.status, "PASSED");
}
