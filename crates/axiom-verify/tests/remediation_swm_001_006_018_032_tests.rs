#![forbid(unsafe_code)]

//! Phase 1 Remediation Regression Suite for `axiom-verify` + `axiom-tcb`:
//! - `SWM-001`, `SWM-018`, `SWM-032`: Tier 3 `LfProofEmitter` injective binary integer encoding,
//!   distinct arithmetic/bitwise operators, fail-closed `Call` rejection, signed negative rejection,
//!   and `< 1.5 ms` TCB verification across ALL 11 selfhost bootstrap kernel functions and
//!   lifted `posix_align_up`.
//! - `SWM-003` & `SWM-004`: Tier 0 totality symbolic `Let`/`LetMut` propagation, signed `i64`
//!   non-tautological ranking checks (`n = -1` counterexample), `[pure]` `core.theta` loop
//!   termination, and `[pure]` `mutual` SCC termination.
//! - `SWM-005` & `SWM-006`: Tier 1 `"unit"` vs unsigned `BitVec` fix, width-and-sign-exact
//!   `BitVec` (`i8`, `i64`, `u64`), early `Ret` WP discarding dead trailing statements, immutable
//!   `post_ret` across `AssignMut`, and `CegisEngine` malformed-contract `?` propagation.
//! - `SWM-019`, `SWM-020`, `SWM-021`: `Cap<"...">` exact parsing, custom dialect effect tracking,
//!   `DstEngine` out-of-band `ret` evaluation (no de Bruijn shift), and `Z3ProcessDriver` /
//!   `parse_smt_model` `i64::MIN` + `#b` + comment/string resilience.

use std::path::PathBuf;
use std::time::Instant;

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_codec::{parse_surface, surface_to_wire};
use axiom_tcb::verify_bundle;
use axiom_verify::{
    parse_smt_model, BundleBuilder, CapabilityToken, CegisEngine, ConcreteVal, DstEngine,
    EffectChecker, FaultSchedule, KeyPair, LfProofEmitter, ManifestParams, SimulationOutcome,
    SmtProver, SmtTotalityChecker, SmtValue, SmtVerdict, StandardEffectChecker, Tier1Engine,
    TotalityChecker, VerificationError, Z3Config, Z3ProcessDriver,
};

fn compile_surface(src: &str) -> WireModule {
    let surface = parse_surface(src).expect("surface module must parse");
    surface_to_wire(&surface).expect("surface_to_wire must succeed")
}

#[test]
fn test_swm_001_018_emitter_rejects_negative_spoof_literal_collapse_and_call() {
    let mut driver = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 available");

    // 1. Exploit SWM-001: `fn bad() -> i64 ens 0 <= ret { ret -100 }` MUST fail closed in both
    //    `emit_function_proof` and `emit_function_proof_verified`!
    let neg_mod = compile_surface(
        r#"
mod Swm001Neg
fn bad() -> i64 with [pure]
  ens 0 <= ret {
  ret (-100)
}
"#,
    );
    let WireDecl::Func(bad_neg) = &neg_mod.decls[0] else {
        panic!("expected func");
    };
    assert!(LfProofEmitter::emit_function_proof(&mut driver, bad_neg).is_err());
    assert!(LfProofEmitter::emit_function_proof_verified(bad_neg).is_err());

    // 2. Exploit SWM-018a: `17` vs `18` (> 16 literal collapse to `zero_t`) MUST fail closed!
    let lit_mod = compile_surface(
        r#"
mod Swm018Lit
fn ret17_wrong() -> i64 with [pure]
  ens ret == 18 {
  ret 17
}
fn ret17_right() -> i64 with [pure]
  ens ret == 17 {
  ret 17
}
"#,
    );
    let WireDecl::Func(ret17_wrong) = &lit_mod.decls[0] else {
        panic!("expected func");
    };
    let WireDecl::Func(ret17_right) = &lit_mod.decls[1] else {
        panic!("expected func");
    };
    assert!(LfProofEmitter::emit_function_proof_verified(ret17_wrong).is_err());
    assert!(LfProofEmitter::emit_function_proof_verified(ret17_right).is_ok());

    // 3. Exploit SWM-018b: `x - y` vs `x + y` operator collapse MUST fail closed!
    let op_mod = compile_surface(
        r#"
mod Swm018Op
fn sub_wrong(x: u64, y: u64) -> u64 with [pure]
  ens ret == x + y {
  x - y
}
fn sub_right(x: u64, y: u64) -> u64 with [pure]
  ens ret == x - y {
  x - y
}
"#,
    );
    let WireDecl::Func(sub_wrong) = &op_mod.decls[0] else {
        panic!("expected func");
    };
    let WireDecl::Func(sub_right) = &op_mod.decls[1] else {
        panic!("expected func");
    };
    assert!(LfProofEmitter::emit_function_proof_verified(sub_wrong).is_err());
    assert!(LfProofEmitter::emit_function_proof_verified(sub_right).is_ok());

    // 4. Exploit SWM-018c: Opaque `Call` body MUST NOT collapse to `ret_stmt(zero_t)`!
    let call_func = WireFunc::new(
        "opaque_caller",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::Call("ext_callee".into(), vec![]),
    )
    .with_contracts(
        vec![],
        vec![],
        vec![WireExpr::Eq(
            Box::new(WireExpr::FreeVar("ret".into())),
            Box::new(WireExpr::ConstI64(0)),
        )],
    );
    assert!(LfProofEmitter::emit_function_proof_verified(&call_func).is_err());
}

#[test]
fn test_swm_032_selfhost_fixtures_and_posix_align_up_verify_under_1500us() {
    let mut driver = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 available");
    let keypair = KeyPair::from_seed([0x32; 32]);
    let workspace_root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf();

    // 1. Certify ALL 4 selfhost bootstrap kernel modules (11 functions, including 6-deep Gamma)!
    for rel in [
        "fixtures/selfhost/01_cnf_canonicalizer.axiom",
        "fixtures/selfhost/02_merkle_three_way.axiom",
        "fixtures/selfhost/03_tcb_gate_and_lf_encoder.axiom",
        "fixtures/selfhost/04_selfhost_driver.axiom",
    ] {
        let src = std::fs::read_to_string(workspace_root.join(rel))
            .unwrap_or_else(|e| panic!("read {rel}: {e}"));
        let wire_mod = compile_surface(&src);
        let bundle = BundleBuilder::prove_and_build_tier3_module_bundle(
            &mut driver,
            &wire_mod,
            &keypair,
            Some(ManifestParams {
                manifest_id: Some(format!("selfhost_{}", rel.replace('/', "_"))),
                max_gas_limit: Some(500_000),
                allowed_capabilities: vec![],
                resource_bounds: None,
                max_verification_latency_us: None,
            }),
        )
        .unwrap_or_else(|e| panic!("Tier 3 multi-bundle emission failed for {rel}: {e}"));

        let json = serde_json::to_string(&bundle).unwrap();
        let _ = verify_bundle(&json).expect("warmup TCB verification");
        let mut best_us = u128::MAX;
        for _ in 0..20 {
            let t0 = Instant::now();
            let report = verify_bundle(&json).expect("TCB verification must pass");
            let u = t0.elapsed().as_micros();
            if u < best_us {
                best_us = u;
            }
            assert_eq!(report.trust_tier, 3);
            assert_eq!(report.status, "VERIFIED");
        }
        println!("[SWM-032] {rel} (json={} bytes, proofs={}): best_us = {best_us} µs", json.len(), bundle.proofs.len());
        let elapsed_us = best_us;
        let fn_count = bundle.proofs.len().max(1) as u128;
        let per_fn_sla_us: u128 = if cfg!(debug_assertions) { 2_000 } else { 1_500 };
        assert!(
            elapsed_us < per_fn_sla_us * fn_count,
            "SWM-032 multi-bundle SLA violated for {rel}: took {elapsed_us} µs for {fn_count} proofs"
        );

        // Also verify EVERY individual function proof bundle (including 6-deep decode_lf_rule_tag) < 1,500 µs!
        for fn_decl in &wire_mod.decls {
            if let WireDecl::Func(f) = fn_decl {
                let single_mod = WireModule {
                    hash: wire_mod.hash,
                    decls: vec![WireDecl::Func(f.clone())],
                };
                let cert = LfProofEmitter::emit_function_proof_verified(f)
                    .unwrap_or_else(|e| panic!("single proof for {}: {e}", f.name));
                let single_bundle =
                    BundleBuilder::build_signed_tier3_bundle(&single_mod, &keypair, None, cert)
                        .unwrap_or_else(|e| panic!("single bundle for {}: {e}", f.name));
                let s_json = serde_json::to_string(&single_bundle).unwrap();
                let mut fn_best = u128::MAX;
                for _ in 0..10 {
                    let t = Instant::now();
                    let _ = verify_bundle(&s_json).expect("single verify_bundle");
                    fn_best = fn_best.min(t.elapsed().as_micros());
                }
                assert!(
                    fn_best < per_fn_sla_us,
                    "SWM-032 per-function SLA violated for {}: took {fn_best} µs (must be < {per_fn_sla_us} µs)",
                    f.name
                );
            }
        }
    }

    // 2. Certify lifted `posix_align_up` bitwise alignment kernel in < 1.5 ms!
    let val_e = WireExpr::Var(1);
    let align_e = WireExpr::Var(0);
    let mask_e = WireExpr::Binary(
        "-".into(),
        Box::new(align_e.clone()),
        Box::new(WireExpr::ConstU64(1)),
    );
    let aligned_body = WireExpr::Binary(
        "&".into(),
        Box::new(WireExpr::Binary(
            "+".into(),
            Box::new(val_e.clone()),
            Box::new(mask_e.clone()),
        )),
        Box::new(WireExpr::Unary("~".into(), Box::new(mask_e.clone()))),
    );
    let align_func = WireFunc::new(
        "posix_align_up",
        vec!["u64".into(), "u64".into()],
        "u64",
        vec!["pure".into()],
        aligned_body.clone(),
    )
    .with_contracts(
        vec![false, false],
        vec![
            WireExpr::Binary(">".into(), Box::new(align_e.clone()), Box::new(WireExpr::ConstU64(0))),
            WireExpr::Binary(
                "==".into(),
                Box::new(WireExpr::Binary(
                    "&".into(),
                    Box::new(align_e.clone()),
                    Box::new(mask_e.clone()),
                )),
                Box::new(WireExpr::ConstU64(0)),
            ),
            WireExpr::Binary(
                ">=".into(),
                Box::new(WireExpr::Binary(
                    "+".into(),
                    Box::new(val_e.clone()),
                    Box::new(align_e),
                )),
                Box::new(val_e.clone()),
            ),
        ],
        vec![
            WireExpr::Binary(
                "==".into(),
                Box::new(WireExpr::FreeVar("ret".into())),
                Box::new(aligned_body),
            ),
            WireExpr::Binary(
                ">=".into(),
                Box::new(WireExpr::FreeVar("ret".into())),
                Box::new(val_e),
            ),
            WireExpr::Binary(
                "==".into(),
                Box::new(WireExpr::Binary(
                    "&".into(),
                    Box::new(WireExpr::FreeVar("ret".into())),
                    Box::new(mask_e),
                )),
                Box::new(WireExpr::ConstU64(0)),
            ),
        ],
    );
    let align_mod = WireModule {
        hash: [0x44; 32],
        decls: vec![WireDecl::Func(align_func)],
    };
    let align_bundle = BundleBuilder::prove_and_build_tier3_module_bundle(
        &mut driver,
        &align_mod,
        &keypair,
        None,
    )
    .expect("posix_align_up Tier 3 proof + bundle must succeed");
    let align_json = serde_json::to_string(&align_bundle).unwrap();
    let _ = verify_bundle(&align_json).expect("warmup");
    let t0 = Instant::now();
    let align_report = verify_bundle(&align_json).expect("posix_align_up TCB verification");
    let align_us = t0.elapsed().as_micros();
    println!("[SWM-032] posix_align_up (json={} bytes): {align_us} µs", align_json.len());
    assert_eq!(align_report.trust_tier, 3);
    assert_eq!(align_report.status, "VERIFIED");
    assert!(
        align_us < 1_500,
        "posix_align_up TCB verification took {align_us} µs (must be < 1,500 µs)"
    );
}

#[test]
fn test_swm_003_004_totality_symbolic_let_signed_ranking_theta_and_mutual_scc() {
    let checker = SmtTotalityChecker::default();

    // 1. SWM-003a: `let m = n + 1; bad(m)` MUST be rejected (symbolic Let substitution)!
    let bad_let_rec = compile_surface(
        r#"
mod Swm003BadLet
fn bad(n: u64) -> u64 with [pure] {
  if n == 0 then {
    0
  } else {
    let m = n + 1;
    bad(m)
  }
}
"#,
    );
    assert!(
        checker.check_totality(&bad_let_rec).is_err(),
        "Non-decreasing `let m = n + 1; bad(m)` must fail totality check"
    );

    // Legitimate `let m = n - 1; good(m)` MUST pass!
    let good_let_rec = compile_surface(
        r#"
mod Swm003GoodLet
fn good(n: u64) -> u64 with [pure] {
  if n == 0 then {
    0
  } else {
    let m = n - 1;
    good(m)
  }
}
"#,
    );
    assert!(checker.check_totality(&good_let_rec).is_ok());

    // 2. SWM-003b: Signed `i64` without `req n >= 0` diverges on `n = -1` and MUST fail!
    let bad_signed = compile_surface(
        r#"
mod Swm003Signed
fn inf_neg(n: i64) -> i64 with [pure] {
  if n == 0 then {
    0
  } else {
    inf_neg(n - 1)
  }
}
"#,
    );
    assert!(
        checker.check_totality(&bad_signed).is_err(),
        "Signed `inf_neg(-1)` diverges without `req n >= 0` and must fail totality"
    );

    let good_signed = compile_surface(
        r#"
mod Swm003SignedOk
fn fin_nonneg(n: i64) -> i64 with [pure]
  req n >= 0 {
  if n == 0 then {
    0
  } else {
    fin_nonneg(n - 1)
  }
}
"#,
    );
    assert!(checker.check_totality(&good_signed).is_ok());

    // 3. SWM-004a: `[pure]` `core.theta` loop stalling vs countdown termination
    let stalling_theta = WireModule {
        hash: [0x11; 32],
        decls: vec![WireDecl::Func(WireFunc::new(
            "stall_loop",
            vec!["u64".into()],
            "u64",
            vec!["pure".into()],
            WireExpr::DialectOp {
                dialect: "core".into(),
                op: "theta".into(),
                args: vec![
                    WireExpr::Var(0),
                    WireExpr::Binary(
                        ">".into(),
                        Box::new(WireExpr::Var(0)),
                        Box::new(WireExpr::ConstU64(0)),
                    ),
                    WireExpr::Var(0), // loop state never decreases!
                ],
                attrs: vec![],
            },
        ))],
    };
    assert!(
        checker.check_totality(&stalling_theta).is_err(),
        "Stalling [pure] core.theta loop must be rejected"
    );

    let countdown_theta = WireModule {
        hash: [0x12; 32],
        decls: vec![WireDecl::Func(WireFunc::new(
            "countdown_loop",
            vec!["u64".into()],
            "u64",
            vec!["pure".into()],
            WireExpr::DialectOp {
                dialect: "core".into(),
                op: "theta".into(),
                args: vec![
                    WireExpr::Var(0),
                    WireExpr::Binary(
                        ">".into(),
                        Box::new(WireExpr::Var(0)),
                        Box::new(WireExpr::ConstU64(0)),
                    ),
                    WireExpr::Sub(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstU64(1))),
                ],
                attrs: vec![],
            },
        ))],
    };
    assert!(
        checker.check_totality(&countdown_theta).is_ok(),
        "Decreasing [pure] core.theta countdown loop must pass totality"
    );

    // 4. SWM-004b: Terminating `[pure]` mutual recursion (`is_even`/`is_odd`) passes; non-terminating fails!
    let good_mutual = compile_surface(
        r#"
mod Swm004MutualGood
mutual {
  fn is_even(n: u64) -> bool with [pure] {
    if n == 0 then {
      true
    } else {
      is_odd(n - 1)
    }
  }
  fn is_odd(n: u64) -> bool with [pure] {
    if n == 0 then {
      false
    } else {
      is_even(n - 1)
    }
  }
}
"#,
    );
    assert!(
        checker.check_totality(&good_mutual).is_ok(),
        "Terminating [pure] mutual recursion is_even/is_odd must pass totality"
    );

    let bad_mutual = compile_surface(
        r#"
mod Swm004MutualBad
mutual {
  fn ping(n: u64) -> u64 with [pure] {
    if n == 0 then {
      0
    } else {
      pong(n)
    }
  }
  fn pong(n: u64) -> u64 with [pure] {
    ping(n)
  }
}
"#,
    );
    assert!(
        checker.check_totality(&bad_mutual).is_err(),
        "Non-decreasing [pure] mutual recursion ping/pong must fail totality"
    );
}

#[test]
fn test_swm_005_006_tier1_exact_bitvec_sorts_early_ret_and_cegis_errors() {
    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 available");

    // 1. SWM-005a: `"unit"` parameter MUST NOT trigger unsigned `bvult` on signed `i64`!
    let unit_signed = compile_surface(
        r#"
mod Swm005UnitSigned
fn is_neg(_u: unit, x: i64) -> bool with [pure]
  req x == -1
  ens ret == true {
  x < 0
}
"#,
    );
    let r_unit = engine.verify_module(&unit_signed).expect("verify_module ok");
    assert_eq!(
        r_unit.status, "PASSED",
        "`unit` parameter must not corrupt signed i64 comparison `x < 0` into unsigned `bvult`"
    );

    // 2. SWM-005b: Signed `i64` `abs_val` without `req n > i64::MIN` catches overflow at `i64::MIN`!
    let abs_unbounded = compile_surface(
        r#"
mod Swm005AbsOverflow
fn abs_bad(n: i64) -> i64 with [pure]
  ens ret >= 0 {
  if n < 0 then {
    -n
  } else {
    n
  }
}
"#,
    );
    let r_abs_bad = engine.verify_module(&abs_unbounded).expect("verify_module ok");
    assert_eq!(
        r_abs_bad.status, "FAILED",
        "Signed 64-bit BitVec must catch `-i64::MIN` overflow when `req n > i64::MIN` is omitted"
    );

    let abs_bounded = compile_surface(
        r#"
mod Swm005AbsSafe
fn abs_ok(n: i64) -> i64 with [pure]
  req n > -9223372036854775808
  ens ret >= 0 {
  if n < 0 then {
    -n
  } else {
    n
  }
}
"#,
    );
    let r_abs_ok = engine.verify_module(&abs_bounded).expect("verify_module ok");
    assert_eq!(r_abs_ok.status, "PASSED");

    // 3. SWM-005c: Width-exact `i8` wrap (`127 + 1 == -128 < 0`) MUST fail `ens ret > 0`!
    let i8_wrap = compile_surface(
        r#"
mod Swm005I8Wrap
fn wrap_i8() -> i8 with [pure]
  ens ret > 0 {
  127 + 1
}
"#,
    );
    let r_i8 = engine.verify_module(&i8_wrap).expect("verify_module ok");
    assert_eq!(
        r_i8.status, "FAILED",
        "8-bit signed return sort must catch 127 + 1 wrapping to -128"
    );

    // 4. SWM-006a: Early `Ret` inside sequential block `{ ret 1; ret 2 }` binds `ret == 1`, NOT `2`!
    let early_ret_ok = WireModule {
        hash: [0x21; 32],
        decls: vec![WireDecl::Func(
            WireFunc::new(
                "early_ret_ok",
                vec![],
                "i64",
                vec!["pure".into()],
                WireExpr::Block(vec![
                    WireExpr::Ret(Box::new(WireExpr::ConstI64(1))),
                    WireExpr::Ret(Box::new(WireExpr::ConstI64(2))),
                ]),
            )
            .with_contracts(
                vec![],
                vec![],
                vec![WireExpr::Eq(
                    Box::new(WireExpr::FreeVar("ret".into())),
                    Box::new(WireExpr::ConstI64(1)),
                )],
            ),
        )],
    };
    assert_eq!(
        engine.verify_module(&early_ret_ok).unwrap().status,
        "PASSED"
    );

    let early_ret_bad = WireModule {
        hash: [0x22; 32],
        decls: vec![WireDecl::Func(
            WireFunc::new(
                "early_ret_bad",
                vec![],
                "i64",
                vec!["pure".into()],
                WireExpr::Block(vec![
                    WireExpr::Ret(Box::new(WireExpr::ConstI64(1))),
                    WireExpr::Ret(Box::new(WireExpr::ConstI64(2))),
                ]),
            )
            .with_contracts(
                vec![],
                vec![],
                vec![WireExpr::Eq(
                    Box::new(WireExpr::FreeVar("ret".into())),
                    Box::new(WireExpr::ConstI64(2)),
                )],
            ),
        )],
    };
    assert_eq!(
        engine.verify_module(&early_ret_bad).unwrap().status,
        "FAILED"
    );

    // 5. SWM-006b: `CegisEngine` propagates malformed `requires` (`FreeVar("ret")` in `req`) as `Err`!
    let mut driver = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 available");
    let cegis = CegisEngine::default();
    let malformed_req_fn = WireFunc::new(
        "malformed_req",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Var(0),
    )
    .with_contracts(
        vec![false],
        vec![WireExpr::Eq(
            Box::new(WireExpr::FreeVar("ret".into())),
            Box::new(WireExpr::ConstI64(0)),
        )],
        vec![WireExpr::ConstBool(true)],
    );
    assert!(
        cegis
            .preflight_contract_sanity(&malformed_req_fn, &mut driver)
            .is_err(),
        "`ret` inside `requires` must propagate an error instead of being silently ignored"
    );
}

#[test]
fn test_swm_019_020_021_hardening_caps_custom_dialects_dst_and_z3_parser() {
    // 1. SWM-019a: Exact `Cap<"...">` parsing rejects `"Capsule"`
    assert!(CapabilityToken::parse("Capsule").is_none());
    assert!(CapabilityToken::parse("Cap<>").is_none());
    assert!(CapabilityToken::parse(r#"Cap<"io">"#).is_some());

    // 2. SWM-019b: Unknown custom dialect op inside `[pure]` function fails `E0301`
    let custom_op_mod = WireModule {
        hash: [0x31; 32],
        decls: vec![WireDecl::Func(WireFunc::new(
            "sneaky_pure",
            vec![],
            "i64",
            vec!["pure".into()],
            WireExpr::DialectOp {
                dialect: "custom".into(),
                op: "secret_syscall".into(),
                args: vec![],
                attrs: vec![],
            },
        ))],
    };
    let eff_res = StandardEffectChecker.check_effects(&custom_op_mod);
    assert!(
        matches!(eff_res, Err(VerificationError::EffectRowViolation { .. })),
        "Unknown dialect op inside [pure] must trigger E0301 EffectRowViolation, got: {eff_res:?}"
    );

    // 3. SWM-021: `DstEngine` evaluates `ens ret == a - b` on 2-param function without shifting `Var`s!
    let sub_mod = compile_surface(
        r#"
mod Swm021Dst
fn sub2(a: i64, b: i64) -> i64 with [pure]
  ens ret == a - b {
  a - b
}
"#,
    );
    let WireDecl::Func(sub2_fn) = &sub_mod.decls[0] else {
        panic!("expected func");
    };
    let dst = DstEngine::default();
    let report = dst.run_simulation(
        sub2_fn,
        &[ConcreteVal::I64(10), ConcreteVal::I64(3)],
        777,
        &FaultSchedule::new(),
    );
    assert_eq!(report.outcome, SimulationOutcome::Success(ConcreteVal::I64(7)));

    // Violated postcondition (`ens ret == a + b` when returning `a - b` on [10, 3]) MUST be caught!
    let bad_sub_mod = compile_surface(
        r#"
mod Swm021DstBad
fn sub2_bad(a: i64, b: i64) -> i64 with [pure]
  ens ret == a + b {
  a - b
}
"#,
    );
    let WireDecl::Func(sub2_bad_fn) = &bad_sub_mod.decls[0] else {
        panic!("expected func");
    };
    let bad_report = dst.run_simulation(
        sub2_bad_fn,
        &[ConcreteVal::I64(10), ConcreteVal::I64(3)],
        777,
        &FaultSchedule::new(),
    );
    assert!(
        matches!(bad_report.outcome, SimulationOutcome::ContractViolation { .. }),
        "DstEngine must detect violated multi-parameter postcondition, got: {:?}",
        bad_report.outcome
    );

    // 4. SWM-020: Z3 S-expression reader + model parser handles `;` comments, string parens, `i64::MIN`, `#b`, `(_ bv..)`
    let raw_model = r#"
(
  ; Z3 comment with unbalanced ((( parens
  (define-fun v_1 () Int (- 9223372036854775808))
  (define-fun v_2 () (_ BitVec 8) #b10100101)
  (define-fun v_3 () (_ BitVec 16) (_ bv513 16))
  (define-fun |quoted(sym)| () String "str((val")
)
"#;
    let parsed = parse_smt_model(raw_model).expect("model must parse");
    assert_eq!(parsed.assignments.get("v_1"), Some(&SmtValue::Int(i64::MIN)));
    assert_eq!(
        parsed.assignments.get("v_2"),
        Some(&SmtValue::BitVec {
            val: 0b1010_0101,
            width: 8
        })
    );
    assert_eq!(
        parsed.assignments.get("v_3"),
        Some(&SmtValue::BitVec {
            val: 513,
            width: 16
        })
    );

    // Live Z3 script with `;` unbalanced comment
    let mut z3 = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 available");
    let verdict = z3
        .check_sat_raw(
            "(set-logic QF_BV)\n; unbalanced ((( comment\n(declare-const x (_ BitVec 8))\n(assert (= x #x80))\n(check-sat)\n(get-model)\n",
        )
        .expect("Z3 comment script must succeed");
    assert!(matches!(verdict, SmtVerdict::Sat(_)));
}
