#![forbid(unsafe_code)]

//! AXIOM v2.0.0 Pillar 1A: True IEEE-754 `QF_ABVFP` Floating-Point Verification
//!
//! Covers:
//! - `SmtSort::Float32` (`(_ FloatingPoint 8 24)`) and `SmtSort::Float64` (`(_ FloatingPoint 11 53)`)
//! - `(set-logic ALL)` whenever float variables or float literals appear alongside `BitVec`/`Array`
//! - Exact IEEE-754 bit-pattern constants `((_ to_fp 11 53) #x...)` / `((_ to_fp 8 24) #x...)`
//! - `RNE` floating-point arithmetic (`fp.add`, `fp.sub`, `fp.mul`, `fp.div`, `fp.neg`) and
//!   IEEE-754 comparisons (`fp.eq`, `(not (fp.eq ...))`, `fp.lt`, `fp.leq`, `fp.gt`, `fp.geq`)
//! - Mixed numeric coercion (`ens ret >= 0.0` AND `ens ret >= 0`, plus symbolic integer/float mixes)
//! - Finite parameter preconditions `(and (not (fp.isNaN p)) (not (fp.isInfinite p)))` and
//!   mandatory `E0210_FLOAT_NAN_OR_INF` return finiteness obligation with `ConcreteVal::Float`
//!   Z3 model parsing (`+zero`, `-zero`, `+oo`, `-oo`, `NaN`, `(fp #b... #x... #b...)`)
//! - Valid bounded `f64` & `f32` functions (`leaky_relu_f64`, `verlet_step_f64`, `guarded_div_f64`)
//!   passing BOTH Tier 1 `QF_ABVFP` AND Tier 3 `BundleBuilder` + `axiom_tcb::verify_bundle` in `< 1.5 ms`

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::parse_surface;
use axiom_codec::wire::ast::{WireDecl, WireModule};
use axiom_tcb::verify_bundle;
use axiom_verify::error::{VerificationError, ERR_FLOAT_NAN_OR_INF};
use axiom_verify::tier0::Tier0Checker;
use axiom_verify::tier1::{
    parse_axiom_type_sort, parse_z3_model, ConcreteVal, DijkstraWpEngine, SmtLogic, SmtSort,
    Tier1Engine, VCGen, Z3Config, Z3ProcessDriver,
};
use axiom_verify::tier3::{BundleBuilder, KeyPair, ManifestParams};
use std::time::Instant;

fn parse_wire(src: &str) -> WireModule {
    let surf = parse_surface(src).expect("AXIOM surface module must parse");
    surface_to_wire(&surf).expect("surface_to_wire must succeed")
}

fn verify_tier3_bundle_under_sla(
    driver: &mut Z3ProcessDriver,
    module: &WireModule,
    allowed_capabilities: Vec<String>,
) {
    let kp = KeyPair::from_seed([0x20; 32]);
    let params = ManifestParams {
        allowed_capabilities,
        ..Default::default()
    };
    let bundle =
        BundleBuilder::prove_and_build_tier3_module_bundle(driver, module, &kp, Some(params))
            .expect("Tier 3 LF proof emitter must mint valid PCC bundle for IEEE-754 functions");
    let bundle_json = serde_json::to_string(&bundle).expect("Bundle must serialize to JSON");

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
fn test_ieee754_fpsort_smtlib2_emission_and_mixed_coercion() {
    assert_eq!(parse_axiom_type_sort("f32", true), (SmtSort::Float32, true));
    assert_eq!(parse_axiom_type_sort("f64", true), (SmtSort::Float64, true));
    assert_eq!(SmtSort::Float32.smt_name(), "(_ FloatingPoint 8 24)");
    assert_eq!(SmtSort::Float64.smt_name(), "(_ FloatingPoint 11 53)");

    let src = r#"
mod v20_fp_smt_shape

fn affine_ops(a: f64, b: f64) -> f64 with [div]
  req a >= 0.0
  req b > 1.0
  req a <= 100.0
  req b < 100.0
  req a != -1.0
  ens ret >= 0.0
  ens ret >= 0 {
  (a + b - 0.5) * 2.0 / b
}
"#;
    let module = parse_wire(src);
    let func = match &module.decls[0] {
        WireDecl::Func(f) => f,
        other => panic!("Expected WireDecl::Func, got {other:?}"),
    };
    let vcgen = DijkstraWpEngine::for_func_in_module(func, &module);
    let vcs = vcgen.generate_vcs(func).expect("VCGen must succeed");

    // 1 mandatory E0210_FLOAT_NAN_OR_INF return finiteness VC + 2 ensures VCs
    assert_eq!(vcs.len(), 3, "Expected 1 finite-return VC + 2 ensures VCs");
    assert!(vcs[0].obligation_name.contains(ERR_FLOAT_NAN_OR_INF));

    for vc in &vcs {
        assert_eq!(vc.logic, SmtLogic::All);
        assert!(
            vc.smt_lib2.contains("(set-logic ALL)"),
            "Expected (set-logic ALL) in:\n{}",
            vc.smt_lib2
        );
        assert!(
            vc.smt_lib2
                .contains("(declare-const v_1 (_ FloatingPoint 11 53))")
                && vc
                    .smt_lib2
                    .contains("(declare-const v_2 (_ FloatingPoint 11 53))"),
            "Expected FloatingPoint 11 53 declarations in:\n{}",
            vc.smt_lib2
        );
        assert!(
            vc.smt_lib2.contains("(not (fp.isNaN v_1))")
                && vc.smt_lib2.contains("(not (fp.isInfinite v_1))")
                && vc.smt_lib2.contains("(not (fp.isNaN v_2))")
                && vc.smt_lib2.contains("(not (fp.isInfinite v_2))"),
            "Expected finite-parameter preconditions in:\n{}",
            vc.smt_lib2
        );
    }

    let full = &vcs[1].smt_lib2;
    assert!(full.contains("(fp.add RNE "));
    assert!(full.contains("(fp.sub RNE "));
    assert!(full.contains("(fp.mul RNE "));
    assert!(full.contains("(fp.div RNE "));
    assert!(full.contains("(fp.neg "));
    assert!(full.contains("(fp.geq "));
    assert!(full.contains("(fp.gt "));
    assert!(full.contains("(fp.leq "));
    assert!(full.contains("(fp.lt "));
    assert!(full.contains("(not (fp.eq "));
    // Exact 0.5 bit pattern = 0x3fe0000000000000, 2.0 = 0x4000000000000000
    assert!(full.contains("((_ to_fp 11 53) #x3fe0000000000000)"));
    assert!(full.contains("((_ to_fp 11 53) #x4000000000000000)"));
    // Both `ens ret >= 0.0` (vcs[1]) and `ens ret >= 0` (vcs[2]) coerce to `#x0000000000000000`
    assert!(vcs[2]
        .smt_lib2
        .contains("((_ to_fp 11 53) #x0000000000000000)"));

    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 must start");
    let rep = engine
        .verify_module(&module)
        .expect("Tier 1 verification must succeed");
    assert_eq!(rep.status, "PASSED", "Expected PASSED, got: {rep:?}");
}

#[test]
fn test_bounded_f64_and_f32_kernels_pass_tier1_and_tier3_tcb_under_1_5ms() {
    let src = r#"
mod v20_verified_fp_kernels

fn leaky_relu_f64(x: f64) -> f64 with [pure]
  req x >= -1000.0 && x <= 1000.0
  ens x < 0.0 || ret == x
  ens ret >= -10.0 && ret <= 1000.0 {
  if x >= 0.0 then x else 0.01 * x
}

fn verlet_step_f64(pos: f64, vel: f64, acc: f64, dt: f64) -> f64 with [pure]
  req pos >= -1000.0 && pos <= 1000.0
  req vel >= -1000.0 && vel <= 1000.0
  req acc >= -1000.0 && acc <= 1000.0
  req dt >= 0.0 && dt <= 1.0
  ens ret >= -2500.0 && ret <= 2500.0 {
  let half_acc = 0.5 * acc;
  let dt_sq = dt * dt;
  pos + vel * dt + half_acc * dt_sq
}

fn guarded_div_f64(num: f64, denom: f64) -> f64 with [div]
  req denom >= 1.0 && denom <= 1000.0 && num >= 0.0 && num <= 1000.0
  ens ret >= 0.0 && ret <= 1000.0
  ens ret >= 0 {
  num / denom
}

fn clamp_nonneg_f32(x: f32) -> f32 with [pure]
  req x >= -500.0 && x <= 500.0
  ens ret >= 0.0 && ret <= 500.0
  ens ret >= 0 {
  if x >= 0.0 then x else 0.0
}

fn scale_with_count_f64(x: f64, count: u64) -> f64 with [pure]
  req x >= 0.0 && x <= 10.0
  req count <= 100
  ens ret >= 0.0 && ret <= 1000.0 {
  x * count
}
"#;
    let module = parse_wire(src);
    Tier0Checker::new()
        .verify_module(&module, None)
        .expect("Tier 0 must pass for f64/f32 kernels");

    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 driver must start");
    let t1_report = engine
        .verify_module(&module)
        .expect("Tier 1 QF_ABVFP verification must succeed");
    assert_eq!(
        t1_report.status, "PASSED",
        "All bounded IEEE-754 kernels must verify, got: {t1_report:?}"
    );
    assert_eq!(t1_report.functions.len(), 5);

    // Tier 3 PCC bundle emission + standalone <2,000 LoC TCB verification in < 1.5 ms/cert!
    verify_tier3_bundle_under_sla(&mut engine.prover, &module, vec!["div".into()]);
}

#[test]
fn test_unguarded_div_and_unbounded_mul_overflow_fail_with_e0210_float_nan_or_inf() {
    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 driver must start");

    // 1. Unguarded division `x / y` can produce NaN (0.0 / 0.0), +/-oo (x / 0.0), or subnormal overflow
    let div_mod = parse_wire(
        r#"
mod v20_unguarded_div

fn unguarded_div_f64(x: f64, y: f64) -> f64 with [div] {
  x / y
}
"#,
    );
    let div_func = match &div_mod.decls[0] {
        WireDecl::Func(f) => f,
        other => panic!("Expected Func, got {other:?}"),
    };
    let div_rep = engine
        .verify_function(div_func)
        .expect("Tier 1 must complete on unguarded_div_f64");
    assert!(
        !div_rep.is_verified,
        "Unguarded x / y MUST fail verification"
    );
    let div_cex = div_rep
        .counterexample
        .expect("Counterexample must be synthesized");
    assert_eq!(div_cex.error_code, ERR_FLOAT_NAN_OR_INF);
    let vx = div_cex
        .counterexample_model
        .inputs
        .get("v_1")
        .expect("v_1 must exist");
    let vy = div_cex
        .counterexample_model
        .inputs
        .get("v_2")
        .expect("v_2 must exist");
    assert!(
        vx.is_float() && vy.is_float(),
        "Expected ConcreteVal::Float inputs, got v_1={vx:?}, v_2={vy:?}"
    );
    match div_cex.counterexample_model.evaluated_return {
        ConcreteVal::Float(ret_f) => {
            assert!(
                ret_f.is_nan() || ret_f.is_infinite(),
                "Evaluated return of counterexample must be NaN or +/-Infinity, got {ret_f}"
            );
        }
        other => panic!("Expected ConcreteVal::Float return, got {other:?}"),
    }

    // Tier 3 BundleBuilder must also reject with VerificationError::FloatNanOrInf (E0210)
    let mut z3_drv = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must start");
    let kp = KeyPair::from_seed([0x21; 32]);
    let div_t3_err = BundleBuilder::prove_and_build_tier3_module_bundle(
        &mut z3_drv,
        &div_mod,
        &kp,
        Some(ManifestParams {
            allowed_capabilities: vec!["div".into()],
            ..Default::default()
        }),
    )
    .expect_err("Tier 3 must reject unguarded float division");
    assert_eq!(div_t3_err.error_code(), ERR_FLOAT_NAN_OR_INF);
    assert!(matches!(div_t3_err, VerificationError::FloatNanOrInf { .. }));

    // 2. Unbounded `x * x` with `ens ret >= 0.0` overflows to `+oo` for |x| > 1.34e154!
    // Note: `(fp.geq +oo +0.0)` is TRUE in IEEE-754, so ONLY mandatory E0210 catches this overflow!
    let sq_mod = parse_wire(
        r#"
mod v20_overflow_sq

fn overflow_sq_f64(x: f64) -> f64 with [pure]
  ens ret >= 0.0 {
  x * x
}
"#,
    );
    let sq_func = match &sq_mod.decls[0] {
        WireDecl::Func(f) => f,
        other => panic!("Expected Func, got {other:?}"),
    };
    let sq_rep = engine
        .verify_function(sq_func)
        .expect("Tier 1 must complete on overflow_sq_f64");
    assert!(
        !sq_rep.is_verified,
        "Unbounded x * x MUST fail mandatory NaN/Inf-freedom check"
    );
    let sq_cex = sq_rep
        .counterexample
        .expect("Overflow counterexample must be synthesized");
    assert_eq!(sq_cex.error_code, ERR_FLOAT_NAN_OR_INF);
    let sq_x = sq_cex
        .counterexample_model
        .inputs
        .get("v_1")
        .and_then(ConcreteVal::as_f64)
        .expect("v_1 must be ConcreteVal::Float");
    assert!(
        sq_x.is_finite() && (sq_x * sq_x).is_infinite(),
        "Z3 counterexample x={sq_x:e} must be finite while x*x overflows to +oo"
    );
    assert_eq!(
        sq_cex.counterexample_model.evaluated_return,
        ConcreteVal::Float(f64::INFINITY)
    );

    let sq_t3_err =
        BundleBuilder::prove_and_build_tier3_module_bundle(&mut z3_drv, &sq_mod, &kp, None)
            .expect_err("Tier 3 must reject overflowing x * x");
    assert_eq!(sq_t3_err.error_code(), ERR_FLOAT_NAN_OR_INF);
}

#[test]
fn test_z3_ieee754_fp_model_parser_handles_all_special_and_bit_level_terms() {
    let raw_z3_model = r#"
(model
  (define-fun v_pos_zero () (_ FloatingPoint 11 53) (_ +zero 11 53))
  (define-fun v_neg_zero () (_ FloatingPoint 11 53) (_ -zero 11 53))
  (define-fun v_pos_inf () (_ FloatingPoint 11 53) (_ +oo 11 53))
  (define-fun v_neg_inf () (_ FloatingPoint 11 53) (_ -oo 11 53))
  (define-fun v_nan () (_ FloatingPoint 11 53) (_ NaN 11 53))
  (define-fun v_one () (_ FloatingPoint 11 53) (fp #b0 #b01111111111 #x0000000000000))
  (define-fun v_neg_two_half () (_ FloatingPoint 11 53) (fp #b1 #b10000000000 #b0100000000000000000000000000000000000000000000000000))
  (define-fun v_f32_half () (_ FloatingPoint 8 24) (fp #b0 #x7e #b00000000000000000000000))
)
"#;
    let parsed = parse_z3_model(raw_z3_model).expect("Z3 FP model must parse cleanly");

    let pos_z = parsed["v_pos_zero"].as_f64().unwrap();
    assert_eq!(pos_z.to_bits(), 0.0_f64.to_bits());

    let neg_z = parsed["v_neg_zero"].as_f64().unwrap();
    assert_eq!(neg_z.to_bits(), (-0.0_f64).to_bits());

    assert_eq!(parsed["v_pos_inf"], ConcreteVal::Float(f64::INFINITY));
    assert_eq!(parsed["v_neg_inf"], ConcreteVal::Float(f64::NEG_INFINITY));
    assert!(parsed["v_nan"].as_f64().unwrap().is_nan());
    assert_eq!(parsed["v_one"], ConcreteVal::Float(1.0));
    assert_eq!(parsed["v_neg_two_half"], ConcreteVal::Float(-2.5));
    assert_eq!(parsed["v_f32_half"], ConcreteVal::Float(0.5));
}

#[test]
fn test_ieee754_double_negation_passes_and_float_associativity_refuted() {
    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 driver must start");

    // Exact IEEE-754 identity `-(-x) == x` holds for all finite non-NaN x
    let ok_mod = parse_wire(
        r#"
mod v20_fp_identities

fn double_neg_f64(x: f64) -> f64 with [pure]
  ens ret == x {
  -(-x)
}
"#,
    );
    let ok_rep = engine
        .verify_module(&ok_mod)
        .expect("double_neg_f64 verification must complete");
    assert_eq!(ok_rep.status, "PASSED");

    // Unsound IEEE-754 associativity `(a + b) + c == a + (b + c)` even on bounded inputs!
    let bad_assoc_mod = parse_wire(
        r#"
mod v20_fp_non_assoc

fn assoc_lhs_f64(a: f64, b: f64, c: f64) -> f64 with [pure]
  req a >= -100000000000000000000.0 && a <= 100000000000000000000.0
  req b >= -100000000000000000000.0 && b <= 100000000000000000000.0
  req c >= -100000000000000000000.0 && c <= 100000000000000000000.0
  ens ret == a + (b + c) {
  (a + b) + c
}
"#,
    );
    let assoc_func = match &bad_assoc_mod.decls[0] {
        WireDecl::Func(f) => f,
        other => panic!("Expected Func, got {other:?}"),
    };
    let assoc_rep = engine
        .verify_function(assoc_func)
        .expect("Tier 1 must complete on assoc_lhs_f64");
    assert!(
        !assoc_rep.is_verified,
        "IEEE-754 addition associativity MUST be refuted by Z3"
    );
    let cex = assoc_rep
        .counterexample
        .expect("Concrete float counterexample must be produced");
    let va = cex.counterexample_model.inputs["v_1"].as_f64().unwrap();
    let vb = cex.counterexample_model.inputs["v_2"].as_f64().unwrap();
    let vc = cex.counterexample_model.inputs["v_3"].as_f64().unwrap();
    assert_ne!((va + vb) + vc, va + (vb + vc));
}
