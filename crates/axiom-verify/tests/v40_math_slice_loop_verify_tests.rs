#![forbid(unsafe_code)]

use std::time::Instant;

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::parse_surface;
use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_tcb::verify_bundle;
use axiom_verify::error::{
    VerificationError, ERR_BUFFER_OUT_OF_BOUNDS, ERR_FLOAT_NAN_OR_INF,
};
use axiom_verify::tier0::Tier0Checker;
use axiom_verify::tier1::{InductiveThetaVerifier, Tier1Engine, Z3Config, Z3ProcessDriver};
use axiom_verify::tier3::{BundleBuilder, KeyPair, ManifestParams};

fn parse_to_wire(src: &str) -> WireModule {
    let surf = parse_surface(src).unwrap_or_else(|e| panic!("Surface parse failed: {e}\n{src}"));
    surface_to_wire(&surf).unwrap_or_else(|e| panic!("surface_to_wire failed: {e}"))
}

fn certify_and_verify_tcb_under_budget(module: &WireModule, allowed_caps: Vec<String>) {
    Tier0Checker::new()
        .verify_module(module, None)
        .expect("Tier 0 effect and totality checks must pass");

    let mut t1 = Tier1Engine::new(Z3Config::default()).expect("Z3 process must spawn");
    let r1 = t1
        .verify_module(module)
        .expect("Tier 1 Z3 verification must execute cleanly");
    assert_eq!(
        r1.status, "PASSED",
        "Expected Tier 1 module verification PASSED, got: {r1:#?}"
    );

    let mut driver = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must spawn");
    let kp = KeyPair::from_seed([0x40; 32]);
    let params = ManifestParams {
        allowed_capabilities: allowed_caps,
        ..Default::default()
    };
    let bundle = BundleBuilder::prove_and_build_tier3_module_bundle(
        &mut driver,
        module,
        &kp,
        Some(params),
    )
    .expect("Tier 3 LF proof emitter must mint valid PCC bundle");
    let bundle_json = serde_json::to_string(&bundle).expect("Bundle must serialize to JSON");

    let cert_count = bundle.proofs.len().max(1);
    let warm = verify_bundle(&bundle_json).expect("Standalone TCB must verify PCC bundle");
    assert_eq!(warm.status, "VERIFIED");
    assert_eq!(warm.trust_tier, 3);

    let mut best_ms = f64::MAX;
    for _ in 0..7 {
        let t0 = Instant::now();
        let rep = verify_bundle(&bundle_json).expect("Standalone TCB must verify PCC bundle");
        assert_eq!(rep.status, "VERIFIED");
        best_ms = best_ms.min(t0.elapsed().as_secs_f64() * 1000.0);
    }
    let per_cert_ms = best_ms / (cert_count as f64);
    assert!(
        per_cert_ms < 1.5,
        "Standalone axiom_tcb::verify_bundle must complete in < 1.5 ms/cert, took {per_cert_ms:.3} ms/cert (total {best_ms:.3} ms for {cert_count} certs)"
    );
    if cert_count == 1 {
        assert!(
            best_ms < 1.5,
            "Single-function PCC bundle must verify in < 1.5 ms, took {best_ms:.3} ms"
        );
    }
}

#[test]
fn test_v40_z3_rejects_negative_or_unguarded_sqrt_and_rsqrt() {
    let mut t1 = Tier1Engine::new(Z3Config::default()).expect("Z3 must spawn");

    // 1. Concrete negative sqrt_f64(-1.0) -> ERR_FLOAT_NAN_OR_INF
    let m_neg_sqrt = parse_to_wire(
        r#"mod neg_sqrt_mod
fn bad_sqrt_const() -> f64 with [pure] {
  sqrt_f64(-1.0)
}
"#,
    );
    let rep1 = t1.verify_module(&m_neg_sqrt).expect("Z3 query must succeed");
    assert_eq!(rep1.status, "FAILED");
    let cex1 = rep1.functions["bad_sqrt_const"]
        .counterexample
        .as_ref()
        .expect("counterexample required");
    assert_eq!(cex1.error_code, ERR_FLOAT_NAN_OR_INF);

    // 2. Unguarded symbolic sqrt_f32(x) -> ERR_FLOAT_NAN_OR_INF
    let m_unguarded_sqrt = parse_to_wire(
        r#"mod unguarded_sqrt_mod
fn bad_sqrt_sym(x: f32) -> f32 with [pure] {
  sqrt_f32(x)
}
"#,
    );
    let rep2 = t1
        .verify_module(&m_unguarded_sqrt)
        .expect("Z3 query must succeed");
    assert_eq!(rep2.status, "FAILED");
    assert_eq!(
        rep2.functions["bad_sqrt_sym"]
            .counterexample
            .as_ref()
            .unwrap()
            .error_code,
        ERR_FLOAT_NAN_OR_INF
    );

    // 3. Zero / non-positive rsqrt_f64(0.0) -> ERR_FLOAT_NAN_OR_INF
    let m_zero_rsqrt = parse_to_wire(
        r#"mod zero_rsqrt_mod
fn bad_rsqrt_zero() -> f64 with [pure] {
  rsqrt_f64(0.0)
}
"#,
    );
    let rep3 = t1.verify_module(&m_zero_rsqrt).expect("Z3 query must succeed");
    assert_eq!(rep3.status, "FAILED");
    assert_eq!(
        rep3.functions["bad_rsqrt_zero"]
            .counterexample
            .as_ref()
            .unwrap()
            .error_code,
        ERR_FLOAT_NAN_OR_INF
    );
}

#[test]
fn test_v40_z3_rejects_overflowing_exp_fma_and_f64_to_f32() {
    let mut t1 = Tier1Engine::new(Z3Config::default()).expect("Z3 must spawn");

    // 1. exp_f64(1000.0) exceeds 709.0 threshold -> +Inf -> ERR_FLOAT_NAN_OR_INF
    let m_exp = parse_to_wire(
        r#"mod exp_overflow_mod
fn bad_exp() -> f64 with [pure] {
  exp_f64(1000.0)
}
"#,
    );
    let rep_exp = t1.verify_module(&m_exp).expect("Z3 query must succeed");
    assert_eq!(rep_exp.status, "FAILED");
    assert_eq!(
        rep_exp.functions["bad_exp"]
            .counterexample
            .as_ref()
            .unwrap()
            .error_code,
        ERR_FLOAT_NAN_OR_INF
    );

    // 2. f64_to_f32(10^40) exceeds f32::MAX (3.4028234e38) -> +Inf -> ERR_FLOAT_NAN_OR_INF
    let m_cast = parse_to_wire(
        r#"mod cast_overflow_mod
fn bad_downcast() -> f32 with [pure] {
  f64_to_f32(10000000000000000000000000000000000000000.0)
}
"#,
    );
    let rep_cast = t1.verify_module(&m_cast).expect("Z3 query must succeed");
    assert_eq!(rep_cast.status, "FAILED");
    assert_eq!(
        rep_cast.functions["bad_downcast"]
            .counterexample
            .as_ref()
            .unwrap()
            .error_code,
        ERR_FLOAT_NAN_OR_INF
    );

    // 3. Overflowing fma_f64(10^160, 10^160, 0.0) -> +Inf -> ERR_FLOAT_NAN_OR_INF
    let m_fma = parse_to_wire(
        r#"mod fma_overflow_mod
fn bad_fma() -> f64 with [pure] {
  let c40: f64 = 10000000000000000000000000000000000000000.0;
  let c160: f64 = c40 * c40 * c40 * c40;
  fma_f64(c160, c160, 0.0)
}
"#,
    );
    let rep_fma = t1.verify_module(&m_fma).expect("Z3 query must succeed");
    assert_eq!(rep_fma.status, "FAILED");
    assert_eq!(
        rep_fma.functions["bad_fma"]
            .counterexample
            .as_ref()
            .unwrap()
            .error_code,
        ERR_FLOAT_NAN_OR_INF
    );
}

#[test]
fn test_v40_slice_load_rejects_oob_boundary_and_accepts_multi_gb_pure_slice() {
    let mut t1 = Tier1Engine::new(Z3Config::default()).expect("Z3 must spawn");

    // 1. Off-by-one `req idx <= len` allows `idx == len` -> MUST fail with ERR_BUFFER_OUT_OF_BOUNDS!
    let m_oob = parse_to_wire(
        r#"mod slice_oob_mod
fn bad_slice_read(idx: u64, len: u64) -> f32 with [pure]
  req len > 0
  req idx <= len
{
  slice_load_f32(idx, len)
}
"#,
    );
    let rep_oob = t1.verify_module(&m_oob).expect("Z3 query must succeed");
    assert_eq!(rep_oob.status, "FAILED");
    let cex = rep_oob.functions["bad_slice_read"]
        .counterexample
        .as_ref()
        .expect("OOB counterexample expected");
    assert_eq!(cex.error_code, ERR_BUFFER_OUT_OF_BOUNDS);

    // 2. Guarded multi-GB read-only slice (`len == 1_073_741_824` = 4 GiB f32 / 8 GiB f64, no 65,536 cap!)
    let m_ok = parse_to_wire(
        r#"mod slice_multi_gb_mod
fn read_huge_slices(idx: u64, len: u64) -> f64 with [pure]
  req len == 1073741824
  req idx < len
{
  let a: f32 = slice_load_f32(idx, len);
  let b: f64 = slice_load_f64(idx, len);
  fma_f64(f32_to_f64(min_f32(max_f32(a, -10.0), 10.0)), 0.5, min_f64(max_f64(b, -10.0), 10.0))
}
"#,
    );
    certify_and_verify_tcb_under_budget(&m_ok, vec!["pure".into()]);
}

#[test]
fn test_v40_typed_float_linear_memory_effects_bounds_and_forwarding() {
    // 1. Calling mem_load_f64 inside [pure] MUST fail Tier 0 EffectRowViolation (requires [mem])
    let m_bad_eff = parse_to_wire(
        r#"mod mem_eff_bad
fn illegal_pure_load(idx: u64) -> f64 with [pure]
  req idx < 64
{
  mem_load_f64(idx)
}
"#,
    );
    let eff_err = Tier0Checker::new()
        .verify_module(&m_bad_eff, None)
        .expect_err("mem_load_f64 in [pure] must fail Tier 0");
    assert!(
        matches!(eff_err, VerificationError::EffectRowViolation { .. }),
        "Expected EffectRowViolation, got {eff_err:?}"
    );

    // 2. Out-of-bounds mem_store_f32(65536, 1.0) MUST fail Tier 1 with ERR_BUFFER_OUT_OF_BOUNDS
    let m_oob_mem = parse_to_wire(
        r#"mod mem_oob_f32
fn oob_store_f32() -> f32 with [mem] {
  mem_store_f32(65536, 1.0)
}
"#,
    );
    Tier0Checker::new().verify_module(&m_oob_mem, None).unwrap();
    let mut t1 = Tier1Engine::new(Z3Config::default()).unwrap();
    let rep_oob = t1.verify_module(&m_oob_mem).unwrap();
    assert_eq!(rep_oob.status, "FAILED");
    assert_eq!(
        rep_oob.functions["oob_store_f32"]
            .counterexample
            .as_ref()
            .unwrap()
            .error_code,
        ERR_BUFFER_OUT_OF_BOUNDS
    );

    // 3. Valid [mem] store-to-load forwarding for both f64 and f32 + Tier 3 PCC certification
    let m_valid_mem = parse_to_wire(
        r#"mod mem_valid_float
fn roundtrip_f64(idx: u64, val: f64) -> f64 with [mem]
  req idx < 1024
  req val >= -500.0 && val <= 500.0
  ens ret == val
{
  let _w: f64 = mem_store_f64(idx, val);
  mem_load_f64(idx)
}

fn roundtrip_f32(idx: u64, val: f32) -> f32 with [mem]
  req idx < 1024
  req val >= -50.0 && val <= 50.0
  ens ret == val
{
  let _w: f32 = mem_store_f32(idx, val);
  mem_load_f32(idx)
}
"#,
    );
    certify_and_verify_tcb_under_budget(&m_valid_mem, vec!["mem".into()]);
}

#[test]
fn test_v40_all_pure_casts_math_and_pack_intrinsics_verify_end_to_end() {
    let m_all = parse_to_wire(
        r#"mod all_v40_intrinsics_mod
fn exercise_f64_math(x: f64, k: i64) -> f64 with [pure]
  req x >= 0.0 && x <= 10.0
  req k >= -100 && k <= 100
  ens ret >= 0.0
{
  let a: f64 = abs_f64(-x);
  let fl: f64 = floor_f64(a);
  let sq: f64 = sqrt_f64(fl + 1.0);
  let rsq: f64 = rsqrt_f64(sq + 1.0);
  let tr: f64 = sin_f64(x) * cos_f64(x);
  let ex: f64 = exp_f64(min_f64(tr, 2.0));
  let fk: f64 = min_f64(max_f64(i64_to_f64(k), -100.0), 100.0);
  let fused: f64 = fma_f64(rsq, ex, abs_f64(fk));
  max_f64(fused, 0.0)
}

fn exercise_casts_and_pack(u_small: u32, u_big: u64, d: f64) -> u64 with [pure]
  req u_small <= 1000
  req u_big <= 1000
  req d >= -100.0 && d <= 100.0
{
  let f1: f32 = u32_to_f32(u_small);
  let f2: f32 = u64_to_f32(u_big);
  let f3: f32 = f64_to_f32(d);
  let clamped: f32 = min_f32(max_f32(abs_f32(f3), 0.0), 1.0);
  let px: u32 = pack_bgra8_f32(clamped, 0.25, 0.5, 1.0);
  let sat32: u32 = f32_to_u32_sat(floor_f32(f1) + f2);
  let up: f64 = f32_to_f64(u32_to_f32(px & 255) + u32_to_f32(sat32 & 255));
  f32_to_u64_sat(f64_to_f32(min_f64(max_f64(up, 0.0), 1000.0)))
}
"#,
    );
    certify_and_verify_tcb_under_budget(&m_all, vec!["pure".into()]);
}

#[test]
fn test_v40_64_and_256_step_multicarrier_raymarch_and_bisection_pcc_under_1_5ms() {
    // 64-step & 256-step multi-carrier raymarch + bisection module using helper calls,
    // sin_f32, cos_f32, sqrt_f32, rsqrt_f32, exp_f32, fma_f32, slice_load_f32, and pack_bgra8_f32!
    let shader_mod = parse_to_wire(
        r#"mod raymarch_v40_shader

fn sdf_displaced_sphere(t: f32, radius: f32) -> f32 with [pure]
  req t >= 0.0 && t <= 200.0
  req radius >= 0.5 && radius <= 4.0
  ens ret >= 0.02 && ret <= 2.0
{
  let wave: f32 = 0.1 * sin_f32(t) * cos_f32(t);
  let raw_d: f32 = abs_f32(t - (6.0 + radius)) + wave;
  min_f32(max_f32(raw_d, 0.02), 2.0)
}

fn shade_raymarch_64(px: u64, slice_len: u64) -> u32 with [pure]
  req slice_len >= 1024
  req px < slice_len
  ens ret >= 4278190080
{
  let raw_rad: f32 = slice_load_f32(px, slice_len);
  let radius: f32 = min_f32(max_f32(abs_f32(raw_rad), 0.5), 4.0);
  let final_t: f32 = loop(
    step = 0, hit = false, t = 4.0;
    step < 64 && !hit;
    step + 1,
    sdf_displaced_sphere(min_f32(max_f32(t, 0.0), 100.0), radius) <= 0.05,
    min_f32(t + sdf_displaced_sphere(min_f32(max_f32(t, 0.0), 100.0), radius), 100.0)
  );
  let inv_len: f32 = rsqrt_f32(fma_f32(final_t, final_t, 1.0));
  let fog: f32 = exp_f32(-0.05 * final_t);
  let rim: f32 = sqrt_f32(max_f32(inv_len, 0.0));
  let r: f32 = min_f32(max_f32(fog, 0.0), 1.0);
  let g: f32 = min_f32(max_f32(rim, 0.0), 1.0);
  let b: f32 = min_f32(max_f32(0.5 + 0.5 * cos_f32(u64_to_f32(px & 255)), 0.0), 1.0);
  pack_bgra8_f32(r, g, b, 1.0)
}

fn count_steps_256_carrier_order(limit_t: f64) -> u64 with [pure]
  req limit_t >= 4.0 && limit_t <= 50.0
  ens ret <= 256
{
  loop(
    t = 4.0, hit = false, step = 0;
    step < 256 && !hit;
    min_f64(t + 0.25, 100.0),
    t >= limit_t,
    step + 1
  )
}

fn root_bisection_64() -> f64 with [pure]
  ens ret >= 0.0 && ret <= 4.0
{
  loop(
    step = 0, lo = 0.0, hi = 4.0;
    step < 64;
    step + 1,
    if (0.5 * (lo + hi)) * (0.5 * (lo + hi)) <= 2.0 then 0.5 * (lo + hi) else lo,
    if (0.5 * (lo + hi)) * (0.5 * (lo + hi)) <= 2.0 then hi else 0.5 * (lo + hi)
  )
}
"#,
    );

    certify_and_verify_tcb_under_budget(&shader_mod, vec!["pure".into()]);
}

#[test]
fn test_v40_symbolic_100m_multicarrier_float_loop_o1_verify_and_pcc() {
    let sym_mod = parse_to_wire(
        r#"mod sym_100m_float_loop

fn sweep_100m_steps(n: u64) -> u64 with [pure]
  req n <= 100000000
  ens ret == n
{
  loop(acc = 0.0, i = 0; i < n; acc + 0.0, i + 1)
}

fn sweep_100m_acc(n: u64) -> f64 with [pure]
  req n <= 100000000
  ens ret == 0.0
{
  loop(i = 0, acc = 0.0; i < n; i + 1, acc + 0.0)
}
"#,
    );

    let mut z3 = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must spawn");
    for decl in &sym_mod.decls {
        if let WireDecl::Func(f) = decl {
            let ind_rep = InductiveThetaVerifier::verify_wire_theta_func_strict(&mut z3, f, &[], None)
                .unwrap_or_else(|e| panic!("InductiveThetaVerifier failed on '{}': {e}", f.name));
            assert!(ind_rep.is_verified);
        }
    }

    certify_and_verify_tcb_under_budget(&sym_mod, vec!["pure".into()]);
}

#[test]
fn test_v40_raw_multicarrier_core_theta_tuple_last_carrier_convention_and_pcc() {
    // Directly construct a 3-carrier `core.theta` + `core.tuple` (`k = 3`, returning carrier `k - 1 = 2`):
    // Carriers: c0 = t (f64, init 4.0), c1 = hit (bool, init false), c2 = step (u64, init 0).
    // Inside cond/step with 1 outer param `n` (`Var(3)`):
    //   `Var(2)` = t, `Var(1)` = hit, `Var(0)` = step.
    let cond = WireExpr::Binary(
        "&&".into(),
        Box::new(WireExpr::Binary(
            "<".into(),
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::Var(3)),
        )),
        Box::new(WireExpr::Unary("!".into(), Box::new(WireExpr::Var(1)))),
    );
    let step_tuple = WireExpr::DialectOp {
        dialect: "core".into(),
        op: "tuple".into(),
        args: vec![
            WireExpr::Call(
                "min_f64".into(),
                vec![
                    WireExpr::Add(
                        Box::new(WireExpr::Var(2)),
                        Box::new(WireExpr::ConstF64(0.5_f64.to_bits())),
                    ),
                    WireExpr::ConstF64(64.0_f64.to_bits()),
                ],
            ),
            WireExpr::Binary(
                ">=".into(),
                Box::new(WireExpr::Var(2)),
                Box::new(WireExpr::ConstF64(32.0_f64.to_bits())),
            ),
            WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstU64(1))),
        ],
        attrs: Vec::new(),
    };
    let raw_theta = WireExpr::DialectOp {
        dialect: "core".into(),
        op: "theta".into(),
        args: vec![
            WireExpr::ConstF64(4.0_f64.to_bits()),
            WireExpr::ConstBool(false),
            WireExpr::ConstU64(0),
            cond,
            step_tuple,
        ],
        attrs: Vec::new(),
    };

    let func = WireFunc {
        name: "raw_theta_3carrier_steps".into(),
        params: vec!["u64".into()],
        param_borrows: vec![false],
        ret_type: "u64".into(),
        effects: vec!["pure".into()],
        requires: vec![WireExpr::Le(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::ConstU64(100_000)),
        )],
        ensures: vec![WireExpr::Le(
            Box::new(WireExpr::FreeVar("ret".into())),
            Box::new(WireExpr::Var(0)),
        )],
        body: raw_theta,
    };
    let raw_mod = WireModule {
        hash: [0x42; 32],
        decls: vec![WireDecl::Func(func.clone())],
    };

    let mut z3 = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must spawn");
    let ind = InductiveThetaVerifier::verify_wire_theta_func_strict(&mut z3, &func, &[], None)
        .expect("InductiveThetaVerifier must verify raw 3-carrier core.theta + core.tuple");
    assert!(ind.is_verified);

    certify_and_verify_tcb_under_budget(&raw_mod, vec!["pure".into()]);
}

#[test]
fn test_v41_pure_cast_whitelist_tier0_tier1_tier3_no_false_e0301() {
    let cast_mod = parse_to_wire(
        r#"mod quant_pure_casts

fn grid_axis_step(px: u32, width: u32) -> f64 with [pure]
  req width >= 2 && px < width
  ens ret >= 0.0 && ret <= 1.0
{
  let px64: u64 = u32_to_u64(px);
  let w64: u64 = u32_to_u64(width);
  let num: f64 = u64_to_f64(px64);
  let den: f64 = max_f64(u64_to_f64(w64 - 1), 1.0);
  min_f64(max_f64(num - 0.0 * den, 0.0), 1.0)
}

fn sat_notional_lots(raw_usd: f64) -> u64 with [pure]
  ens ret <= 1000000
{
  let clamped: f64 = min_f64(max_f64(raw_usd, 0.0), 1000000.0);
  f64_to_u64_sat(clamped)
}

fn widen_u32_bound(x: u32) -> u64 with [pure]
  ens ret <= 4294967295
{
  u32_to_u64(x)
}

end
"#,
    );

    certify_and_verify_tcb_under_budget(&cast_mod, vec!["pure".into()]);
}

#[test]
fn test_v41_fast_constant_clamp_finiteness_and_inner_domain_soundness() {
    let clamp_mod = parse_to_wire(
        r#"mod quant_fast_clamp

fn clamped_ema_signal(len: u64, alpha: f64) -> f64 with [pure]
  req len >= 32 && alpha >= 0.00000001 && alpha <= 0.99999999
  ens ret >= -250.0 && ret <= 250.0
{
  let out: f64 = loop(i = 0, ema = 0.0; i < 16; i + 1, min_f64(max_f64(ema * (1.0 - alpha) + alpha * slice_load_f64(i, len), -250.0), 250.0));
  max_f64(min_f64(out * 1.1 + 0.1, 250.0), -250.0)
}

end
"#,
    );

    let t0 = Instant::now();
    certify_and_verify_tcb_under_budget(&clamp_mod, vec!["pure".into()]);
    let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
    assert!(
        elapsed_ms < 2_500.0,
        "Constant-clamp finiteness fast path took {elapsed_ms:.1} ms (expected < 2500 ms)"
    );

    // Inner domain obligation (`sqrt_f64(-1.0)`) inside a constant clamp MUST still be rejected!
    let bad_inner = parse_to_wire(
        r#"mod bad_inner_clamp

fn bad_sqrt_under_clamp(x: f64) -> f64 with [pure] {
  min_f64(max_f64(sqrt_f64(-1.0), -10.0), 10.0)
}

end
"#,
    );
    let mut t1 = Tier1Engine::new(Z3Config::default()).expect("Z3 process must spawn");
    let r_bad = t1
        .verify_module(&bad_inner)
        .expect("Tier 1 Z3 verification must run");
    assert_eq!(r_bad.status, "FAILED");
    assert_eq!(
        r_bad.functions["bad_sqrt_under_clamp"]
            .counterexample
            .as_ref()
            .expect("must emit counterexample")
            .error_code,
        ERR_FLOAT_NAN_OR_INF
    );
}
