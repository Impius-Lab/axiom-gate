#![forbid(unsafe_code)]

use axiom_codec::isomorphism::debruijn::surface_to_wire;
use axiom_codec::parser::parse_surface;
use axiom_verify::tier1::{Tier1Engine, Z3Config};

fn verify_source(src: &str) -> String {
    let surf = parse_surface(src).expect("AXIOM source must parse");
    let wire = surface_to_wire(&surf).expect("surface_to_wire must succeed");
    let mut engine = Tier1Engine::new(Z3Config {
        custom_binary_path: None,
        timeout_ms: 15_000,
        produce_models: true,
    })
    .expect("Z3 Tier 1 engine must initialize");
    engine
        .verify_module(&wire)
        .expect("verify_module must execute without solver crash")
        .status
}

#[test]
fn test_v62_r2_reversed_constant_clamp_interval_soundness() {
    // 1. Reversed min(max(x, 10.0), 0.0) always equals 0.0 under IEEE 754-2008 minNum/maxNum
    let ok_src = r#"mod clamp_rev_ok

fn rev_min_max_f32(x: f32) -> f32 with [pure]
  ens ret >= 0.0 && ret <= 0.0
{
  min_f32(max_f32(x, 10.0), 0.0)
}

fn rev_max_min_sqrt_f32(x: f32) -> f32 with [pure]
  ens ret >= 0.0
{
  sqrt_f32(max_f32(min_f32(x, -10.0), 4.0))
}
"#;
    assert_eq!(verify_source(ok_src), "PASSED");

    // 2. Reversed min(max(x, 4.0), -10.0) always equals -10.0 (< 0.0) so sqrt_f32 MUST be rejected!
    let bad_sqrt_src = r#"mod clamp_rev_bad_sqrt

fn rev_min_max_neg_sqrt_f32(x: f32) -> f32 with [pure] {
  sqrt_f32(min_f32(max_f32(x, 4.0), -10.0))
}
"#;
    assert_eq!(verify_source(bad_sqrt_src), "FAILED");

    // 3. Reversed min(max(x, 10.0), 0.0) cannot satisfy ens ret >= 5.0
    let bad_post_src = r#"mod clamp_rev_bad_post

fn rev_min_max_false_post(x: f32) -> f32 with [pure]
  ens ret >= 5.0
{
  min_f32(max_f32(x, 10.0), 0.0)
}
"#;
    assert_eq!(verify_source(bad_post_src), "FAILED");
}
