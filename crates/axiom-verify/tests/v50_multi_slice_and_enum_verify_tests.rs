#![forbid(unsafe_code)]

use std::time::Instant;

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_tcb::verify_bundle;
use axiom_verify::error::{
    VerificationError, ERR_BUFFER_OUT_OF_BOUNDS, ERR_FLOAT_NAN_OR_INF,
};
use axiom_verify::tier0::Tier0Checker;
use axiom_verify::tier1::{
    InductiveLoopSpec, InductiveStateVar, InductiveThetaVerifier, Tier1Engine, Z3Config,
    Z3ProcessDriver,
};
use axiom_verify::tier3::{BundleBuilder, KeyPair, LfProofEmitter, ManifestParams};

fn make_module(decls: Vec<WireDecl>) -> WireModule {
    WireModule {
        hash: [0x51u8; 32],
        decls,
    }
}

fn certify_and_verify_tcb_under_1_5ms(module: &WireModule, allowed_caps: Vec<String>) {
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
    let kp = KeyPair::from_seed([0x50; 32]);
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
        "Standalone axiom_tcb::verify_bundle must complete in < 1.5 ms/cert, took {per_cert_ms:.3} ms/cert"
    );
    if cert_count == 1 {
        assert!(
            best_ms < 1.5,
            "Single-function PCC bundle must verify in < 1.5 ms, took {best_ms:.3} ms"
        );
    }
}

#[test]
fn test_v50_tier0_rejects_slice_set_in_pure_fn_and_accepts_slice_reads() {
    // 1. `slice_set_u64` inside `[pure]` MUST fail Tier 0 with EffectRowViolation!
    let bad_pure_write = WireFunc::new(
        "bad_pure_slice_set",
        vec!["&mut [u64]".into(), "u64".into()],
        "u64",
        vec!["pure".into()],
        WireExpr::Call(
            "slice_set_u64".into(),
            vec![
                WireExpr::Var(1),
                WireExpr::Var(0),
                WireExpr::ConstU64(99),
            ],
        ),
    );
    let m_bad = make_module(vec![WireDecl::Func(bad_pure_write)]);
    let err = Tier0Checker::new()
        .verify_module(&m_bad, None)
        .expect_err("slice_set_u64 in [pure] fn must fail Tier 0");
    assert!(
        matches!(err, VerificationError::EffectRowViolation { .. }),
        "Expected EffectRowViolation, got {err:?}"
    );

    // 2. `slice_len` and `slice_get_u64` inside `[pure]` MUST pass Tier 0!
    let mut ok_pure_read = WireFunc::new(
        "ok_pure_slice_get",
        vec!["&[u64]".into(), "u64".into()],
        "u64",
        vec!["pure".into()],
        WireExpr::Call(
            "slice_get_u64".into(),
            vec![WireExpr::Var(1), WireExpr::Var(0)],
        ),
    );
    ok_pure_read.param_borrows = vec![true, false];
    ok_pure_read.requires = vec![WireExpr::Binary(
        "<".into(),
        Box::new(WireExpr::Var(0)),
        Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(1)])),
    )];
    let m_ok = make_module(vec![WireDecl::Func(ok_pure_read)]);
    Tier0Checker::new()
        .verify_module(&m_ok, None)
        .expect("slice_len / slice_get_u64 in [pure] must pass Tier 0");
}

#[test]
fn test_v50_z3_rejects_unguarded_off_by_one_and_cross_slice_oob() {
    let mut t1 = Tier1Engine::new(Z3Config::default()).expect("Z3 must spawn");

    // 1. Unguarded `slice_get_u64(a, i)` without `req i < slice_len(a)` -> ERR_BUFFER_OUT_OF_BOUNDS
    let mut unguarded = WireFunc::new(
        "unguarded_read",
        vec!["&[u64]".into(), "u64".into()],
        "u64",
        vec!["pure".into()],
        WireExpr::Call(
            "slice_get_u64".into(),
            vec![WireExpr::Var(1), WireExpr::Var(0)],
        ),
    );
    unguarded.param_borrows = vec![true, false];
    let rep1 = t1
        .verify_module(&make_module(vec![WireDecl::Func(unguarded.clone())]))
        .expect("Z3 query must succeed");
    assert_eq!(rep1.status, "FAILED");
    assert_eq!(
        rep1.functions["unguarded_read"]
            .counterexample
            .as_ref()
            .unwrap()
            .error_code,
        ERR_BUFFER_OUT_OF_BOUNDS
    );
    // Direct Tier 3 emitter call must ALSO gate on Z3 and reject OOB!
    let t3_err = LfProofEmitter::emit_function_proof_verified(&unguarded)
        .expect_err("Tier 3 emitter must reject unverified OOB slice function");
    assert!(matches!(t3_err, VerificationError::BufferOutOfBounds { .. }));

    // 2. Off-by-one `req i <= slice_len(a)` (`<=` instead of `<`) -> ERR_BUFFER_OUT_OF_BOUNDS
    let mut off_by_one = unguarded;
    off_by_one.name = "off_by_one_read".into();
    off_by_one.requires = vec![WireExpr::Le(
        Box::new(WireExpr::Var(0)),
        Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(1)])),
    )];
    let rep2 = t1
        .verify_module(&make_module(vec![WireDecl::Func(off_by_one)]))
        .expect("Z3 query must succeed");
    assert_eq!(rep2.status, "FAILED");
    assert_eq!(
        rep2.functions["off_by_one_read"]
            .counterexample
            .as_ref()
            .unwrap()
            .error_code,
        ERR_BUFFER_OUT_OF_BOUNDS
    );

    // 3. Cross-slice independence: guarding `idx < slice_len(a)` does NOT prove `idx < slice_len(out)`!
    let mut cross_oob = WireFunc::new(
        "cross_slice_oob",
        vec!["&[u64]".into(), "&mut [u64]".into(), "u64".into()],
        "u64",
        vec!["mem".into()],
        // Params: a = Var(2), out = Var(1), idx = Var(0)
        WireExpr::Call(
            "slice_set_u64".into(),
            vec![
                WireExpr::Var(1),
                WireExpr::Var(0),
                WireExpr::Call(
                    "slice_get_u64".into(),
                    vec![WireExpr::Var(2), WireExpr::Var(0)],
                ),
            ],
        ),
    );
    cross_oob.param_borrows = vec![true, false, false];
    cross_oob.requires = vec![WireExpr::Binary(
        "<".into(),
        Box::new(WireExpr::Var(0)),
        Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(2)])),
    )];
    let rep3 = t1
        .verify_module(&make_module(vec![WireDecl::Func(cross_oob)]))
        .expect("Z3 query must succeed");
    assert_eq!(rep3.status, "FAILED");
    assert_eq!(
        rep3.functions["cross_slice_oob"]
            .counterexample
            .as_ref()
            .unwrap()
            .error_code,
        ERR_BUFFER_OUT_OF_BOUNDS
    );
}

#[test]
fn test_v50_z3_rejects_nan_and_inf_in_slice_set_f64() {
    let mut t1 = Tier1Engine::new(Z3Config::default()).expect("Z3 must spawn");

    // Writing `1.0 / 0.0` (+Inf) into `out: &mut [f64]` at a valid in-bounds index -> ERR_FLOAT_NAN_OR_INF
    let mut write_inf = WireFunc::new(
        "write_inf_slice",
        vec!["&mut [f64]".into(), "u64".into()],
        "f64",
        vec!["mem".into(), "div".into()],
        WireExpr::Call(
            "slice_set_f64".into(),
            vec![
                WireExpr::Var(1),
                WireExpr::Var(0),
                WireExpr::Binary(
                    "/".into(),
                    Box::new(WireExpr::ConstF64(1.0_f64.to_bits())),
                    Box::new(WireExpr::ConstF64(0.0_f64.to_bits())),
                ),
            ],
        ),
    );
    write_inf.requires = vec![WireExpr::Binary(
        "<".into(),
        Box::new(WireExpr::Var(0)),
        Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(1)])),
    )];
    let rep_inf = t1
        .verify_module(&make_module(vec![WireDecl::Func(write_inf)]))
        .expect("Z3 query must succeed");
    assert_eq!(rep_inf.status, "FAILED");
    assert_eq!(
        rep_inf.functions["write_inf_slice"]
            .counterexample
            .as_ref()
            .unwrap()
            .error_code,
        ERR_FLOAT_NAN_OR_INF
    );

    // Writing `0.0 / 0.0` (NaN) into `out: &mut [f32]` -> ERR_FLOAT_NAN_OR_INF
    let mut write_nan = WireFunc::new(
        "write_nan_slice",
        vec!["&mut [f32]".into(), "u64".into()],
        "f32",
        vec!["mem".into(), "div".into()],
        WireExpr::Call(
            "slice_set_f32".into(),
            vec![
                WireExpr::Var(1),
                WireExpr::Var(0),
                WireExpr::Binary(
                    "/".into(),
                    Box::new(WireExpr::ConstF64(0.0_f64.to_bits())),
                    Box::new(WireExpr::ConstF64(0.0_f64.to_bits())),
                ),
            ],
        ),
    );
    write_nan.requires = vec![WireExpr::Binary(
        "<".into(),
        Box::new(WireExpr::Var(0)),
        Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(1)])),
    )];
    let rep_nan = t1
        .verify_module(&make_module(vec![WireDecl::Func(write_nan)]))
        .expect("Z3 query must succeed");
    assert_eq!(rep_nan.status, "FAILED");
    assert_eq!(
        rep_nan.functions["write_nan_slice"]
            .counterexample
            .as_ref()
            .unwrap()
            .error_code,
        ERR_FLOAT_NAN_OR_INF
    );
}

#[test]
fn test_v50_multi_slice_store_forwarding_and_u8_zero_ext_tcb_verified() {
    // 1. Multi-slice `vec_add_step(a: &[u64], b: &[u64], out: &mut [u64], idx: u64, other: u64)`
    //    proves BOTH `slice_get_u64(out, idx) == slice_get_u64(a, idx) + slice_get_u64(b, idx)`
    //    AND McCarthy frame preservation on `other != idx` + `u8` zero-extension `< 256`!
    // Params: a=Var(3), b=Var(2), out=Var(1), idx=Var(0)
    let mut vec_add_step = WireFunc::new(
        "vec_add_step",
        vec![
            "&[u64]".into(),
            "&[u64]".into(),
            "&mut [u64]".into(),
            "u64".into(),
        ],
        "u64",
        vec!["mem".into()],
        WireExpr::Call(
            "slice_set_u64".into(),
            vec![
                WireExpr::Var(1),
                WireExpr::Var(0),
                WireExpr::Add(
                    Box::new(WireExpr::Call(
                        "slice_get_u64".into(),
                        vec![WireExpr::Var(3), WireExpr::Var(0)],
                    )),
                    Box::new(WireExpr::Call(
                        "slice_get_u64".into(),
                        vec![WireExpr::Var(2), WireExpr::Var(0)],
                    )),
                ),
            ],
        ),
    );
    vec_add_step.param_borrows = vec![true, true, false, false];
    vec_add_step.requires = vec![
        WireExpr::Binary(
            "<".into(),
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(3)])),
        ),
        WireExpr::Binary(
            "<".into(),
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(2)])),
        ),
        WireExpr::Binary(
            "<".into(),
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(1)])),
        ),
    ];
    vec_add_step.ensures = vec![
        WireExpr::Eq(
            Box::new(WireExpr::Call(
                "slice_get_u64".into(),
                vec![WireExpr::Var(1), WireExpr::Var(0)],
            )),
            Box::new(WireExpr::FreeVar("ret".into())),
        ),
        WireExpr::Eq(
            Box::new(WireExpr::FreeVar("ret".into())),
            Box::new(WireExpr::Add(
                Box::new(WireExpr::Call(
                    "slice_get_u64".into(),
                    vec![WireExpr::Var(3), WireExpr::Var(0)],
                )),
                Box::new(WireExpr::Call(
                    "slice_get_u64".into(),
                    vec![WireExpr::Var(2), WireExpr::Var(0)],
                )),
            )),
        ),
    ];

    // 2. `read_write_u8(src: &[u8], dst: &mut [u8], idx: u64) -> u64 with [mem]`
    //    proves `ret < 256` and `slice_get_u8(dst, idx) == slice_get_u8(src, idx)`!
    let mut rw_u8 = WireFunc::new(
        "read_write_u8",
        vec!["&[u8]".into(), "&mut [u8]".into(), "u64".into()],
        "u64",
        vec!["mem".into()],
        WireExpr::Call(
            "slice_set_u8".into(),
            vec![
                WireExpr::Var(1),
                WireExpr::Var(0),
                WireExpr::Call(
                    "slice_get_u8".into(),
                    vec![WireExpr::Var(2), WireExpr::Var(0)],
                ),
            ],
        ),
    );
    rw_u8.param_borrows = vec![true, false, false];
    rw_u8.requires = vec![
        WireExpr::Binary(
            "<".into(),
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(2)])),
        ),
        WireExpr::Binary(
            "<".into(),
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(1)])),
        ),
    ];
    rw_u8.ensures = vec![
        WireExpr::Binary(
            "<".into(),
            Box::new(WireExpr::FreeVar("ret".into())),
            Box::new(WireExpr::ConstU64(256)),
        ),
        WireExpr::Eq(
            Box::new(WireExpr::Call(
                "slice_get_u8".into(),
                vec![WireExpr::Var(1), WireExpr::Var(0)],
            )),
            Box::new(WireExpr::FreeVar("ret".into())),
        ),
    ];

    let m = make_module(vec![WireDecl::Func(vec_add_step), WireDecl::Func(rw_u8)]);
    certify_and_verify_tcb_under_1_5ms(&m, vec!["mem".into()]);
}

#[test]
fn test_v50_theta_slice_sum_dot_axpy_and_binary_search_tcb_verified() {
    // 1. `slice_sum_u64(a: &[u64]) -> u64 with [pure]`:
    //    loop(i = 0, acc = 0; i < slice_len(a); (i + 1, acc + slice_get_u64(a, i)))
    //    Outer: a = Var(0). Inside 2-carrier Theta: Var(2) = a, Var(1) = i, Var(0) = acc.
    let mut slice_sum = WireFunc::new(
        "slice_sum_u64",
        vec!["&[u64]".into()],
        "u64",
        vec!["pure".into()],
        WireExpr::DialectOp {
            dialect: "core".into(),
            op: "theta".into(),
            args: vec![
                WireExpr::ConstU64(0),
                WireExpr::ConstU64(0),
                WireExpr::Binary(
                    "<".into(),
                    Box::new(WireExpr::Var(1)),
                    Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(2)])),
                ),
                WireExpr::DialectOp {
                    dialect: "core".into(),
                    op: "tuple".into(),
                    args: vec![
                        WireExpr::Add(
                            Box::new(WireExpr::Var(1)),
                            Box::new(WireExpr::ConstU64(1)),
                        ),
                        WireExpr::Add(
                            Box::new(WireExpr::Var(0)),
                            Box::new(WireExpr::Call(
                                "slice_get_u64".into(),
                                vec![WireExpr::Var(2), WireExpr::Var(1)],
                            )),
                        ),
                    ],
                    attrs: vec![],
                },
            ],
            attrs: vec![],
        },
    );
    slice_sum.param_borrows = vec![true];

    // 2. `slice_dot_f64(a: &[f64], b: &[f64]) -> f64 with [pure]`
    //    req slice_len(a) == slice_len(b)
    //    Outer: a = Var(1), b = Var(0). Inside 2-carrier Theta (i, acc): a = Var(3), b = Var(2), i = Var(1), acc = Var(0)
    let raw_prod = WireExpr::Mul(
        Box::new(WireExpr::Call(
            "slice_get_f64".into(),
            vec![WireExpr::Var(3), WireExpr::Var(1)],
        )),
        Box::new(WireExpr::Call(
            "slice_get_f64".into(),
            vec![WireExpr::Var(2), WireExpr::Var(1)],
        )),
    );
    let clamped_prod = WireExpr::Call(
        "min_f64".into(),
        vec![
            WireExpr::Call(
                "max_f64".into(),
                vec![raw_prod, WireExpr::ConstF64((-1_000_000.0_f64).to_bits())],
            ),
            WireExpr::ConstF64(1_000_000.0_f64.to_bits()),
        ],
    );
    let mut slice_dot = WireFunc::new(
        "slice_dot_f64",
        vec!["&[f64]".into(), "&[f64]".into()],
        "f64",
        vec!["pure".into()],
        WireExpr::DialectOp {
            dialect: "core".into(),
            op: "theta".into(),
            args: vec![
                WireExpr::ConstU64(0),
                WireExpr::ConstF64(0.0_f64.to_bits()),
                WireExpr::Binary(
                    "<".into(),
                    Box::new(WireExpr::Var(1)),
                    Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(3)])),
                ),
                WireExpr::DialectOp {
                    dialect: "core".into(),
                    op: "tuple".into(),
                    args: vec![
                        WireExpr::Add(
                            Box::new(WireExpr::Var(1)),
                            Box::new(WireExpr::ConstU64(1)),
                        ),
                        WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(clamped_prod)),
                    ],
                    attrs: vec![],
                },
            ],
            attrs: vec![],
        },
    );
    slice_dot.param_borrows = vec![true, true];
    slice_dot.requires = vec![WireExpr::Eq(
        Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(1)])),
        Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(0)])),
    )];

    // 3. `slice_axpy_f64(a: &[f64], b: &[f64], alpha: f64, out: &mut [f64]) -> u64 with [mem]`
    //    Outer: a=Var(3), b=Var(2), alpha=Var(1), out=Var(0).
    //    1-carrier Theta (i = 0): inside body: a=Var(4), b=Var(3), alpha=Var(2), out=Var(1), i=Var(0).
    let clamped_a = WireExpr::Call(
        "min_f64".into(),
        vec![
            WireExpr::Call(
                "max_f64".into(),
                vec![
                    WireExpr::Call(
                        "slice_get_f64".into(),
                        vec![WireExpr::Var(4), WireExpr::Var(0)],
                    ),
                    WireExpr::ConstF64((-1_000_000.0_f64).to_bits()),
                ],
            ),
            WireExpr::ConstF64(1_000_000.0_f64.to_bits()),
        ],
    );
    let clamped_b = WireExpr::Call(
        "min_f64".into(),
        vec![
            WireExpr::Call(
                "max_f64".into(),
                vec![
                    WireExpr::Call(
                        "slice_get_f64".into(),
                        vec![WireExpr::Var(3), WireExpr::Var(0)],
                    ),
                    WireExpr::ConstF64((-1_000_000.0_f64).to_bits()),
                ],
            ),
            WireExpr::ConstF64(1_000_000.0_f64.to_bits()),
        ],
    );
    let axpy_val = WireExpr::Add(
        Box::new(WireExpr::Mul(Box::new(WireExpr::Var(2)), Box::new(clamped_a))),
        Box::new(clamped_b),
    );
    let mut slice_axpy = WireFunc::new(
        "slice_axpy_f64",
        vec![
            "&[f64]".into(),
            "&[f64]".into(),
            "f64".into(),
            "&mut [f64]".into(),
        ],
        "u64",
        vec!["mem".into()],
        WireExpr::DialectOp {
            dialect: "core".into(),
            op: "theta".into(),
            args: vec![
                WireExpr::ConstU64(0),
                WireExpr::Binary(
                    "<".into(),
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(4)])),
                ),
                WireExpr::Block(vec![
                    WireExpr::Call(
                        "slice_set_f64".into(),
                        vec![WireExpr::Var(1), WireExpr::Var(0), axpy_val],
                    ),
                    WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstU64(1))),
                ]),
            ],
            attrs: vec![],
        },
    );
    slice_axpy.param_borrows = vec![true, true, false, false];
    slice_axpy.requires = vec![
        WireExpr::Eq(
            Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(3)])),
            Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(2)])),
        ),
        WireExpr::Eq(
            Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(0)])),
            Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(3)])),
        ),
        WireExpr::Le(
            Box::new(WireExpr::ConstF64((-1000.0_f64).to_bits())),
            Box::new(WireExpr::Var(1)),
        ),
        WireExpr::Le(
            Box::new(WireExpr::Var(1)),
            Box::new(WireExpr::ConstF64(1000.0_f64.to_bits())),
        ),
    ];
    slice_axpy.ensures = vec![WireExpr::Eq(
        Box::new(WireExpr::FreeVar("ret".into())),
        Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(3)])),
    )];

    // 4. `slice_binary_search_u64(a: &[u64], target: u64) -> u64 with [pure]`
    //    Outer: a = Var(1), target = Var(0).
    //    2-carrier Theta (lo = 0, hi = slice_len(a)):
    //    Inside Theta: a = Var(3), target = Var(2), lo = Var(1), hi = Var(0).
    //    Let mid = lo + ((hi - lo) >> 1) -> inside Let: mid = Var(0), hi = Var(1), lo = Var(2), target = Var(3), a = Var(4).
    let mid_expr = WireExpr::Add(
        Box::new(WireExpr::Var(1)),
        Box::new(WireExpr::Binary(
            ">>".into(),
            Box::new(WireExpr::Sub(
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::Var(1)),
            )),
            Box::new(WireExpr::ConstU64(1)),
        )),
    );
    let bsearch_step = WireExpr::Let(
        Box::new(mid_expr),
        Box::new(WireExpr::Gamma(
            Box::new(WireExpr::Binary(
                "<".into(),
                Box::new(WireExpr::Call(
                    "slice_get_u64".into(),
                    vec![WireExpr::Var(4), WireExpr::Var(0)],
                )),
                Box::new(WireExpr::Var(3)),
            )),
            Box::new(WireExpr::DialectOp {
                dialect: "core".into(),
                op: "tuple".into(),
                args: vec![
                    WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstU64(1))),
                    WireExpr::Var(1),
                ],
                attrs: vec![],
            }),
            Box::new(WireExpr::DialectOp {
                dialect: "core".into(),
                op: "tuple".into(),
                args: vec![WireExpr::Var(2), WireExpr::Var(0)],
                attrs: vec![],
            }),
        )),
    );
    let mut slice_bsearch = WireFunc::new(
        "slice_binary_search_u64",
        vec!["&[u64]".into(), "u64".into()],
        "u64",
        vec!["pure".into()],
        WireExpr::DialectOp {
            dialect: "core".into(),
            op: "theta".into(),
            args: vec![
                WireExpr::ConstU64(0),
                WireExpr::Call("slice_len".into(), vec![WireExpr::Var(1)]),
                WireExpr::Binary(
                    "<".into(),
                    Box::new(WireExpr::Var(1)),
                    Box::new(WireExpr::Var(0)),
                ),
                bsearch_step,
            ],
            attrs: vec![],
        },
    );
    slice_bsearch.param_borrows = vec![true, false];
    slice_bsearch.ensures = vec![WireExpr::Le(
        Box::new(WireExpr::FreeVar("ret".into())),
        Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(1)])),
    )];

    certify_and_verify_tcb_under_1_5ms(
        &make_module(vec![
            WireDecl::Func(slice_sum),
            WireDecl::Func(slice_dot),
            WireDecl::Func(slice_bsearch),
        ]),
        vec!["pure".into()],
    );
    certify_and_verify_tcb_under_1_5ms(&make_module(vec![WireDecl::Func(slice_axpy)]), vec!["mem".into()]);
}

#[test]
fn test_v50_lowered_enum_option_u64_gamma_match_tcb_verified() {
    // Canonical lowered EnumDef (`type OptionU64 = | None | Some { val: u64 }`) per v5.0 Wire spec:
    // TypeDef { name: "OptionU64", fields: [
    //   ("__axiom_enum_tag", "u64"),
    //   ("__variant__0__None____unit", "u64"),
    //   ("__variant__1__Some__val", "u64")
    // ]}
    let option_td = WireDecl::TypeDef {
        name: "OptionU64".into(),
        fields: vec![
            ("__axiom_enum_tag".into(), "u64".into()),
            ("__variant__0__None____unit".into(), "u64".into()),
            ("__variant__1__Some__val".into(), "u64".into()),
        ],
    };

    // `make_some(x: u64) -> OptionU64 with [pure]`
    // ens ret.__axiom_enum_tag == 1 && ret.__variant__1__Some__val == x
    let mut make_some = WireFunc::new(
        "make_some",
        vec!["u64".into()],
        "OptionU64",
        vec!["pure".into()],
        WireExpr::DialectOp {
            dialect: "core".into(),
            op: "ctor_OptionU64".into(),
            args: vec![
                WireExpr::ConstU64(1),
                WireExpr::ConstU64(0),
                WireExpr::Var(0),
            ],
            attrs: vec![
                ("field".into(), "__axiom_enum_tag".into()),
                ("field".into(), "__variant__0__None____unit".into()),
                ("field".into(), "__variant__1__Some__val".into()),
            ],
        },
    );
    make_some.ensures = vec![
        WireExpr::Eq(
            Box::new(WireExpr::FieldAccess(
                Box::new(WireExpr::FreeVar("ret".into())),
                "__axiom_enum_tag".into(),
            )),
            Box::new(WireExpr::ConstU64(1)),
        ),
        WireExpr::Eq(
            Box::new(WireExpr::FieldAccess(
                Box::new(WireExpr::FreeVar("ret".into())),
                "__variant__1__Some__val".into(),
            )),
            Box::new(WireExpr::Var(0)),
        ),
    ];

    // `unwrap_or_u64(opt: OptionU64, fallback: u64) -> u64 with [pure]`
    // match opt { case None => fallback, case Some { val: v } => v }
    // Params: opt = Var(1), fallback = Var(0)
    let mut unwrap_or = WireFunc::new(
        "unwrap_or_u64",
        vec!["OptionU64".into(), "u64".into()],
        "u64",
        vec!["pure".into()],
        WireExpr::Gamma(
            Box::new(WireExpr::Eq(
                Box::new(WireExpr::FieldAccess(
                    Box::new(WireExpr::Var(1)),
                    "__axiom_enum_tag".into(),
                )),
                Box::new(WireExpr::ConstU64(0)),
            )),
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::FieldAccess(
                    Box::new(WireExpr::Var(1)),
                    "__variant__1__Some__val".into(),
                )),
                Box::new(WireExpr::Var(0)),
            )),
        ),
    );
    unwrap_or.param_borrows = vec![true, false];
    unwrap_or.ensures = vec![
        WireExpr::Binary(
            "=>".into(),
            Box::new(WireExpr::Eq(
                Box::new(WireExpr::FieldAccess(
                    Box::new(WireExpr::Var(1)),
                    "__axiom_enum_tag".into(),
                )),
                Box::new(WireExpr::ConstU64(0)),
            )),
            Box::new(WireExpr::Eq(
                Box::new(WireExpr::FreeVar("ret".into())),
                Box::new(WireExpr::Var(0)),
            )),
        ),
        WireExpr::Binary(
            "=>".into(),
            Box::new(WireExpr::Eq(
                Box::new(WireExpr::FieldAccess(
                    Box::new(WireExpr::Var(1)),
                    "__axiom_enum_tag".into(),
                )),
                Box::new(WireExpr::ConstU64(1)),
            )),
            Box::new(WireExpr::Eq(
                Box::new(WireExpr::FreeVar("ret".into())),
                Box::new(WireExpr::FieldAccess(
                    Box::new(WireExpr::Var(1)),
                    "__variant__1__Some__val".into(),
                )),
            )),
        ),
    ];

    let m = make_module(vec![
        option_td,
        WireDecl::Func(make_some),
        WireDecl::Func(unwrap_or),
    ]);
    certify_and_verify_tcb_under_1_5ms(&m, vec!["pure".into()]);
}

#[test]
fn test_v50_inductive_theta_verifier_supports_slices_and_catches_oob() {
    let mut driver = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must spawn");

    // 1. Valid `slice_sum` spec via `InductiveThetaVerifier`
    let ok_spec = InductiveLoopSpec {
        name: "inductive_slice_sum".into(),
        params: vec![("a".into(), "&[u64]".into())],
        preconditions: vec![],
        state_vars: vec![
            InductiveStateVar {
                name: "i".into(),
                ty: "u64".into(),
                init: WireExpr::ConstU64(0),
                step: WireExpr::Add(
                    Box::new(WireExpr::FreeVar("i".into())),
                    Box::new(WireExpr::ConstU64(1)),
                ),
            },
            InductiveStateVar {
                name: "acc".into(),
                ty: "u64".into(),
                init: WireExpr::ConstU64(0),
                step: WireExpr::Add(
                    Box::new(WireExpr::FreeVar("acc".into())),
                    Box::new(WireExpr::Call(
                        "slice_get_u64".into(),
                        vec![WireExpr::FreeVar("a".into()), WireExpr::FreeVar("i".into())],
                    )),
                ),
            },
        ],
        cond: WireExpr::Binary(
            "<".into(),
            Box::new(WireExpr::FreeVar("i".into())),
            Box::new(WireExpr::Call(
                "slice_len".into(),
                vec![WireExpr::FreeVar("a".into())],
            )),
        ),
        invariants: vec![],
        postconditions: vec![WireExpr::Eq(
            Box::new(WireExpr::FreeVar("i".into())),
            Box::new(WireExpr::Call(
                "slice_len".into(),
                vec![WireExpr::FreeVar("a".into())],
            )),
        )],
        ranking_measure: None,
    };
    let rep_ok = InductiveThetaVerifier::verify(&mut driver, &ok_spec)
        .expect("InductiveThetaVerifier query must succeed");
    assert!(rep_ok.is_verified, "Expected verified, got {rep_ok:#?}");

    // 2. Off-by-one `i <= slice_len(a)` inside `InductiveThetaVerifier` -> ERR_BUFFER_OUT_OF_BOUNDS
    let mut bad_spec = ok_spec;
    bad_spec.name = "inductive_slice_oob".into();
    bad_spec.cond = WireExpr::Le(
        Box::new(WireExpr::FreeVar("i".into())),
        Box::new(WireExpr::Call(
            "slice_len".into(),
            vec![WireExpr::FreeVar("a".into())],
        )),
    );
    bad_spec.postconditions.clear();
    let rep_bad = InductiveThetaVerifier::verify(&mut driver, &bad_spec)
        .expect("InductiveThetaVerifier query must succeed");
    assert!(!rep_bad.is_verified);
    assert_eq!(rep_bad.error_code(), Some(ERR_BUFFER_OUT_OF_BOUNDS));
}

#[test]
fn test_v50_surface_parsed_use_slices_and_enums_end_to_end_tcb() {
    use axiom_codec::isomorphism::surface_to_wire;
    use axiom_codec::parser::parse_surface;

    let src = r#"
mod seam_verify_v50
use axiom_std

type OptionU64 = None | Some { val: u64 }
type Ordering = Less | Equal | Greater

fn unwrap_or_u64(opt: OptionU64, fallback: u64) -> u64 with [pure] {
  match opt {
    case None => fallback,
    case Some { val } => val,
  }
}

fn cmp_u64(a: u64, b: u64) -> Ordering with [pure] {
  if a < b then Less else if a == b then Equal else Greater
}

fn slice_sum_u64(a: &[u64]) -> u64 with [pure] {
  loop(i = 0, acc = 0; i < slice_len(a); (i + 1, acc + slice_get_u64(a, i)))
}

fn slice_copy_one_u64(src: &[u64], dst: &mut [u64], idx: u64) -> u64 with [mem]
  req idx < slice_len(src)
  req idx < slice_len(dst)
  ens slice_get_u64(dst, idx) == slice_get_u64(src, idx)
{
  slice_set_u64(dst, idx, slice_get_u64(src, idx))
}
"#;
    let parsed = parse_surface(src).expect("Surface v5.0 module must parse");
    let wire = surface_to_wire(&parsed).expect("surface_to_wire must succeed");
    certify_and_verify_tcb_under_1_5ms(&wire, vec!["mem".into()]);
}

#[test]
fn test_v50_alias_writes_mem_callee_havoc_and_element_punning_soundness() {
    use axiom_codec::isomorphism::surface_to_wire;
    use axiom_codec::parser::parse_surface;

    let mut t1 = Tier1Engine::new(Z3Config::default()).expect("Z3 spawn");

    // 1. Let-alias & Gamma-target slice writes MUST propagate to root slice parameter
    let w_alias = surface_to_wire(
        &parse_surface(
            r#"
mod alias_and_gamma_writes
fn bad_let_alias(out: &mut [u64], idx: u64) -> u64 with [mem]
  req idx < slice_len(out)
  req slice_get_u64(out, idx) == 0
  ens slice_get_u64(out, idx) == 0
{
  let alias = out;
  slice_set_u64(alias, idx, 999)
}

fn good_let_alias(out: &mut [u64], idx: u64) -> u64 with [mem]
  req idx < slice_len(out)
  ens slice_get_u64(out, idx) == 999
{
  let alias = out;
  slice_set_u64(alias, idx, 999)
}

fn bad_gamma_write(out1: &mut [u64], out2: &mut [u64], c: bool) -> u64 with [mem]
  req 0 < slice_len(out1)
  req 0 < slice_len(out2)
  req slice_get_u64(out1, 0) == 0
  req slice_get_u64(out2, 0) == 0
  ens slice_get_u64(out1, 0) == 0 && slice_get_u64(out2, 0) == 0
{
  slice_set_u64(if c then out1 else out2, 0, 999)
}
"#,
        )
        .expect("parse"),
    )
    .expect("lower");
    let rep_alias = t1.verify_module(&w_alias).expect("verify alias");
    assert!(!rep_alias.functions["bad_let_alias"].is_verified);
    assert!(rep_alias.functions["good_let_alias"].is_verified);
    assert!(!rep_alias.functions["bad_gamma_write"].is_verified);

    // 2. [mem] callee havoc & post-call ensures binding (no ex-falso, no stale frame, valid post-call passes)
    let w_callee = surface_to_wire(
        &parse_surface(
            r#"
mod callee_havoc_soundness
fn clobber_zero(out: &mut [u64]) -> u64 with [mem]
  req 0 < slice_len(out)
  ens slice_get_u64(out, 0) == 999
{
  slice_set_u64(out, 0, 999)
}

fn ex_falso_caller(buf: &mut [u64]) -> u64 with [mem]
  req 0 < slice_len(buf)
  req slice_get_u64(buf, 0) == 7
  ens ret == 123456789
{
  let _r = clobber_zero(buf);
  0
}

fn stale_frame_caller(buf: &mut [u64]) -> u64 with [mem]
  req 0 < slice_len(buf)
  req slice_get_u64(buf, 0) == 7
  ens slice_get_u64(buf, 0) == 7
{
  clobber_zero(buf)
}

fn valid_post_caller(buf: &mut [u64]) -> u64 with [mem]
  req 0 < slice_len(buf)
  req slice_get_u64(buf, 0) == 7
  ens slice_get_u64(buf, 0) == 999
{
  clobber_zero(buf)
}
"#,
        )
        .expect("parse"),
    )
    .expect("lower");
    let rep_callee = t1.verify_module(&w_callee).expect("verify callee");
    assert!(rep_callee.functions["clobber_zero"].is_verified);
    assert!(!rep_callee.functions["ex_falso_caller"].is_verified);
    assert!(!rep_callee.functions["stale_frame_caller"].is_verified);
    assert!(rep_callee.functions["valid_post_caller"].is_verified);

    // 3. Cross-element-type slice punning (`slice_get_u64` on `&[u8]`) MUST be rejected
    let w_pun = surface_to_wire(
        &parse_surface(
            r#"
mod pun_reject
fn pun_u8_as_u64(bytes: &[u8]) -> u64 with [pure]
  req 0 < slice_len(bytes)
{
  slice_get_u64(bytes, 0)
}
"#,
        )
        .expect("parse"),
    )
    .expect("lower");
    assert!(t1.verify_module(&w_pun).is_err());

    // 4. Unknown/imported (`use ext_kernels`) callee & loop callee mutating `&mut [u64]` MUST havoc slice
    let w_ext = surface_to_wire(
        &parse_surface(
            r#"
mod unknown_callee_havoc
use ext_kernels
fn falsely_preserved_after_ext(buf: &mut [u64]) -> u64 with [mem]
  req 0 < slice_len(buf)
  req slice_get_u64(buf, 0) == 7
  ens ret == 7
{
  let _r = ext_clobber(buf);
  slice_get_u64(buf, 0)
}
"#,
        )
        .expect("parse"),
    )
    .expect("lower");
    let rep_ext = t1.verify_module(&w_ext).expect("verify ext");
    assert!(!rep_ext.functions["falsely_preserved_after_ext"].is_verified);

    // 5. Valid `use ext_kernels` call passing `&[u64]` and using scalar return `r + 1` must verify cleanly
    let w_ext_ok = surface_to_wire(
        &parse_surface(
            r#"
mod valid_ext_slice_call
use ext_kernels
fn call_ext_hash_plus_one(buf: &[u64]) -> u64 with [pure]
  req 0 < slice_len(buf)
  ens ret == ext_hash(buf) + 1
{
  let r = ext_hash(buf);
  r + 1
}
"#,
        )
        .expect("parse"),
    )
    .expect("lower");
    let rep_ext_ok = t1.verify_module(&w_ext_ok).expect("verify ext ok");
    assert!(rep_ext_ok.functions["call_ext_hash_plus_one"].is_verified);
}
