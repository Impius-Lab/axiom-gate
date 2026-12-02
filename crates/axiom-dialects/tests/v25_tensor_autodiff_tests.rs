#![forbid(unsafe_code)]

//! AXIOM v2.5.0 Wave 1 (Component 1) — Extended `tensor.verified` & `autodiff` Dialects
//! for GPU Neural Layers (`RmsNorm`, `SwiGlu`, `Linear`) & Surface/Codegen-Ready Scalar VJP Export.

use axiom_codec::{
    format_cnf, parse_surface, surface_to_wire, wire_to_surface, WireDecl, WireExpr, WireFunc,
    WireModule,
};
use axiom_dialects::{
    eval_scalar_wire_func, vjp_linear_2d, vjp_rms_norm_last_dim, vjp_swiglu, AdError, DenseTensor,
    DimConstraint, DimExpr, ElemKind, EvalError, FiniteDifferenceVerifier, ReverseModeAd,
    ShapeError, ShapeVerifier, TensorKernel, TensorOp, VerifiedTensorType,
};
use axiom_verify::{
    DijkstraWpEngine, EffectChecker, StandardEffectChecker, Tier1Engine, VCGen, Z3Config,
};

// =========================================================================
// Helper: Structural Cleanliness & De Bruijn Well-Scopedness Validators
// =========================================================================

fn assert_clean_wire_expr(expr: &WireExpr, depth: usize) {
    match expr {
        WireExpr::Var(idx) => {
            assert!(
                (*idx as usize) < depth,
                "Unbound de Bruijn index Var({idx}) at depth {depth} in {expr:?}"
            );
        }
        WireExpr::DropReuse(_)
        | WireExpr::Reuse(..)
        | WireExpr::Dup(_)
        | WireExpr::Drop(_)
        | WireExpr::DialectOp { .. }
        | WireExpr::FreeVar(_) => {
            panic!("Clean VJP expression must not contain Perceus/Pair/DialectOp/FreeVar wrappers, found: {expr:?}");
        }
        WireExpr::Call(callee, args) => {
            assert_ne!(
                callee, "Pair",
                "Clean VJP expression must not wrap output in Pair(...)"
            );
            for a in args {
                assert_clean_wire_expr(a, depth);
            }
        }
        WireExpr::Let(b, body) | WireExpr::LetMut(b, body) => {
            assert_clean_wire_expr(b, depth);
            assert_clean_wire_expr(body, depth + 1);
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => {
            assert_clean_wire_expr(l, depth);
            assert_clean_wire_expr(r, depth);
        }
        WireExpr::Unary(_, inner) | WireExpr::Ret(inner) | WireExpr::RegionScope(_, inner) => {
            assert_clean_wire_expr(inner, depth);
        }
        WireExpr::Gamma(c, t, e) => {
            assert_clean_wire_expr(c, depth);
            assert_clean_wire_expr(t, depth);
            assert_clean_wire_expr(e, depth);
        }
        WireExpr::Block(stmts) => {
            for s in stmts {
                assert_clean_wire_expr(s, depth);
            }
        }
        WireExpr::ConstF64(_)
        | WireExpr::ConstI64(_)
        | WireExpr::ConstU64(_)
        | WireExpr::ConstBool(_)
        | WireExpr::ConstUnit
        | WireExpr::StringLit(_) => {}
        other => panic!("Unexpected node in clean scalar VJP AST: {other:?}"),
    }
}

fn parse_first_wire_func(src: &str) -> WireFunc {
    let surf = parse_surface(src).expect("Surface parse must succeed");
    let wire = surface_to_wire(&surf).expect("surface_to_wire must succeed");
    for d in wire.decls {
        if let WireDecl::Func(f) = d {
            return f;
        }
    }
    panic!("No WireFunc found in module");
}

fn assert_surface_roundtrip_and_tier0_vcgen(vjp_func: &WireFunc, run_z3_qf_abvfp: bool) {
    assert_clean_wire_expr(&vjp_func.body, vjp_func.params.len());
    for req in &vjp_func.requires {
        assert_clean_wire_expr(req, vjp_func.params.len());
    }

    let decls = vec![WireDecl::Func(vjp_func.clone())];
    let module = WireModule {
        hash: [0u8; 32],
        decls,
    };

    // 1. Surface roundtrip: Wire -> Surface -> CNF text -> parse_surface -> surface_to_wire
    let lifted_surf = wire_to_surface(&module).expect("wire_to_surface must succeed");
    let cnf_text = format_cnf(&lifted_surf);
    let reparsed_surf = parse_surface(&cnf_text)
        .unwrap_or_else(|e| panic!("parse_surface failed on formatted CNF:\n{cnf_text}\nErr: {e:?}"));
    let re_wired = surface_to_wire(&reparsed_surf).expect("surface_to_wire roundtrip must succeed");
    assert_eq!(
        module.decls, re_wired.decls,
        "Clean VJP WireFunc must satisfy exact Surface<->Wire bijection:\n{cnf_text}"
    );

    // 2. Tier 0 Effect Checking
    StandardEffectChecker::new()
        .check_effects(&re_wired)
        .expect("Tier 0 effect check must accept synthesized VJP WireFunc");

    // 3. Tier 1 QF_ABVFP VC Generation & Z3 Discharge
    let vcgen = DijkstraWpEngine::for_func(vjp_func);
    let vcs = vcgen
        .generate_vcs(vjp_func)
        .expect("Tier 1 QF_ABVFP VCGen must cleanly lower synthesized VJP without Perceus errors");
    assert!(
        !vcs.is_empty(),
        "Expected non-empty IEEE-754 finiteness VCs for {}",
        vjp_func.name
    );

    if run_z3_qf_abvfp && !vjp_func.requires.is_empty() {
        let mut engine = Tier1Engine::new(Z3Config {
            custom_binary_path: None,
            timeout_ms: 10000,
            produce_models: true,
        })
        .expect("Z3 driver must initialize");
        let report = engine
            .verify_function(vjp_func)
            .expect("Tier 1 QF_ABVFP verification must succeed on bounded clean VJP");
        assert!(
            report.is_verified,
            "Expected Z3 QF_ABVFP verified VJP for {}, counterexample: {:?}",
            vjp_func.name, report.counterexample
        );
    }
}

// =========================================================================
// 1. Z3 ShapeVerifier Tests: RmsNorm, SwiGlu, Linear
// =========================================================================

#[test]
fn test_v25_z3_shape_verifier_valid_symbolic_bsd_neural_pipeline() {
    let mut verifier = ShapeVerifier::new().expect("Z3 ShapeVerifier must initialize");

    let b = DimExpr::sym("B");
    let s = DimExpr::sym("S");
    let d = DimExpr::sym("D");
    let h = DimExpr::sym("H");

    // Symbolic Transformer FFN block on [B, S, D] with H == 4 * D:
    // 1) RmsNorm([B, S, D], [D], eps = 1e-6) -> [B, S, D]
    // 2) Linear gate_proj([B, S, D], [H, D], bias = None) -> [B, S, H]
    // 3) Linear up_proj([B, S, D], [4*D, D], bias = Some([H])) -> [B, S, 4*D]
    // 4) SwiGlu(gate [B, S, H], up [B, S, 4*D]) -> [B, S, H] (discharged via H == 4*D!)
    // 5) Linear down_proj([B, S, H], [D, H], bias = Some([D])) -> [B, S, D]
    let h_4d = DimExpr::mul(DimExpr::lit(4), d.clone());

    let x_bsd = VerifiedTensorType::new(vec![b.clone(), s.clone(), d.clone()], ElemKind::F32);
    let rms_w = VerifiedTensorType::new(vec![d.clone()], ElemKind::F32);
    let w_gate = VerifiedTensorType::new(vec![h.clone(), d.clone()], ElemKind::F32);
    let w_up = VerifiedTensorType::new(vec![h_4d.clone(), d.clone()], ElemKind::F32);
    let b_up = VerifiedTensorType::new(vec![h.clone()], ElemKind::F32);
    let gate_out = VerifiedTensorType::new(vec![b.clone(), s.clone(), h.clone()], ElemKind::F32);
    let up_out = VerifiedTensorType::new(vec![b.clone(), s.clone(), h_4d], ElemKind::F32);
    let w_down = VerifiedTensorType::new(vec![d.clone(), h.clone()], ElemKind::F32);
    let b_down = VerifiedTensorType::new(vec![d.clone()], ElemKind::F32);

    let kernel = TensorKernel {
        name: "llama_swiglu_ffn_block".to_string(),
        constraints: vec![DimConstraint::Eq(
            h.clone(),
            DimExpr::mul(DimExpr::lit(4), d.clone()),
        )],
        operations: vec![
            TensorOp::RmsNorm {
                input: x_bsd.clone(),
                weight: rms_w,
                eps_bits: (1e-6f64).to_bits(),
            },
            TensorOp::Linear {
                input: x_bsd.clone(),
                weight: w_gate,
                bias: None,
            },
            TensorOp::Linear {
                input: x_bsd.clone(),
                weight: w_up,
                bias: Some(b_up),
            },
            TensorOp::SwiGlu {
                gate: gate_out.clone(),
                up: up_out,
            },
            TensorOp::Linear {
                input: gate_out,
                weight: w_down,
                bias: Some(b_down),
            },
        ],
    };

    let report = verifier
        .verify_kernel(&kernel)
        .expect("Symbolic [B, S, D] RmsNorm -> Linear -> SwiGlu -> Linear pipeline must verify");

    assert_eq!(report.output_types.len(), 5);
    assert_eq!(report.output_types[0], x_bsd);
    assert_eq!(
        report.output_types[1].shape,
        vec![b.clone(), s.clone(), h.clone()]
    );
    assert_eq!(report.output_types[3].shape, vec![b, s, h]);
    assert_eq!(report.output_types[4], x_bsd);
    assert!(
        report.discharged_obligations.len() >= 8,
        "Expected all symbolic obligations discharged via Z3"
    );

    // Also verify F64 2D pipeline [B, D] -> [B, N]
    let x_2d_f64 = VerifiedTensorType::new(vec![DimExpr::sym("M"), d.clone()], ElemKind::F64);
    let w_rms_f64 = VerifiedTensorType::new(vec![d.clone()], ElemKind::F64);
    let w_lin_f64 = VerifiedTensorType::new(vec![DimExpr::sym("N"), d], ElemKind::F64);
    let kernel_f64 = TensorKernel {
        name: "rmsnorm_linear_f64".to_string(),
        constraints: vec![],
        operations: vec![
            TensorOp::RmsNorm {
                input: x_2d_f64.clone(),
                weight: w_rms_f64,
                eps_bits: (1e-5f64).to_bits(),
            },
            TensorOp::Linear {
                input: x_2d_f64,
                weight: w_lin_f64,
                bias: None,
            },
        ],
    };
    let rep_f64 = verifier
        .verify_kernel(&kernel_f64)
        .expect("F64 pipeline must verify");
    assert_eq!(
        rep_f64.output_types[1].shape,
        vec![DimExpr::sym("M"), DimExpr::sym("N")]
    );
}

#[test]
fn test_v25_z3_shape_verifier_rejects_bad_eps_and_mismatched_dims() {
    let mut verifier = ShapeVerifier::new().expect("Z3 ShapeVerifier must initialize");

    let b = DimExpr::sym("B");
    let s = DimExpr::sym("S");
    let d = DimExpr::sym("D");
    let x_bsd = VerifiedTensorType::new(vec![b.clone(), s.clone(), d.clone()], ElemKind::F32);
    let w_d = VerifiedTensorType::new(vec![d.clone()], ElemKind::F32);

    // 1. Reject eps <= 0.0, -0.0, NaN, +Inf, -Inf
    let bad_eps_values = [
        0.0f64.to_bits(),
        (-0.0f64).to_bits(),
        (-1e-6f64).to_bits(),
        f64::NAN.to_bits(),
        f64::INFINITY.to_bits(),
        f64::NEG_INFINITY.to_bits(),
    ];
    for bad_bits in bad_eps_values {
        let bad_kernel = TensorKernel {
            name: "bad_eps_rmsnorm".to_string(),
            constraints: vec![],
            operations: vec![TensorOp::RmsNorm {
                input: x_bsd.clone(),
                weight: w_d.clone(),
                eps_bits: bad_bits,
            }],
        };
        let err = verifier
            .verify_kernel(&bad_kernel)
            .expect_err("RmsNorm must reject non-positive or non-finite epsilon");
        assert!(
            matches!(err, ShapeError::InvalidEpsilon { .. }),
            "Expected ShapeError::InvalidEpsilon for bits 0x{bad_bits:016x}, got {err:?}"
        );
    }

    // 2. Reject RmsNorm mismatched last dim (D vs D_other) with Z3 counterexample
    let w_wrong = VerifiedTensorType::new(vec![DimExpr::sym("D_other")], ElemKind::F32);
    let mismatch_rms = TensorKernel {
        name: "mismatch_rmsnorm".to_string(),
        constraints: vec![],
        operations: vec![TensorOp::RmsNorm {
            input: x_bsd.clone(),
            weight: w_wrong,
            eps_bits: (1e-5f64).to_bits(),
        }],
    };
    let err_rms = verifier.verify_kernel(&mismatch_rms).unwrap_err();
    assert!(
        matches!(err_rms, ShapeError::ShapeMismatch(_)),
        "Expected Z3 ShapeMismatch on RmsNorm dim mismatch, got {err_rms:?}"
    );

    // 3. Reject RmsNorm non-float ElemKind and rank != 1 weight
    let x_int = VerifiedTensorType::new(vec![b.clone(), d.clone()], ElemKind::I32);
    let w_int = VerifiedTensorType::new(vec![d.clone()], ElemKind::I32);
    let int_rms = TensorKernel {
        name: "int_rmsnorm".to_string(),
        constraints: vec![],
        operations: vec![TensorOp::RmsNorm {
            input: x_int,
            weight: w_int,
            eps_bits: (1e-5f64).to_bits(),
        }],
    };
    assert!(matches!(
        verifier.verify_kernel(&int_rms),
        Err(ShapeError::UnsupportedElemKind { .. })
    ));

    // 4. Reject SwiGlu mismatched symbolic dim [B, S, H] vs [B, S, D]
    let swiglu_bad = TensorKernel {
        name: "mismatch_swiglu".to_string(),
        constraints: vec![],
        operations: vec![TensorOp::SwiGlu {
            gate: VerifiedTensorType::new(
                vec![b.clone(), s.clone(), DimExpr::sym("H")],
                ElemKind::F32,
            ),
            up: x_bsd.clone(),
        }],
    };
    assert!(matches!(
        verifier.verify_kernel(&swiglu_bad),
        Err(ShapeError::ShapeMismatch(_))
    ));

    // 5. Reject Linear mismatched in_features (weight [N, K_bad] vs input [B, S, D])
    let lin_bad_in = TensorKernel {
        name: "mismatch_linear_in".to_string(),
        constraints: vec![],
        operations: vec![TensorOp::Linear {
            input: x_bsd.clone(),
            weight: VerifiedTensorType::new(
                vec![DimExpr::sym("N"), DimExpr::sym("K_bad")],
                ElemKind::F32,
            ),
            bias: None,
        }],
    };
    assert!(matches!(
        verifier.verify_kernel(&lin_bad_in),
        Err(ShapeError::ShapeMismatch(_))
    ));

    // 6. Reject Linear mismatched bias [N_bad] vs weight [N, D]
    let lin_bad_bias = TensorKernel {
        name: "mismatch_linear_bias".to_string(),
        constraints: vec![],
        operations: vec![TensorOp::Linear {
            input: x_bsd,
            weight: VerifiedTensorType::new(vec![DimExpr::sym("N"), d], ElemKind::F32),
            bias: Some(VerifiedTensorType::new(
                vec![DimExpr::sym("N_bad")],
                ElemKind::F32,
            )),
        }],
    };
    assert!(matches!(
        verifier.verify_kernel(&lin_bad_bias),
        Err(ShapeError::ShapeMismatch(_))
    ));
}

// =========================================================================
// 2. DenseTensor Forward Evaluators & Overflow Safety Tests
// =========================================================================

#[test]
fn test_v25_dense_tensor_evaluators_and_overflow_safety() {
    // 1. f32 RmsNorm with huge spikes (1e20^2 = 1e40 > f32::MAX, safe via f64 mean-square!)
    let x_f32 = DenseTensor::<f32>::from_vec(vec![1, 2], vec![3.0e20f32, -4.0e20f32]).unwrap();
    let w_f32 = DenseTensor::<f32>::from_vec(vec![2], vec![1.0f32, 2.0f32]).unwrap();
    let y_f32 = x_f32.rms_norm(&w_f32, 1e-5).unwrap();
    assert!(
        y_f32.data.iter().all(|v| v.is_finite()),
        "f32 RmsNorm must not overflow on 1e20 inputs: {:?}",
        y_f32.data
    );
    // rms([3, -4]) = sqrt((9 + 16)/2) = sqrt(12.5)
    let expected_0 = (3.0f64 / 12.5f64.sqrt()) as f32;
    let expected_1 = (-4.0f64 / 12.5f64.sqrt() * 2.0) as f32;
    assert!((y_f32.data[0] - expected_0).abs() < 1e-5);
    assert!((y_f32.data[1] - expected_1).abs() < 1e-5);

    // Reject runtime eps <= 0 or NaN
    assert!(matches!(
        x_f32.rms_norm(&w_f32, 0.0),
        Err(EvalError::NonFiniteValue { .. })
    ));
    assert!(matches!(
        x_f32.rms_norm(&w_f32, f64::NAN),
        Err(EvalError::NonFiniteValue { .. })
    ));

    // 2. SwiGlu branch-guarded sigmoid stability on ±1000.0 and ±1e18
    let gate_extreme =
        DenseTensor::<f64>::from_vec(vec![4], vec![1000.0, -1000.0, 1e18, -1e18]).unwrap();
    let up_extreme = DenseTensor::<f64>::from_vec(vec![4], vec![2.0, 3.0, 0.5, 4.0]).unwrap();
    let sw_extreme = DenseTensor::<f64>::swiglu(&gate_extreme, &up_extreme).unwrap();
    assert!(sw_extreme.data.iter().all(|v| v.is_finite()));
    assert!((sw_extreme.data[0] - 2000.0).abs() < 1e-9);
    assert!((sw_extreme.data[1] - 0.0).abs() < 1e-12);
    assert!((sw_extreme.data[2] - 0.5e18).abs() < 1e2);
    assert!((sw_extreme.data[3] - 0.0).abs() < 1e-12);

    // 3. 3D Linear [B=2, S=2, K=3] x weight [N=2, K=3] + bias [N=2] -> [2, 2, 2]
    let x_3d = DenseTensor::<f64>::from_vec(
        vec![2, 2, 3],
        vec![
            1.0, 2.0, 3.0, -1.0, 0.5, 2.0, 0.0, -2.0, 1.0, 3.0, 1.0, -1.0,
        ],
    )
    .unwrap();
    let w_lin =
        DenseTensor::<f64>::from_vec(vec![2, 3], vec![0.5, -1.0, 2.0, -0.5, 1.5, 0.25]).unwrap();
    let b_lin = DenseTensor::<f64>::from_vec(vec![2], vec![0.1, -0.2]).unwrap();
    let y_lin = x_3d.linear(&w_lin, Some(&b_lin)).unwrap();
    assert_eq!(y_lin.shape, vec![2, 2, 2]);
    // Row 0: [1, 2, 3] dot [0.5, -1, 2] + 0.1 = 0.5 - 2 + 6 + 0.1 = 4.6
    // Row 0: [1, 2, 3] dot [-0.5, 1.5, 0.25] - 0.2 = -0.5 + 3 + 0.75 - 0.2 = 3.05
    assert!((y_lin.data[0] - 4.6).abs() < 1e-12);
    assert!((y_lin.data[1] - 3.05).abs() < 1e-12);
}

// =========================================================================
// 3. Analytical Tensor VJPs vs FiniteDifferenceVerifier (< 1e-6)
// =========================================================================

#[test]
fn test_v25_vjp_rms_norm_last_dim_finite_difference() {
    let x = DenseTensor::<f64>::from_vec(
        vec![2, 2, 4],
        vec![
            0.8, -1.2, 0.5, 2.1, -0.4, 1.7, -0.9, 0.3, 1.5, 0.2, -1.8, 0.6, -2.0, 0.9, 1.1, -0.7,
        ],
    )
    .unwrap();
    let weight = DenseTensor::<f64>::from_vec(vec![4], vec![1.25, -0.75, 0.9, 1.6]).unwrap();
    let d_out = DenseTensor::<f64>::from_vec(
        vec![2, 2, 4],
        vec![
            0.3, -0.7, 1.1, -0.2, -0.5, 0.8, 0.4, -1.3, 0.9, -0.4, 0.2, 0.6, -1.1, 0.5, -0.3, 0.7,
        ],
    )
    .unwrap();
    let eps = 1e-5;

    let (d_x, d_weight) = vjp_rms_norm_last_dim(&x, &weight, &d_out, eps).unwrap();
    assert_eq!(d_x.shape, x.shape);
    assert_eq!(d_weight.shape, weight.shape);

    // 1. Verify d_x against central finite differences (< 1e-6)
    let rep_dx = FiniteDifferenceVerifier::verify_tensor_function(
        |x_pert| {
            let y = x_pert.rms_norm(&weight, eps).unwrap();
            y.data
                .iter()
                .zip(d_out.data.iter())
                .map(|(&yv, &gv)| yv * gv)
                .sum()
        },
        &x,
        &d_x,
        1e-6,
        1e-6,
    )
    .expect("vjp_rms_norm_last_dim d_x finite difference check must pass");
    assert!(rep_dx.passed && rep_dx.max_rel_error < 1e-6);

    // 2. Verify d_weight against central finite differences (< 1e-6)
    let rep_dw = FiniteDifferenceVerifier::verify_tensor_function(
        |w_pert| {
            let y = x.rms_norm(w_pert, eps).unwrap();
            y.data
                .iter()
                .zip(d_out.data.iter())
                .map(|(&yv, &gv)| yv * gv)
                .sum()
        },
        &weight,
        &d_weight,
        1e-6,
        1e-6,
    )
    .expect("vjp_rms_norm_last_dim d_weight finite difference check must pass");
    assert!(rep_dw.passed && rep_dw.max_rel_error < 1e-6);

    // Reject invalid eps
    assert!(matches!(
        vjp_rms_norm_last_dim(&x, &weight, &d_out, 0.0),
        Err(AdError::Singularity { .. })
    ));
}

#[test]
fn test_v25_vjp_swiglu_finite_difference_and_stability() {
    let gate = DenseTensor::<f64>::from_vec(
        vec![2, 3, 3],
        vec![
            -2.4, -0.7, 0.0, 0.35, 1.2, 3.1, -1.5, 0.85, -0.15, 2.2, -3.5, 0.6, -0.9, 1.75, -1.1,
            0.05, -0.45, 1.9,
        ],
    )
    .unwrap();
    let up = DenseTensor::<f64>::from_vec(
        vec![2, 3, 3],
        vec![
            1.3, -0.8, 2.1, -1.4, 0.6, -0.5, 0.9, 1.7, -2.0, -0.3, 1.1, 0.75, 2.4, -1.2, 0.4,
            -0.65, 1.5, -0.95,
        ],
    )
    .unwrap();
    let d_out = DenseTensor::<f64>::from_vec(
        vec![2, 3, 3],
        vec![
            0.5, -1.2, 0.8, 0.3, -0.7, 1.4, -0.9, 0.6, 1.1, -0.4, 0.95, -0.25, 0.7, -0.55, 1.3,
            -0.85, 0.45, 0.65,
        ],
    )
    .unwrap();

    let (d_gate, d_up) = vjp_swiglu(&gate, &up, &d_out).unwrap();
    assert_eq!(d_gate.shape, gate.shape);
    assert_eq!(d_up.shape, up.shape);

    let rep_gate = FiniteDifferenceVerifier::verify_tensor_function(
        |g_pert| {
            let y = DenseTensor::<f64>::swiglu(g_pert, &up).unwrap();
            y.data
                .iter()
                .zip(d_out.data.iter())
                .map(|(&yv, &gv)| yv * gv)
                .sum()
        },
        &gate,
        &d_gate,
        1e-6,
        1e-6,
    )
    .expect("vjp_swiglu d_gate finite difference check must pass");
    assert!(rep_gate.passed && rep_gate.max_rel_error < 1e-6);

    let rep_up = FiniteDifferenceVerifier::verify_tensor_function(
        |u_pert| {
            let y = DenseTensor::<f64>::swiglu(&gate, u_pert).unwrap();
            y.data
                .iter()
                .zip(d_out.data.iter())
                .map(|(&yv, &gv)| yv * gv)
                .sum()
        },
        &up,
        &d_up,
        1e-6,
        1e-6,
    )
    .expect("vjp_swiglu d_up finite difference check must pass");
    assert!(rep_up.passed && rep_up.max_rel_error < 1e-6);

    // Extreme ±1e18 spike NaN-freedom check
    let g_spike = DenseTensor::<f64>::from_vec(vec![2], vec![1e18, -1e18]).unwrap();
    let u_spike = DenseTensor::<f64>::from_vec(vec![2], vec![2.0, 3.0]).unwrap();
    let dy_spike = DenseTensor::<f64>::from_vec(vec![2], vec![1.0, 1.0]).unwrap();
    let (dg_s, du_s) = vjp_swiglu(&g_spike, &u_spike, &dy_spike).unwrap();
    assert!(dg_s.data.iter().all(|v| v.is_finite()));
    assert!(du_s.data.iter().all(|v| v.is_finite()));
}

#[test]
fn test_v25_vjp_linear_2d_finite_difference_with_and_without_bias() {
    // x [M=3, K=4], weight [N=2, K=4], bias [N=2], d_out [M=3, N=2]
    let x = DenseTensor::<f64>::from_vec(
        vec![3, 4],
        vec![
            0.7, -1.3, 0.4, 2.0, -0.5, 0.9, -1.6, 0.8, 1.2, 0.3, -0.7, -1.1,
        ],
    )
    .unwrap();
    let weight = DenseTensor::<f64>::from_vec(
        vec![2, 4],
        vec![0.6, -0.9, 1.4, -0.3, -1.1, 0.5, 0.75, 1.25],
    )
    .unwrap();
    let bias = DenseTensor::<f64>::from_vec(vec![2], vec![0.35, -0.8]).unwrap();
    let d_out =
        DenseTensor::<f64>::from_vec(vec![3, 2], vec![0.9, -0.4, -1.2, 0.7, 0.5, 1.3]).unwrap();

    let (d_x, d_weight, d_bias_opt) = vjp_linear_2d(&x, &weight, &d_out, true).unwrap();
    let d_bias = d_bias_opt.expect("has_bias = true must return Some(d_bias)");
    assert_eq!(d_x.shape, vec![3, 4]);
    assert_eq!(d_weight.shape, vec![2, 4]);
    assert_eq!(d_bias.shape, vec![2]);

    let (_, _, d_bias_none) = vjp_linear_2d(&x, &weight, &d_out, false).unwrap();
    assert!(d_bias_none.is_none());

    let rep_dx = FiniteDifferenceVerifier::verify_tensor_function(
        |x_pert| {
            let y = x_pert.linear(&weight, Some(&bias)).unwrap();
            y.data
                .iter()
                .zip(d_out.data.iter())
                .map(|(&yv, &gv)| yv * gv)
                .sum()
        },
        &x,
        &d_x,
        1e-6,
        1e-6,
    )
    .expect("vjp_linear_2d d_x finite difference check must pass");
    assert!(rep_dx.passed && rep_dx.max_rel_error < 1e-6);

    let rep_dw = FiniteDifferenceVerifier::verify_tensor_function(
        |w_pert| {
            let y = x.linear(w_pert, Some(&bias)).unwrap();
            y.data
                .iter()
                .zip(d_out.data.iter())
                .map(|(&yv, &gv)| yv * gv)
                .sum()
        },
        &weight,
        &d_weight,
        1e-6,
        1e-6,
    )
    .expect("vjp_linear_2d d_weight finite difference check must pass");
    assert!(rep_dw.passed && rep_dw.max_rel_error < 1e-6);

    let rep_db = FiniteDifferenceVerifier::verify_tensor_function(
        |b_pert| {
            let y = x.linear(&weight, Some(b_pert)).unwrap();
            y.data
                .iter()
                .zip(d_out.data.iter())
                .map(|(&yv, &gv)| yv * gv)
                .sum()
        },
        &bias,
        &d_bias,
        1e-6,
        1e-6,
    )
    .expect("vjp_linear_2d d_bias finite difference check must pass");
    assert!(rep_db.passed && rep_db.max_rel_error < 1e-6);
}

// =========================================================================
// 4. Clean Scalar VJP `WireFunc` Export (`synthesize_clean_vjp_func`)
// =========================================================================

#[test]
fn test_v25_clean_vjp_func_polynomials_and_multiparam() {
    // 1. Unary polynomial with Let-bindings and contracts:
    // f(x) = let x2 = x * x; 3.0 * (x2 * x) - 2.0 * x2 + 5.0 * x - 7.0
    let src_poly = r#"
mod v25_poly

fn cubic_poly(x: f64) -> f64 with [pure]
  req x >= -100.0
  req x <= 100.0 {
  let x2 = x * x;
  3.0 * (x2 * x) - 2.0 * x2 + 5.0 * x - 7.0
}
"#;
    let poly_fn = parse_first_wire_func(src_poly);

    let grad0 = ReverseModeAd::synthesize_clean_vjp_func(&poly_fn, 0).unwrap();
    assert_eq!(grad0.name, "cubic_poly__grad_0");
    assert_eq!(grad0.params, vec!["f64", "f64"]);
    assert_eq!(grad0.ret_type, "f64");
    assert_eq!(grad0.effects, vec!["pure"]);
    assert_eq!(grad0.requires.len(), 3);

    let unary_vjp = ReverseModeAd::synthesize_unary_vjp_func(&poly_fn).unwrap();
    assert_eq!(unary_vjp.name, "cubic_poly__vjp");
    assert_eq!(unary_vjp.params, vec!["f64", "f64"]);

    assert_surface_roundtrip_and_tier0_vcgen(&unary_vjp, true);

    for &x_val in &[-4.5, -1.2, 0.0, 0.75, 2.3, 6.0] {
        for &d_out in &[1.0, -2.5, 0.4] {
            let ana_cot = eval_scalar_wire_func(&unary_vjp, &[x_val, d_out]).unwrap();
            let rep = FiniteDifferenceVerifier::verify_scalar_function(
                |xs| {
                    let x = xs[0];
                    let fx = 3.0 * x.powi(3) - 2.0 * x.powi(2) + 5.0 * x - 7.0;
                    d_out * fx
                },
                &[x_val],
                &[ana_cot],
                1e-6,
                1e-6,
            )
            .expect("Polynomial clean VJP finite difference check must pass");
            assert!(rep.passed && rep.max_rel_error < 1e-6);
        }
    }

    // 2. Multi-parameter scalar function f(a, b, unused_c) = a * a * b - 4.0 * b + 2.0 * a
    let src_multi = r#"
mod v25_multi

fn bi_poly(a: f64, b: f64, c: f64) -> f64 with [pure]
  req a >= -50.0
  req a <= 50.0
  req b >= -50.0
  req b <= 50.0
  req c >= -50.0
  req c <= 50.0 {
  a * a * b - 4.0 * b + 2.0 * a
}
"#;
    let multi_fn = parse_first_wire_func(src_multi);
    assert!(ReverseModeAd::synthesize_unary_vjp_func(&multi_fn).is_err());
    assert!(ReverseModeAd::synthesize_clean_vjp_func(&multi_fn, 3).is_err());

    let grad_a = ReverseModeAd::synthesize_clean_vjp_func(&multi_fn, 0).unwrap();
    let grad_b = ReverseModeAd::synthesize_clean_vjp_func(&multi_fn, 1).unwrap();
    let grad_c = ReverseModeAd::synthesize_clean_vjp_func(&multi_fn, 2).unwrap();
    assert_eq!(grad_a.name, "bi_poly__grad_0");
    assert_eq!(grad_b.name, "bi_poly__grad_1");
    assert_eq!(grad_c.name, "bi_poly__grad_2");
    assert_eq!(grad_a.params, vec!["f64", "f64", "f64", "f64"]);

    assert_surface_roundtrip_and_tier0_vcgen(&grad_a, true);
    assert_surface_roundtrip_and_tier0_vcgen(&grad_b, true);
    assert_surface_roundtrip_and_tier0_vcgen(&grad_c, true);

    let pt = [2.5, -1.7, 9.3];
    let d_out = 1.8;
    let ga = eval_scalar_wire_func(&grad_a, &[pt[0], pt[1], pt[2], d_out]).unwrap();
    let gb = eval_scalar_wire_func(&grad_b, &[pt[0], pt[1], pt[2], d_out]).unwrap();
    let gc = eval_scalar_wire_func(&grad_c, &[pt[0], pt[1], pt[2], d_out]).unwrap();
    assert_eq!(gc, 0.0, "Unused parameter gradient must be exact 0.0");

    let rep_multi = FiniteDifferenceVerifier::verify_scalar_function(
        |xs| {
            let (a, b) = (xs[0], xs[1]);
            d_out * (a * a * b - 4.0 * b + 2.0 * a)
        },
        &pt,
        &[ga, gb, gc],
        1e-6,
        1e-6,
    )
    .expect("Multi-parameter clean VJP finite difference check must pass");
    assert!(rep_multi.passed && rep_multi.max_rel_error < 1e-6);
}

#[test]
fn test_v25_clean_vjp_func_guarded_rational_and_z3_qf_abvfp() {
    let src_rat = r#"
mod v25_rational

fn guarded_rat(x: f64) -> f64 with [div]
  req x >= -100.0
  req x <= 100.0 {
  x / (1.0 + x * x)
}
"#;
    let rat_fn = parse_first_wire_func(src_rat);
    let rat_vjp = ReverseModeAd::synthesize_unary_vjp_func(&rat_fn).unwrap();

    assert_eq!(rat_vjp.name, "guarded_rat__vjp");
    assert_eq!(rat_vjp.params, vec!["f64", "f64"]);
    assert_eq!(rat_vjp.effects, vec!["div"]);
    assert_eq!(
        rat_vjp.requires.len(),
        3,
        "Must inherit shifted requires + bounded d_out [-1000, 1000]"
    );

    assert_surface_roundtrip_and_tier0_vcgen(&rat_vjp, false);

    // Constant-denominator `[div]` function also discharges full Z3 QF_ABVFP end-to-end:
    let src_const_div = r#"
mod v25_const_div

fn damped_quad(x: f64) -> f64 with [div]
  req x >= -100.0
  req x <= 100.0 {
  (x * x - 3.0 * x) / 4.0
}
"#;
    let cdiv_fn = parse_first_wire_func(src_const_div);
    let cdiv_vjp = ReverseModeAd::synthesize_unary_vjp_func(&cdiv_fn).unwrap();
    assert_eq!(cdiv_vjp.effects, vec!["div"]);
    assert_surface_roundtrip_and_tier0_vcgen(&cdiv_vjp, true);

    for &x_val in &[-8.0, -2.0, -0.6, 0.0, 0.5, 1.0, 3.5, 12.0] {
        for &d_out in &[1.0, -3.2] {
            let ana = eval_scalar_wire_func(&rat_vjp, &[x_val, d_out]).unwrap();
            let rep = FiniteDifferenceVerifier::verify_scalar_function(
                |xs| {
                    let x = xs[0];
                    d_out * (x / (1.0 + x * x))
                },
                &[x_val],
                &[ana],
                1e-6,
                1e-6,
            )
            .expect("Guarded rational clean VJP finite difference check must pass");
            assert!(rep.passed && rep.max_rel_error < 1e-6);
        }
    }
}

#[test]
fn test_v25_clean_vjp_func_piecewise_gamma_leaky_relu_and_hardtanh() {
    // 1. LeakyReLU: if x >= 0.0 then x else 0.01 * x
    let src_lrelu = r#"
mod v25_lrelu

fn leaky_relu(x: f64) -> f64 with [pure]
  req x >= -1000.0
  req x <= 1000.0 {
  if x >= 0.0 then {
    x
  } else {
    0.01 * x
  }
}
"#;
    let lrelu_fn = parse_first_wire_func(src_lrelu);
    let lrelu_vjp = ReverseModeAd::synthesize_unary_vjp_func(&lrelu_fn).unwrap();
    assert_surface_roundtrip_and_tier0_vcgen(&lrelu_vjp, true);

    for &x_val in &[-15.0, -0.25, 0.25, 9.5] {
        let d_out = 2.5;
        let ana = eval_scalar_wire_func(&lrelu_vjp, &[x_val, d_out]).unwrap();
        let rep = FiniteDifferenceVerifier::verify_scalar_function(
            |xs| {
                let x = xs[0];
                d_out * if x >= 0.0 { x } else { 0.01 * x }
            },
            &[x_val],
            &[ana],
            1e-6,
            1e-6,
        )
        .expect("LeakyReLU clean VJP finite difference check must pass");
        assert!(rep.passed && rep.max_rel_error < 1e-6);
    }

    // 2. HardTanh: if x < -1.0 then -1.0 else if x > 1.0 then 1.0 else x
    let src_htanh = r#"
mod v25_htanh

fn hardtanh(x: f64) -> f64 with [pure]
  req x >= -1000.0
  req x <= 1000.0 {
  if x < -1.0 then {
    -1.0
  } else {
    if x > 1.0 then {
      1.0
    } else {
      x
    }
  }
}
"#;
    let htanh_fn = parse_first_wire_func(src_htanh);
    let htanh_vjp = ReverseModeAd::synthesize_clean_vjp_func(&htanh_fn, 0).unwrap();
    assert_eq!(htanh_vjp.name, "hardtanh__grad_0");
    assert_surface_roundtrip_and_tier0_vcgen(&htanh_vjp, true);

    for &x_val in &[-5.0, -1.5, -0.6, 0.0, 0.45, 1.5, 7.0] {
        let d_out = -1.75;
        let ana = eval_scalar_wire_func(&htanh_vjp, &[x_val, d_out]).unwrap();
        let rep = FiniteDifferenceVerifier::verify_scalar_function(
            |xs| {
                let x = xs[0];
                d_out * x.clamp(-1.0, 1.0)
            },
            &[x_val],
            &[ana],
            1e-6,
            1e-6,
        )
        .expect("HardTanh clean VJP finite difference check must pass");
        assert!(rep.passed && rep.max_rel_error < 1e-6);
    }
}
