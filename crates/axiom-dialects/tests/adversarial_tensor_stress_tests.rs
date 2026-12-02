#![forbid(unsafe_code)]

//! Milestone P3-W1A Adversarial Challenger Test Suite
//! Rigorous stress-testing of:
//! 1. SMT shape verification edge cases (QF_NIA volume conservation, broadcast mismatches,
//!    inner dimension rejection, Z3 < 10ms SLA).
//! 2. DenseTensor numerical stability (extreme logits in Softmax, zero-size dimensions,
//!    large scale attention).
//! 3. Autodiff gradient precision vs finite differences (< 1e-6 tolerance) for VJP of
//!    MatMul, Softmax, and Scaled Dot-Product Attention (Q, K, V).

use axiom_dialects::*;

// =========================================================================
// 1. SMT SHAPE VERIFICATION ADVERSARIAL STRESS TESTS
// =========================================================================

#[test]
fn test_adversarial_smt_reshape_nonlinear_factorization() {
    let mut verifier = match ShapeVerifier::new() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("Skipping Z3 test (solver unavailable): {e}");
            return;
        }
    };

    // Non-linear 4D to 3D reshape: [B, H, W, C] -> [B, H * W, C]
    let input = VerifiedTensorType::new(
        vec![
            DimExpr::sym("B"),
            DimExpr::sym("H"),
            DimExpr::sym("W"),
            DimExpr::sym("C"),
        ],
        ElemKind::F32,
    );
    let target_shape = vec![
        DimExpr::sym("B"),
        DimExpr::mul(DimExpr::sym("H"), DimExpr::sym("W")),
        DimExpr::sym("C"),
    ];

    let kernel = TensorKernel {
        name: "reshape_4d_to_3d_nonlinear".to_string(),
        constraints: vec![
            DimConstraint::GtZero("B".to_string()),
            DimConstraint::GtZero("H".to_string()),
            DimConstraint::GtZero("W".to_string()),
            DimConstraint::GtZero("C".to_string()),
        ],
        operations: vec![TensorOp::Reshape {
            input,
            target_shape,
        }],
    };

    let report = verifier
        .verify_kernel(&kernel)
        .expect("Non-linear volume conservation should be discharged by QF_NIA in Z3");
    assert_eq!(report.discharged_obligations.len(), 1);
    assert_eq!(report.discharged_obligations[0].smt_logic, "QF_NIA");
    assert!(
        report.elapsed_micros < 20_000,
        "Reshape QF_NIA check must complete under SLA"
    );
}

#[test]
fn test_adversarial_smt_reshape_non_conserving_rejected() {
    let mut verifier = match ShapeVerifier::new() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("Skipping Z3 test (solver unavailable): {e}");
            return;
        }
    };

    // Non-conserving reshape: [B, H * W] -> [B, H * W + 1]
    let input = VerifiedTensorType::new(
        vec![
            DimExpr::sym("B"),
            DimExpr::mul(DimExpr::sym("H"), DimExpr::sym("W")),
        ],
        ElemKind::F32,
    );
    let target_shape = vec![
        DimExpr::sym("B"),
        DimExpr::add(
            DimExpr::mul(DimExpr::sym("H"), DimExpr::sym("W")),
            DimExpr::lit(1),
        ),
    ];

    let kernel = TensorKernel {
        name: "reshape_non_conserving".to_string(),
        constraints: vec![
            DimConstraint::GtZero("B".to_string()),
            DimConstraint::GtZero("H".to_string()),
            DimConstraint::GtZero("W".to_string()),
        ],
        operations: vec![TensorOp::Reshape {
            input,
            target_shape,
        }],
    };

    let result = verifier.verify_kernel(&kernel);
    assert!(
        result.is_err(),
        "Non-conserving reshape must be rejected by Z3"
    );
    if let Err(ShapeError::ShapeMismatch(sm)) = result {
        assert_eq!(sm.op_name, "Reshape");
        assert!(sm.obligation_desc.contains("volume conservation"));
    } else {
        panic!("Expected ShapeMismatch error, got {result:?}");
    }
}

#[test]
fn test_adversarial_smt_broadcast_mismatch_counterexample() {
    let mut verifier = match ShapeVerifier::new() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("Skipping Z3 test (solver unavailable): {e}");
            return;
        }
    };

    // Broadcast mismatch: [B, 3, D] and [B, 5, D]
    // Dim #1 has 3 vs 5, neither is 1, so broadcast is impossible.
    let lhs = VerifiedTensorType::new(
        vec![DimExpr::sym("B"), DimExpr::lit(3), DimExpr::sym("D")],
        ElemKind::F32,
    );
    let rhs = VerifiedTensorType::new(
        vec![DimExpr::sym("B"), DimExpr::lit(5), DimExpr::sym("D")],
        ElemKind::F32,
    );

    let kernel = TensorKernel {
        name: "broadcast_literal_mismatch".to_string(),
        constraints: vec![
            DimConstraint::GtZero("B".to_string()),
            DimConstraint::GtZero("D".to_string()),
        ],
        operations: vec![TensorOp::Broadcast { lhs, rhs }],
    };

    let result = verifier.verify_kernel(&kernel);
    assert!(result.is_err(), "Mismatched broadcast dims 3 and 5 must fail");
    if let Err(ShapeError::ShapeMismatch(sm)) = result {
        assert_eq!(sm.op_name, "Broadcast");
        assert!(sm.obligation_desc.contains("Broadcast dim #1"));
    } else {
        panic!("Expected ShapeMismatch error, got {result:?}");
    }
}

#[test]
fn test_adversarial_smt_broadcast_symbolic_unconstrained_mismatch() {
    let mut verifier = match ShapeVerifier::new() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("Skipping Z3 test (solver unavailable): {e}");
            return;
        }
    };

    // Symbolic broadcast: [B, S1, D] and [B, S2, D] without S1 == S2 or S1 == 1 or S2 == 1
    let lhs = VerifiedTensorType::new(
        vec![DimExpr::sym("B"), DimExpr::sym("S1"), DimExpr::sym("D")],
        ElemKind::F32,
    );
    let rhs = VerifiedTensorType::new(
        vec![DimExpr::sym("B"), DimExpr::sym("S2"), DimExpr::sym("D")],
        ElemKind::F32,
    );

    let kernel = TensorKernel {
        name: "broadcast_symbolic_unconstrained".to_string(),
        constraints: vec![
            DimConstraint::GtZero("B".to_string()),
            DimConstraint::GtZero("S1".to_string()),
            DimConstraint::GtZero("S2".to_string()),
            DimConstraint::GtZero("D".to_string()),
        ],
        operations: vec![TensorOp::Broadcast { lhs, rhs }],
    };

    let result = verifier.verify_kernel(&kernel);
    assert!(
        result.is_err(),
        "Unconstrained symbolic broadcast must fail and synthesize counterexample"
    );
    if let Err(ShapeError::ShapeMismatch(sm)) = result {
        assert_eq!(sm.op_name, "Broadcast");
        // Counterexample model should demonstrate a case where S1 != S2 and neither is 1
        assert!(sm.obligation_desc.contains("Broadcast dim #1"));
    } else {
        panic!("Expected ShapeMismatch error, got {result:?}");
    }
}

#[test]
fn test_adversarial_smt_attention_feature_mismatch_counterexample() {
    let mut verifier = match ShapeVerifier::new() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("Skipping Z3 test (solver unavailable): {e}");
            return;
        }
    };

    // Q has feature dim D1, K has feature dim D2 (D1 != D2)
    let q = VerifiedTensorType::new(
        vec![DimExpr::sym("B"), DimExpr::sym("Sq"), DimExpr::sym("D1")],
        ElemKind::F32,
    );
    let k = VerifiedTensorType::new(
        vec![DimExpr::sym("B"), DimExpr::sym("Sk"), DimExpr::sym("D2")],
        ElemKind::F32,
    );
    let v = VerifiedTensorType::new(
        vec![DimExpr::sym("B"), DimExpr::sym("Sk"), DimExpr::sym("Dv")],
        ElemKind::F32,
    );

    let kernel = TensorKernel {
        name: "attention_feature_mismatch".to_string(),
        constraints: vec![
            DimConstraint::GtZero("B".to_string()),
            DimConstraint::GtZero("Sq".to_string()),
            DimConstraint::GtZero("Sk".to_string()),
            DimConstraint::GtZero("D1".to_string()),
            DimConstraint::GtZero("D2".to_string()),
            DimConstraint::GtZero("Dv".to_string()),
        ],
        operations: vec![TensorOp::ScaledDotProductAttention { q, k, v }],
    };

    let result = verifier.verify_kernel(&kernel);
    assert!(
        result.is_err(),
        "Mismatched D1 != D2 in Attention must fail"
    );
    if let Err(ShapeError::ShapeMismatch(sm)) = result {
        assert_eq!(sm.op_name, "ScaledDotProductAttention");
        assert!(sm.obligation_desc.contains("feature dim match"));
    } else {
        panic!("Expected ShapeMismatch error, got {result:?}");
    }
}

#[test]
fn test_adversarial_smt_z3_sla_multi_op_pipeline() {
    let mut verifier = match ShapeVerifier::new() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("Skipping Z3 test (solver unavailable): {e}");
            return;
        }
    };

    // Construct a multi-op pipeline:
    // 1. MatMul: [B, M, K] x [B, K, N] -> [B, M, N]
    // 2. Softmax: along axis 2 on [B, M, N] -> [B, M, N]
    // 3. Scale: [B, M, N] -> [B, M, N]
    // 4. Add: [B, M, N] + [B, M, N] -> [B, M, N]
    // 5. Transpose: [B, M, N] perm [0, 2, 1] -> [B, N, M]
    let b = DimExpr::sym("B");
    let m = DimExpr::sym("M");
    let k = DimExpr::sym("K");
    let n = DimExpr::sym("N");

    let t_bmk = VerifiedTensorType::new(vec![b.clone(), m.clone(), k.clone()], ElemKind::F32);
    let t_bkn = VerifiedTensorType::new(vec![b.clone(), k.clone(), n.clone()], ElemKind::F32);
    let t_bmn = VerifiedTensorType::new(vec![b.clone(), m.clone(), n.clone()], ElemKind::F32);

    let kernel = TensorKernel {
        name: "deep_multi_op_pipeline".to_string(),
        constraints: vec![
            DimConstraint::GtZero("B".to_string()),
            DimConstraint::GtZero("M".to_string()),
            DimConstraint::GtZero("K".to_string()),
            DimConstraint::GtZero("N".to_string()),
        ],
        operations: vec![
            TensorOp::MatMul {
                lhs: t_bmk,
                rhs: t_bkn,
            },
            TensorOp::Softmax {
                input: t_bmn.clone(),
                axis: 2,
            },
            TensorOp::Scale {
                input: t_bmn.clone(),
            },
            TensorOp::Add {
                lhs: t_bmn.clone(),
                rhs: t_bmn.clone(),
            },
            TensorOp::Transpose {
                input: t_bmn,
                permutation: vec![0, 2, 1],
            },
        ],
    };

    let report = verifier
        .verify_kernel(&kernel)
        .expect("Multi-op pipeline shape obligations must all discharge");

    // MatMul has 2 obligations (batch match, inner dim match), Add has 3 (b, m, n matches)
    assert_eq!(report.discharged_obligations.len(), 5);
    let avg_per_obligation = report.elapsed_micros / report.discharged_obligations.len() as u64;
    assert!(
        avg_per_obligation < 10_000,
        "SLA Violation: average {avg_per_obligation} µs per obligation exceeds 10ms (10,000 µs) ceiling"
    );
}

// =========================================================================
// 2. DENSE TENSOR NUMERICAL STABILITY & EDGE CASES
// =========================================================================

#[test]
fn test_adversarial_dense_softmax_extreme_logits() {
    // 1. Extreme large logits: [10000.0, 10005.0]
    let t_large = DenseTensor::<f32>::from_vec(vec![1, 2], vec![10000.0, 10005.0]).unwrap();
    let s_large = t_large.softmax(1).expect("Softmax should not overflow");
    assert!(!s_large.data[0].is_nan() && !s_large.data[0].is_infinite());
    assert!(!s_large.data[1].is_nan() && !s_large.data[1].is_infinite());
    let sum_large: f32 = s_large.data.iter().sum();
    assert!((sum_large - 1.0).abs() < 1e-5);
    // exp(10000 - 10005) = exp(-5) ~ 0.00673795
    // p1 ~ 0.00669285, p2 ~ 0.99330715
    assert!((s_large.data[1] - 0.993_307_2).abs() < 1e-4);

    // 2. Extreme negative logits: [-10005.0, -10000.0]
    let t_neg = DenseTensor::<f32>::from_vec(vec![1, 2], vec![-10005.0, -10000.0]).unwrap();
    let s_neg = t_neg.softmax(1).expect("Softmax should not underflow to NaN");
    let sum_neg: f32 = s_neg.data.iter().sum();
    assert!((sum_neg - 1.0).abs() < 1e-5);
    assert!((s_neg.data[1] - 0.993_307_2).abs() < 1e-4);

    // 3. All identical extreme logits: [1e20, 1e20, 1e20, 1e20]
    let t_ident = DenseTensor::<f64>::from_vec(vec![1, 4], vec![1e20, 1e20, 1e20, 1e20]).unwrap();
    let s_ident = t_ident.softmax(1).expect("Uniform extreme softmax failed");
    for &p in &s_ident.data {
        assert!((p - 0.25).abs() < 1e-7);
    }

    // 4. Massive dynamic range with -f64::INFINITY
    let t_inf = DenseTensor::<f64>::from_vec(vec![1, 3], vec![f64::NEG_INFINITY, 0.0, 1.0]).unwrap();
    let s_inf = t_inf.softmax(1).expect("Softmax with -inf failed");
    assert_eq!(s_inf.data[0], 0.0);
    assert!(!s_inf.data[1].is_nan());
    assert!(!s_inf.data[2].is_nan());
    let sum_inf: f64 = s_inf.data.iter().sum();
    assert!((sum_inf - 1.0).abs() < 1e-7);
}

#[test]
fn test_adversarial_dense_zero_size_dimensions() {
    // 1. Zero-dimension matrix: [0, 5]
    let t_zero_row = DenseTensor::<f32>::from_vec(vec![0, 5], vec![]).unwrap();
    assert_eq!(t_zero_row.data.len(), 0);
    assert_eq!(t_zero_row.rank(), 2);

    // 2. Zero-dimension matrix: [5, 0]
    let t_zero_col = DenseTensor::<f32>::from_vec(vec![5, 0], vec![]).unwrap();
    assert_eq!(t_zero_col.data.len(), 0);

    // 3. MatMul with zero-dimension: [0, 5] x [5, 3] -> [0, 3]
    let t_rhs = DenseTensor::<f32>::zeros(vec![5, 3]);
    let t_res = t_zero_row.matmul(&t_rhs).expect("MatMul [0, 5] x [5, 3] should succeed");
    assert_eq!(t_res.shape, vec![0, 3]);
    assert_eq!(t_res.data.len(), 0);

    // 4. MatMul with inner dimension 0: [2, 0] x [0, 3] -> [2, 3] (zeros)
    let t_k_zero_lhs = DenseTensor::<f32>::from_vec(vec![2, 0], vec![]).unwrap();
    let t_k_zero_rhs = DenseTensor::<f32>::from_vec(vec![0, 3], vec![]).unwrap();
    let t_k_res = t_k_zero_lhs
        .matmul(&t_k_zero_rhs)
        .expect("MatMul [2, 0] x [0, 3] should succeed");
    assert_eq!(t_k_res.shape, vec![2, 3]);
    assert_eq!(t_k_res.data.len(), 6);
    assert!(t_k_res.data.iter().all(|&x| x == 0.0));

    // 5. Transpose on zero-dimension tensor: [0, 5] perm [1, 0] -> [5, 0]
    let t_transposed = t_zero_row.transpose(&[1, 0]).expect("Transpose on empty tensor should succeed");
    assert_eq!(t_transposed.shape, vec![5, 0]);
    assert_eq!(t_transposed.data.len(), 0);

    // 6. Scale on empty tensor
    let t_scaled = t_zero_row.scale(2.5);
    assert_eq!(t_scaled.shape, vec![0, 5]);
    assert_eq!(t_scaled.data.len(), 0);

    // 7. Add on empty tensors
    let t_added = t_zero_row.add(&t_zero_row).expect("Add on empty tensors should succeed");
    assert_eq!(t_added.shape, vec![0, 5]);
    assert_eq!(t_added.data.len(), 0);
}

#[test]
fn test_adversarial_dense_scaled_dot_product_attention_stability() {
    // Large values in Q and K (magnitude 50.0) with scale 1/sqrt(D)
    let d = 4usize;
    let scale = 1.0 / (d as f64).sqrt();

    let q_data = vec![
        50.0, -50.0, 50.0, -50.0, // seq 0
        -50.0, 50.0, -50.0, 50.0, // seq 1
    ];
    let k_data = vec![
        50.0, -50.0, 50.0, -50.0, // seq 0
        -50.0, 50.0, -50.0, 50.0, // seq 1
    ];
    let v_data = vec![
        1.0, 2.0, 3.0, 4.0, // seq 0
        5.0, 6.0, 7.0, 8.0, // seq 1
    ];

    let q = DenseTensor::<f64>::from_vec(vec![1, 2, d], q_data).unwrap();
    let k = DenseTensor::<f64>::from_vec(vec![1, 2, d], k_data).unwrap();
    let v = DenseTensor::<f64>::from_vec(vec![1, 2, d], v_data).unwrap();

    let out = DenseTensor::<f64>::scaled_dot_product_attention(&q, &k, &v, scale)
        .expect("Attention with large logits should succeed without overflow");

    assert_eq!(out.shape, vec![1, 2, d]);
    for &val in &out.data {
        assert!(!val.is_nan(), "Attention output must not be NaN");
        assert!(!val.is_infinite(), "Attention output must not be Infinite");
    }
}

// =========================================================================
// 3. AUTODIFF GRADIENT PRECISION VS FINITE DIFFERENCES (< 1e-6 TOLERANCE)
// =========================================================================

#[test]
fn test_adversarial_autodiff_matmul_2d_both_gradients() {
    // X [2, 3], Y [3, 2]
    let x = DenseTensor::<f64>::from_vec(
        vec![2, 3],
        vec![1.5, -2.0, 0.5, 3.0, 1.0, -1.5],
    )
    .unwrap();
    let y = DenseTensor::<f64>::from_vec(
        vec![3, 2],
        vec![0.5, 2.0, -1.0, 1.5, 2.5, -0.5],
    )
    .unwrap();

    // Loss L = sum(Z) where Z = X Y
    let cotangent = DenseTensor::<f64>::from_vec(vec![2, 2], vec![1.0, 1.0, 1.0, 1.0]).unwrap();
    let (bar_x, bar_y) = vjp_matmul_2d(&x, &y, &cotangent).unwrap();

    // 1. Verify bar_X numerically
    let y_clone = y.clone();
    let report_x = FiniteDifferenceVerifier::verify_tensor_function(
        |x_t| {
            let z = x_t.matmul(&y_clone).unwrap();
            z.data.iter().sum()
        },
        &x,
        &bar_x,
        1e-5,
        1e-6,
    )
    .expect("MatMul bar_X gradient mismatch against finite differences");
    assert!(report_x.passed, "bar_X must match numerical gradient within 1e-6");
    assert!(report_x.max_rel_error < 1e-6);

    // 2. Verify bar_Y numerically
    let x_clone = x.clone();
    let report_y = FiniteDifferenceVerifier::verify_tensor_function(
        |y_t| {
            let z = x_clone.matmul(y_t).unwrap();
            z.data.iter().sum()
        },
        &y,
        &bar_y,
        1e-5,
        1e-6,
    )
    .expect("MatMul bar_Y gradient mismatch against finite differences");
    assert!(report_y.passed, "bar_Y must match numerical gradient within 1e-6");
    assert!(report_y.max_rel_error < 1e-6);
}

#[test]
fn test_adversarial_autodiff_attention_vjp_all_gradients_square() {
    // Verify Q, K, and V gradients for square attention [1, 2, 2]
    let q = DenseTensor::<f64>::from_vec(vec![1, 2, 2], vec![1.2, -0.8, 0.4, 1.5]).unwrap();
    let k = DenseTensor::<f64>::from_vec(vec![1, 2, 2], vec![-0.5, 1.1, 0.9, -1.2]).unwrap();
    let v = DenseTensor::<f64>::from_vec(vec![1, 2, 2], vec![2.5, -1.0, 0.5, 3.2]).unwrap();
    let cotangent = DenseTensor::<f64>::from_vec(vec![1, 2, 2], vec![1.0, 1.0, 1.0, 1.0]).unwrap();
    let scale = 0.7071067811865475; // 1 / sqrt(2)

    let (bar_q, bar_k, bar_v) =
        vjp_scaled_dot_product_attention(&q, &k, &v, scale, &cotangent).unwrap();

    // 1. Verify bar_Q against central finite differences
    let k_for_q = k.clone();
    let v_for_q = v.clone();
    let rep_q = FiniteDifferenceVerifier::verify_tensor_function(
        |q_t| {
            let out = DenseTensor::<f64>::scaled_dot_product_attention(q_t, &k_for_q, &v_for_q, scale)
                .unwrap();
            out.data.iter().sum()
        },
        &q,
        &bar_q,
        1e-5,
        1e-6,
    )
    .expect("Attention bar_Q gradient mismatch");
    assert!(rep_q.passed, "bar_Q must pass < 1e-6 tolerance (actual: {:e})", rep_q.max_rel_error);

    // 2. Verify bar_K against central finite differences
    let q_for_k = q.clone();
    let v_for_k = v.clone();
    let rep_k = FiniteDifferenceVerifier::verify_tensor_function(
        |k_t| {
            let out = DenseTensor::<f64>::scaled_dot_product_attention(&q_for_k, k_t, &v_for_k, scale)
                .unwrap();
            out.data.iter().sum()
        },
        &k,
        &bar_k,
        1e-5,
        1e-6,
    )
    .expect("Attention bar_K gradient mismatch");
    assert!(rep_k.passed, "bar_K must pass < 1e-6 tolerance (actual: {:e})", rep_k.max_rel_error);

    // 3. Verify bar_V against central finite differences
    let q_for_v = q.clone();
    let k_for_v = k.clone();
    let rep_v = FiniteDifferenceVerifier::verify_tensor_function(
        |v_t| {
            let out = DenseTensor::<f64>::scaled_dot_product_attention(&q_for_v, &k_for_v, v_t, scale)
                .unwrap();
            out.data.iter().sum()
        },
        &v,
        &bar_v,
        1e-5,
        1e-6,
    )
    .expect("Attention bar_V gradient mismatch");
    assert!(rep_v.passed, "bar_V must pass < 1e-6 tolerance (actual: {:e})", rep_v.max_rel_error);
}

#[test]
fn test_adversarial_autodiff_attention_vjp_all_gradients_rectangular() {
    // Verify Q, K, and V gradients for cross-attention with Sq != Sk:
    // Q [1, 2, 3], K [1, 4, 3], V [1, 4, 2]
    let q = DenseTensor::<f64>::from_vec(
        vec![1, 2, 3],
        vec![0.8, -0.5, 1.2, -1.0, 0.4, 0.6],
    )
    .unwrap();
    let k = DenseTensor::<f64>::from_vec(
        vec![1, 4, 3],
        vec![
            0.5, 1.0, -0.5,
            -0.8, 0.2, 0.9,
            1.1, -0.4, -0.3,
            0.2, -0.7, 0.8,
        ],
    )
    .unwrap();
    let v = DenseTensor::<f64>::from_vec(
        vec![1, 4, 2],
        vec![
            1.5, -0.5,
            0.8, 1.2,
            -1.0, 0.4,
            0.5, 2.0,
        ],
    )
    .unwrap();
    // Cotangent has shape of output: [1, Sq, Dv] = [1, 2, 2]
    let cotangent = DenseTensor::<f64>::from_vec(
        vec![1, 2, 2],
        vec![1.0, 0.5, -0.5, 1.2],
    )
    .unwrap();
    let scale = 0.5773502691896257; // 1 / sqrt(3)

    let (bar_q, bar_k, bar_v) =
        vjp_scaled_dot_product_attention(&q, &k, &v, scale, &cotangent).unwrap();

    assert_eq!(bar_q.shape, vec![1, 2, 3]);
    assert_eq!(bar_k.shape, vec![1, 4, 3]);
    assert_eq!(bar_v.shape, vec![1, 4, 2]);

    // 1. Verify rectangular bar_Q against central finite differences
    let k_for_q = k.clone();
    let v_for_q = v.clone();
    let cot_for_q = cotangent.clone();
    let rep_q = FiniteDifferenceVerifier::verify_tensor_function(
        |q_t| {
            let out = DenseTensor::<f64>::scaled_dot_product_attention(q_t, &k_for_q, &v_for_q, scale)
                .unwrap();
            out.data
                .iter()
                .zip(&cot_for_q.data)
                .map(|(&o, &c)| o * c)
                .sum()
        },
        &q,
        &bar_q,
        1e-5,
        1e-6,
    )
    .expect("Rectangular attention bar_Q gradient mismatch");
    assert!(rep_q.passed, "Rectangular bar_Q must pass < 1e-6 (actual: {:e})", rep_q.max_rel_error);

    // 2. Verify rectangular bar_K against central finite differences
    let q_for_k = q.clone();
    let v_for_k = v.clone();
    let cot_for_k = cotangent.clone();
    let rep_k = FiniteDifferenceVerifier::verify_tensor_function(
        |k_t| {
            let out = DenseTensor::<f64>::scaled_dot_product_attention(&q_for_k, k_t, &v_for_k, scale)
                .unwrap();
            out.data
                .iter()
                .zip(&cot_for_k.data)
                .map(|(&o, &c)| o * c)
                .sum()
        },
        &k,
        &bar_k,
        1e-5,
        1e-6,
    )
    .expect("Rectangular attention bar_K gradient mismatch");
    assert!(rep_k.passed, "Rectangular bar_K must pass < 1e-6 (actual: {:e})", rep_k.max_rel_error);

    // 3. Verify rectangular bar_V against central finite differences
    let q_for_v = q.clone();
    let k_for_v = k.clone();
    let cot_for_v = cotangent.clone();
    let rep_v = FiniteDifferenceVerifier::verify_tensor_function(
        |v_t| {
            let out = DenseTensor::<f64>::scaled_dot_product_attention(&q_for_v, &k_for_v, v_t, scale)
                .unwrap();
            out.data
                .iter()
                .zip(&cot_for_v.data)
                .map(|(&o, &c)| o * c)
                .sum()
        },
        &v,
        &bar_v,
        1e-5,
        1e-6,
    )
    .expect("Rectangular attention bar_V gradient mismatch");
    assert!(rep_v.passed, "Rectangular bar_V must pass < 1e-6 (actual: {:e})", rep_v.max_rel_error);
}

#[test]
fn test_adversarial_autodiff_softmax_jacobian_row_sum_zero() {
    // For any softmax output s, the Jacobian is J_ij = s_i (delta_ij - s_j).
    // The sum over j of J_ij is s_i (1 - sum_j s_j) = s_i (1 - 1) = 0.
    // Therefore, if cotangent is all 1s, the VJP gradient must be identically 0!
    let x = DenseTensor::<f64>::from_vec(
        vec![2, 3],
        vec![1.0, 2.5, -0.5, -1.2, 0.0, 3.4],
    )
    .unwrap();
    let s = x.softmax(1).unwrap();
    let ones_cotangent = DenseTensor::<f64>::from_vec(vec![2, 3], vec![1.0; 6]).unwrap();

    let bar_x = vjp_softmax_last_dim(&s, &ones_cotangent).unwrap();
    for &val in &bar_x.data {
        assert!(
            val.abs() < 1e-12,
            "Softmax gradient with uniform cotangent must be 0 (got {val})"
        );
    }
}

// =========================================================================
// 4. BOUNDARY ERROR CONDITIONS & AST GENERATION TESTS
// =========================================================================

#[test]
fn test_adversarial_dim_expr_eval_div_by_zero_and_overflow() {
    let mut env = std::collections::BTreeMap::new();
    env.insert("A".to_string(), 10);

    // Division by zero
    let div_zero = DimExpr::div(DimExpr::sym("A"), DimExpr::lit(0));
    assert_eq!(div_zero.eval(&env), Err(ShapeError::DivisionByZero));

    // Modulo by zero
    let mod_zero = DimExpr::rem(DimExpr::sym("A"), DimExpr::lit(0));
    assert_eq!(mod_zero.eval(&env), Err(ShapeError::DivisionByZero));

    // Arithmetic overflow in Add
    let add_overflow = DimExpr::add(DimExpr::lit(u64::MAX), DimExpr::lit(1));
    assert_eq!(add_overflow.eval(&env), Err(ShapeError::ArithmeticOverflow));

    // Arithmetic overflow in Mul
    let mul_overflow = DimExpr::mul(DimExpr::lit(u64::MAX), DimExpr::lit(2));
    assert_eq!(mul_overflow.eval(&env), Err(ShapeError::ArithmeticOverflow));

    // Unbound symbol
    let unbound = DimExpr::sym("UNKNOWN_VAR");
    assert_eq!(unbound.eval(&env), Err(ShapeError::UnboundSymbol("UNKNOWN_VAR".to_string())));
}

#[test]
fn test_adversarial_dense_broadcast_add_cases() {
    // 1. Rank 1 [3] broadcast into Rank 2 [2, 3]
    let t1 = DenseTensor::<f32>::from_vec(vec![3], vec![1.0, 2.0, 3.0]).unwrap();
    let t2 = DenseTensor::<f32>::from_vec(vec![2, 3], vec![10.0, 20.0, 30.0, 40.0, 50.0, 60.0]).unwrap();
    let res = t2.add(&t1).expect("Broadcast [2, 3] + [3] must succeed");
    assert_eq!(res.shape, vec![2, 3]);
    assert_eq!(res.data, vec![11.0, 22.0, 33.0, 41.0, 52.0, 63.0]);

    // 2. Rank 2 [1, 3] broadcast with [2, 1] -> [2, 3]
    let row = DenseTensor::<f32>::from_vec(vec![1, 3], vec![1.0, 2.0, 3.0]).unwrap();
    let col = DenseTensor::<f32>::from_vec(vec![2, 1], vec![10.0, 20.0]).unwrap();
    let res2 = row.add(&col).expect("Broadcast [1, 3] + [2, 1] must succeed");
    assert_eq!(res2.shape, vec![2, 3]);
    assert_eq!(res2.data, vec![11.0, 12.0, 13.0, 21.0, 22.0, 23.0]);

    // 3. Incompatible broadcast [2, 3] and [2, 4]
    let bad = DenseTensor::<f32>::zeros(vec![2, 4]);
    let err = t2.add(&bad);
    assert!(matches!(err, Err(EvalError::BroadcastIncompatible { .. })));
}

#[test]
fn test_adversarial_dense_error_conditions() {
    // 1. from_vec length mismatch
    let err1 = DenseTensor::<f32>::from_vec(vec![2, 3], vec![1.0, 2.0]);
    assert!(matches!(err1, Err(EvalError::DataLengthMismatch { expected: 6, got: 2 })));

    let t = DenseTensor::<f32>::zeros(vec![2, 3]);

    // 2. offset rank mismatch
    let err2 = t.offset(&[0]);
    assert!(matches!(err2, Err(EvalError::RankMismatch { expected: 2, got: 1 })));

    // 3. offset out of bounds
    let err3 = t.offset(&[0, 5]);
    assert!(matches!(err3, Err(EvalError::IndexOutOfBounds { .. })));

    // 4. transpose invalid permutation: wrong length
    let err4 = t.transpose(&[0]);
    assert!(matches!(err4, Err(EvalError::InvalidPermutation { .. })));

    // 5. transpose invalid permutation: duplicate index
    let err5 = t.transpose(&[0, 0]);
    assert!(matches!(err5, Err(EvalError::InvalidPermutation { .. })));

    // 6. transpose invalid permutation: index out of bounds
    let err6 = t.transpose(&[0, 2]);
    assert!(matches!(err6, Err(EvalError::InvalidPermutation { .. })));

    // 7. softmax invalid axis
    let err7 = t.softmax(2);
    assert!(matches!(err7, Err(EvalError::InvalidAxis { axis: 2, rank: 2 })));

    // 8. matmul unsupported ranks (1D)
    let t_1d = DenseTensor::<f32>::zeros(vec![3]);
    let err8 = t.matmul(&t_1d);
    assert!(matches!(err8, Err(EvalError::UnsupportedMatMulRanks { .. })));

    // 9. matmul inner dim mismatch
    let t_mismatch = DenseTensor::<f32>::zeros(vec![4, 5]);
    let err9 = t.matmul(&t_mismatch);
    assert!(matches!(err9, Err(EvalError::ShapeMismatch { .. })));
}

#[test]
fn test_adversarial_autodiff_source_to_source_ast_generation() {
    use axiom_codec::wire::ast::{WireExpr, WireFunc};

    // Construct a pure function: fn mul_add(x, y) = Ret(Add(Mul(x, y), x))
    let body = WireExpr::Ret(Box::new(WireExpr::Add(
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::FreeVar("x".to_string())),
            Box::new(WireExpr::FreeVar("y".to_string())),
        )),
        Box::new(WireExpr::FreeVar("x".to_string())),
    )));

    let func = WireFunc::new(
        "mul_add".to_string(),
        vec!["x".to_string(), "y".to_string()],
        "f64".to_string(),
        vec!["pure".to_string()],
        body,
    );

    // 1. ReverseModeAd
    let dual_rev = ReverseModeAd::differentiate(&func).expect("ReverseModeAd failed");
    assert_eq!(dual_rev.name, "mul_add");
    assert!(dual_rev.is_reverse_mode);
    assert_eq!(dual_rev.adjoint_func.name, "mul_add_pullback");
    assert_eq!(dual_rev.adjoint_func.params, vec!["x", "y", "d_out"]);
    assert_eq!(dual_rev.adjoint_func.effects, vec!["pure"]);

    // Verify Perceus DropReuse / Reuse token presence in adjoint body
    let adjoint_debug = format!("{:?}", dual_rev.adjoint_func.body);
    assert!(adjoint_debug.contains("DropReuse"), "Adjoint body must contain Perceus DropReuse");
    assert!(adjoint_debug.contains("Reuse"), "Adjoint body must contain Perceus Reuse");

    // 2. ForwardModeAd
    let dual_fwd = ForwardModeAd::differentiate(&func).expect("ForwardModeAd failed");
    assert_eq!(dual_fwd.name, "mul_add");
    assert!(!dual_fwd.is_reverse_mode);
    assert_eq!(dual_fwd.adjoint_func.name, "mul_add_forward_jvp");
    assert_eq!(dual_fwd.adjoint_func.params, vec!["x_val", "x_tan", "y_val", "y_tan"]);
}

#[test]
fn test_adversarial_autodiff_shape_mismatches() {
    let t_2d = DenseTensor::<f64>::zeros(vec![2, 2]);
    let t_3d = DenseTensor::<f64>::zeros(vec![1, 2, 2]);

    // Matmul 2D VJP requires rank 2
    let err_mm = vjp_matmul_2d(&t_3d, &t_2d, &t_2d);
    assert!(matches!(err_mm, Err(AdError::ShapeMismatch { .. })));

    // Softmax VJP requires matching shapes
    let t_mismatch = DenseTensor::<f64>::zeros(vec![2, 3]);
    let err_sm = vjp_softmax_last_dim(&t_2d, &t_mismatch);
    assert!(matches!(err_sm, Err(AdError::ShapeMismatch { .. })));

    // Attention VJP requires rank 3
    let err_att = vjp_scaled_dot_product_attention(&t_2d, &t_3d, &t_3d, 1.0, &t_3d);
    assert!(matches!(err_att, Err(AdError::ShapeMismatch { .. })));
}
