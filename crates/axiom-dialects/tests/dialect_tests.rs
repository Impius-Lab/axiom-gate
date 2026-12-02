#![forbid(unsafe_code)]

//! Milestone P3-W1A: Comprehensive Test Suite for the 4 Frontier Dialects
//! Covers:
//! - tensor.verified: DimExpr, ShapeVerifier (SMT), DenseTensor (MatMul, Softmax, Attention)
//! - autodiff: ReverseModeAd (VJP), ForwardModeAd (JVP), FiniteDifferenceVerifier
//! - resource: GasToken, ResourceTrap, VirtualTimeoutGuard, WallTimeoutGuard
//! - agent.prob: RngToken, NormalDist, UniformDist, BernoulliDist, MetropolisHastingsMcmc
//! - inet.parallel: InetGraph, ActivePairs, Lock-Free Parallel Wave Reducer, Strong Confluence
//! - hw.spatial: SpatialCircuit (II=1), Calyx Emitter, SystemVerilog Emitter, RtlSimulator

use axiom_dialects::*;
use std::collections::{BTreeMap, HashMap};

// =========================================================================
// 1. TENSOR DIALECT & SHAPE ALGEBRA TESTS
// =========================================================================

#[test]
fn test_dim_expr_algebra_and_simplification() {
    let zero = DimExpr::lit(0);
    let one = DimExpr::lit(1);
    let b = DimExpr::sym("B");
    let s = DimExpr::sym("S");

    // 0 + B -> B
    assert_eq!(DimExpr::add(zero.clone(), b.clone()).simplify(), b);
    // B + 0 -> B
    assert_eq!(DimExpr::add(b.clone(), zero.clone()).simplify(), b);
    // 1 * B -> B
    assert_eq!(DimExpr::mul(one.clone(), b.clone()).simplify(), b);
    // 0 * B -> 0
    assert_eq!(DimExpr::mul(zero, b.clone()).simplify(), DimExpr::lit(0));
    // B / 1 -> B
    assert_eq!(DimExpr::div(b.clone(), one).simplify(), b);

    // Constant evaluation: (2 + 3) * 4 = 20
    let expr = DimExpr::mul(
        DimExpr::add(DimExpr::lit(2), DimExpr::lit(3)),
        DimExpr::lit(4),
    );
    assert_eq!(expr.simplify(), DimExpr::lit(20));

    // Variable evaluation
    let mut env = BTreeMap::new();
    env.insert("B".to_string(), 8);
    env.insert("S".to_string(), 128);
    let b_times_s = DimExpr::mul(b, s);
    assert_eq!(b_times_s.eval(&env).unwrap(), 1024);
}

#[test]
fn test_verified_tensor_type_strides_and_volume() {
    let shape = vec![
        DimExpr::sym("B"),
        DimExpr::sym("S"),
        DimExpr::sym("D"),
    ];
    let ty = VerifiedTensorType::new(shape.clone(), ElemKind::F32);
    assert_eq!(ty.rank(), 3);

    let mut env = BTreeMap::new();
    env.insert("B".to_string(), 2);
    env.insert("S".to_string(), 4);
    env.insert("D".to_string(), 8);

    assert_eq!(ty.eval_volume(&env).unwrap(), 64);
    assert_eq!(ty.eval_shape(&env).unwrap(), vec![2, 4, 8]);
    // Contiguous row-major strides for [B, S, D] are [S * D, D, 1] -> [32, 8, 1]
    assert_eq!(ty.eval_strides(&env).unwrap(), vec![32, 8, 1]);
}

#[test]
fn test_smt_matmul_shape_verification_sound() {
    let mut verifier = match ShapeVerifier::new() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("Skipping Z3 test (solver unavailable): {e}");
            return;
        }
    };

    let lhs = VerifiedTensorType::new(
        vec![DimExpr::sym("B"), DimExpr::sym("M"), DimExpr::sym("K")],
        ElemKind::F32,
    );
    let rhs = VerifiedTensorType::new(
        vec![DimExpr::sym("B"), DimExpr::sym("K"), DimExpr::sym("N")],
        ElemKind::F32,
    );

    let kernel = TensorKernel {
        name: "batched_matmul_sound".to_string(),
        constraints: vec![
            DimConstraint::GtZero("B".to_string()),
            DimConstraint::GtZero("M".to_string()),
            DimConstraint::GtZero("K".to_string()),
            DimConstraint::GtZero("N".to_string()),
        ],
        operations: vec![TensorOp::MatMul { lhs, rhs }],
    };

    let report = verifier.verify_kernel(&kernel).expect("Shape verification failed");
    assert_eq!(report.discharged_obligations.len(), 2); // batch match and inner dim match
    let avg_per_obligation = report.elapsed_micros / report.discharged_obligations.len() as u64;
    assert!(avg_per_obligation < 10_000, "SLA exceeded: avg {} µs per obligation (total {} µs)", avg_per_obligation, report.elapsed_micros);
    assert_eq!(report.output_types[0].shape, vec![DimExpr::sym("B"), DimExpr::sym("M"), DimExpr::sym("N")]);
}

#[test]
fn test_smt_matmul_shape_mismatch_counterexample() {
    let mut verifier = match ShapeVerifier::new() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("Skipping Z3 test (solver unavailable): {e}");
            return;
        }
    };

    let lhs = VerifiedTensorType::new(
        vec![DimExpr::sym("B"), DimExpr::sym("M"), DimExpr::sym("K1")],
        ElemKind::F32,
    );
    let rhs = VerifiedTensorType::new(
        vec![DimExpr::sym("B"), DimExpr::sym("K2"), DimExpr::sym("N")],
        ElemKind::F32,
    );

    let kernel = TensorKernel {
        name: "batched_matmul_mismatch".to_string(),
        constraints: vec![
            DimConstraint::GtZero("B".to_string()),
            DimConstraint::GtZero("M".to_string()),
            DimConstraint::GtZero("K1".to_string()),
            DimConstraint::GtZero("K2".to_string()),
            DimConstraint::GtZero("N".to_string()),
        ],
        operations: vec![TensorOp::MatMul { lhs, rhs }],
    };

    let result = verifier.verify_kernel(&kernel);
    assert!(result.is_err(), "Expected shape mismatch, got success");
    if let Err(ShapeError::ShapeMismatch(sm)) = result {
        assert_eq!(sm.op_name, "MatMul");
        assert!(sm.obligation_desc.contains("inner dim"));
    } else {
        panic!("Unexpected error type: {result:?}");
    }
}

#[test]
fn test_smt_reshape_volume_conservation_qf_nia() {
    let mut verifier = match ShapeVerifier::new() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("Skipping Z3 test (solver unavailable): {e}");
            return;
        }
    };

    // [B * S, D] -> [B, S, D]
    let input = VerifiedTensorType::new(
        vec![
            DimExpr::mul(DimExpr::sym("B"), DimExpr::sym("S")),
            DimExpr::sym("D"),
        ],
        ElemKind::F32,
    );
    let target_shape = vec![
        DimExpr::sym("B"),
        DimExpr::sym("S"),
        DimExpr::sym("D"),
    ];

    let kernel = TensorKernel {
        name: "reshape_volume_conservation".to_string(),
        constraints: vec![
            DimConstraint::GtZero("B".to_string()),
            DimConstraint::GtZero("S".to_string()),
            DimConstraint::GtZero("D".to_string()),
        ],
        operations: vec![TensorOp::Reshape { input, target_shape }],
    };

    let report = verifier.verify_kernel(&kernel).expect("Reshape volume verification failed");
    assert_eq!(report.discharged_obligations[0].smt_logic, "QF_NIA");
}

#[test]
fn test_smt_broadcast_rule_discharged() {
    let mut verifier = match ShapeVerifier::new() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("Skipping Z3 test (solver unavailable): {e}");
            return;
        }
    };

    let lhs = VerifiedTensorType::new(
        vec![DimExpr::sym("B"), DimExpr::lit(1), DimExpr::sym("D")],
        ElemKind::F32,
    );
    let rhs = VerifiedTensorType::new(
        vec![DimExpr::sym("B"), DimExpr::sym("S"), DimExpr::sym("D")],
        ElemKind::F32,
    );

    let kernel = TensorKernel {
        name: "broadcast_sound".to_string(),
        constraints: vec![
            DimConstraint::GtZero("B".to_string()),
            DimConstraint::GtZero("S".to_string()),
            DimConstraint::GtZero("D".to_string()),
        ],
        operations: vec![TensorOp::Broadcast { lhs, rhs }],
    };

    let report = verifier.verify_kernel(&kernel).expect("Broadcast verification failed");
    assert_eq!(report.output_types[0].shape, vec![DimExpr::sym("B"), DimExpr::sym("S"), DimExpr::sym("D")]);
}

#[test]
fn test_dense_matmul_2d_and_3d() {
    // 2D: [2, 3] x [3, 2] -> [2, 2]
    // A = [[1, 2, 3], [4, 5, 6]]
    // B = [[7, 8], [9, 1], [2, 3]]
    // C00 = 1*7 + 2*9 + 3*2 = 7 + 18 + 6 = 31
    // C01 = 1*8 + 2*1 + 3*3 = 8 + 2 + 9 = 19
    // C10 = 4*7 + 5*9 + 6*2 = 28 + 45 + 12 = 85
    // C11 = 4*8 + 5*1 + 6*3 = 32 + 5 + 18 = 55
    let a = DenseTensor::from_vec(vec![2, 3], vec![1.0f32, 2.0, 3.0, 4.0, 5.0, 6.0]).unwrap();
    let b = DenseTensor::from_vec(vec![3, 2], vec![7.0f32, 8.0, 9.0, 1.0, 2.0, 3.0]).unwrap();
    let c = a.matmul(&b).unwrap();
    assert_eq!(c.shape, vec![2, 2]);
    assert_eq!(c.data, vec![31.0, 19.0, 85.0, 55.0]);

    // 3D Batched: [1, 2, 3] x [1, 3, 2] -> [1, 2, 2]
    let a3 = DenseTensor::from_vec(vec![1, 2, 3], vec![1.0f32, 2.0, 3.0, 4.0, 5.0, 6.0]).unwrap();
    let b3 = DenseTensor::from_vec(vec![1, 3, 2], vec![7.0f32, 8.0, 9.0, 1.0, 2.0, 3.0]).unwrap();
    let c3 = a3.matmul(&b3).unwrap();
    assert_eq!(c3.shape, vec![1, 2, 2]);
    assert_eq!(c3.data, vec![31.0, 19.0, 85.0, 55.0]);
}

#[test]
fn test_dense_transpose_3d() {
    // Permutation [0, 2, 1] on [1, 2, 3] -> [1, 3, 2]
    let tensor = DenseTensor::from_vec(vec![1, 2, 3], vec![1.0f32, 2.0, 3.0, 4.0, 5.0, 6.0]).unwrap();
    let t = tensor.transpose(&[0, 2, 1]).unwrap();
    assert_eq!(t.shape, vec![1, 3, 2]);
    // Matrix [[1, 2, 3], [4, 5, 6]] transposed is [[1, 4], [2, 5], [3, 6]]
    assert_eq!(t.data, vec![1.0, 4.0, 2.0, 5.0, 3.0, 6.0]);
}

#[test]
fn test_dense_softmax_numerical_stability() {
    // Extreme positive logits: [1000.0, 1005.0]
    // Without max subtraction, exp(1005.0) overflows to IEEE-754 +inf
    let extreme = DenseTensor::from_vec(vec![1, 2], vec![1000.0f32, 1005.0f32]).unwrap();
    let sm = extreme.softmax(1).unwrap();
    assert_eq!(sm.shape, vec![1, 2]);

    for val in &sm.data {
        assert!(val.is_finite(), "Softmax output must be finite, got: {val}");
        assert!(*val >= 0.0 && *val <= 1.0);
    }
    let sum: f32 = sm.data.iter().sum();
    assert!((sum - 1.0).abs() < 1e-6, "Softmax sum must be 1.0, got: {sum}");
}

#[test]
fn test_dense_scaled_dot_product_attention_e2e() {
    // B=1, S=2, D=2, scale=1.0
    let q = DenseTensor::from_vec(vec![1, 2, 2], vec![1.0f32, 0.0, 0.0, 1.0]).unwrap();
    let k = DenseTensor::from_vec(vec![1, 2, 2], vec![1.0f32, 0.0, 0.0, 1.0]).unwrap();
    let v = DenseTensor::from_vec(vec![1, 2, 2], vec![10.0f32, 20.0, 30.0, 40.0]).unwrap();

    let out = DenseTensor::<f32>::scaled_dot_product_attention(&q, &k, &v, 1.0f32).unwrap();
    assert_eq!(out.shape, vec![1, 2, 2]);
    for val in &out.data {
        assert!(val.is_finite());
    }
}

// =========================================================================
// 2. RESOURCE GOVERNANCE DIALECT TESTS
// =========================================================================

#[test]
fn test_gas_token_consumption_and_exhaustion() {
    let gas = GasToken::new(1000);
    assert_eq!(gas.remaining(), 1000);

    let gas = gas.consume(350).expect("Consumption should succeed");
    assert_eq!(gas.remaining(), 650);

    let trap = gas.consume(700);
    assert!(trap.is_err());
    match trap {
        Err(ResourceTrap::OutOfGas { requested, available }) => {
            assert_eq!(requested, 700);
            assert_eq!(available, 650);
        }
        _ => panic!("Expected OutOfGas trap, got {trap:?}"),
    }
}

#[test]
fn test_gas_token_split_and_merge() {
    let gas = GasToken::new(1000);
    let (child, parent) = gas.split(400).expect("Split should succeed");
    assert_eq!(child.remaining(), 400);
    assert_eq!(parent.remaining(), 600);

    // Child spends 150
    let child = child.consume(150).unwrap();
    assert_eq!(child.remaining(), 250);

    // Parent merges remaining child gas
    let parent = parent.merge(child);
    assert_eq!(parent.remaining(), 850); // Conservation law holds: 600 + 250 = 850
}

#[test]
fn test_virtual_timeout_guard() {
    let mut guard = VirtualTimeoutGuard::new(50);
    for _ in 0..50 {
        assert!(guard.tick().is_ok());
    }
    // 51st tick triggers Timeout
    assert!(guard.tick().is_err());
}

#[test]
fn test_wall_timeout_guard() {
    let result = WallTimeoutGuard::with_timeout(10, |_guard| {
        std::thread::sleep(std::time::Duration::from_millis(25));
        Ok(())
    });
    assert!(result.is_err());
}

// =========================================================================
// 3. PROBABILISTIC DIALECT TESTS
// =========================================================================

#[test]
fn test_rng_token_linearity_and_determinism() {
    let rng1 = RngToken::from_seed(0x12345678);
    let rng2 = RngToken::from_seed(0x12345678);

    let (val1, _) = rng1.next_u64();
    let (val2, _) = rng2.next_u64();
    assert_eq!(val1, val2, "Identical seeds must yield identical draws");
}

#[test]
fn test_normal_box_muller_distribution() {
    let normal = NormalDist::new(10.0, 2.5).unwrap();
    let mut rng = RngToken::from_seed(42);

    let mut sum = 0.0;
    let n = 20_000;
    for _ in 0..n {
        let (x, next_rng) = normal.sample(rng);
        rng = next_rng;
        sum += x;
    }

    let empirical_mean = sum / (n as f64);
    assert!((empirical_mean - 10.0).abs() < 0.1, "Empirical mean diverged: {empirical_mean}");
}

#[test]
fn test_box_muller_zero_clamp_safeguard() {
    let normal = NormalDist::new(0.0, 1.0).unwrap();
    let rng = RngToken::from_seed(0);
    let (sample, _) = normal.sample(rng);
    assert!(sample.is_finite(), "Box-Muller clamp must guarantee finite sample");
}

#[test]
fn test_uniform_and_bernoulli_distributions() {
    let uniform = UniformDist::new(5.0, 15.0).unwrap();
    let bernoulli = BernoulliDist::new(0.75).unwrap();
    let mut rng = RngToken::from_seed(123);

    for _ in 0..1000 {
        let (u, next_rng) = uniform.sample(rng);
        assert!((5.0..=15.0).contains(&u));
        let (_, next_rng2) = bernoulli.sample(next_rng);
        rng = next_rng2;
    }
}

#[test]
fn test_metropolis_hastings_mcmc_convergence() {
    let observations = vec![3.8, 4.1, 4.0, 3.9, 4.2];
    let gas = GasToken::new(300_000);
    let rng = RngToken::from_seed(999);

    let (mcmc_res, remaining_gas, _) = MetropolisHastingsMcmc::sample_normal_mean(
        &observations,
        0.0,
        10.0,
        1.0,
        0.2,
        1_000,
        gas,
        rng,
    )
    .unwrap();

    // Mean should converge near 4.0
    assert!(
        (mcmc_res.posterior_mean - 4.0).abs() < 0.3,
        "Posterior mean diverged: {}",
        mcmc_res.posterior_mean
    );
    // Certify invariant: remaining_gas <= initial gas
    assert!(remaining_gas.remaining() <= 300_000);
    assert_eq!(remaining_gas.remaining(), 300_000 - 1_000 * MetropolisHastingsMcmc::GAS_PER_ITERATION);
}

#[test]
fn test_mcmc_insufficient_gas_trap() {
    let observations = vec![1.0, 2.0];
    let gas = GasToken::new(500); // Only enough for 5 iterations
    let rng = RngToken::from_seed(1);

    let result = MetropolisHastingsMcmc::sample_normal_mean(
        &observations,
        0.0,
        1.0,
        1.0,
        0.1,
        100, // Requires 10,000 gas
        gas,
        rng,
    );

    assert!(result.is_err());
    assert!(matches!(result, Err(ProbError::ResourceExhausted(ResourceTrap::OutOfGas { .. }))));
}

// =========================================================================
// 4. AUTODIFF DIALECT TESTS
// =========================================================================

#[test]
fn test_finite_difference_scalar_polynomial() {
    // f(x) = 3x^3 - 2x^2 + 5x - 7
    // df/dx = 9x^2 - 4x + 5
    let f = |x: &[f64]| 3.0 * x[0].powi(3) - 2.0 * x[0].powi(2) + 5.0 * x[0] - 7.0;
    let x = [2.5];
    let analytical_grad = [9.0 * 2.5 * 2.5 - 4.0 * 2.5 + 5.0]; // 56.25 - 10 + 5 = 51.25

    let report = FiniteDifferenceVerifier::verify_scalar_function(
        f,
        &x,
        &analytical_grad,
        1e-5,
        1e-6,
    )
    .expect("Polynomial gradient verification failed");

    assert!(report.passed);
    assert!(report.max_rel_error < 1e-6);
}

#[test]
fn test_finite_difference_tensor_matmul() {
    // Projection: L = sum(X * Y) where X [2, 3] and Y [3, 2]
    // bar_X = Y^T, bar_Y = X^T
    let x = DenseTensor::from_vec(vec![2, 3], vec![1.0, 2.0, 3.0, 4.0, 5.0, 6.0]).unwrap();
    let y = DenseTensor::from_vec(vec![3, 2], vec![0.5, 1.5, -0.5, 2.0, 1.0, -1.0]).unwrap();
    let cotangent = DenseTensor::from_vec(vec![2, 2], vec![1.0, 1.0, 1.0, 1.0]).unwrap();

    let (bar_x, bar_y) = vjp_matmul_2d(&x, &y, &cotangent).unwrap();
    assert_eq!(bar_x.shape, vec![2, 3]);
    assert_eq!(bar_y.shape, vec![3, 2]);

    // Verify bar_X against central differences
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
    .expect("MatMul X gradient verification failed");
    assert!(report_x.passed);
}

#[test]
fn test_finite_difference_softmax_last_dim() {
    let x = DenseTensor::from_vec(vec![1, 3], vec![1.0f64, 2.0, 0.5]).unwrap();
    let s = x.softmax(1).unwrap();
    let cotangent = DenseTensor::from_vec(vec![1, 3], vec![1.0f64, 0.0, 0.0]).unwrap();

    let bar_x = vjp_softmax_last_dim(&s, &cotangent).unwrap();

    // Verify against numerical finite differences
    let report = FiniteDifferenceVerifier::verify_tensor_function(
        |in_t| {
            let sm = in_t.softmax(1).unwrap();
            sm.data[0] // Objective is first softmax output
        },
        &x,
        &bar_x,
        1e-5,
        1e-6,
    )
    .expect("Softmax VJP verification failed");
    assert!(report.passed);
}

#[test]
fn test_reverse_mode_attention_vjp() {
    let q = DenseTensor::from_vec(vec![1, 2, 2], vec![1.0f64, 0.5, -0.5, 1.0]).unwrap();
    let k = DenseTensor::from_vec(vec![1, 2, 2], vec![0.5f64, 1.0, 1.0, -0.5]).unwrap();
    let v = DenseTensor::from_vec(vec![1, 2, 2], vec![2.0f64, 1.0, 0.0, 3.0]).unwrap();
    let cotangent = DenseTensor::from_vec(vec![1, 2, 2], vec![1.0f64, 1.0, 1.0, 1.0]).unwrap();

    let (bar_q, bar_k, bar_v) = vjp_scaled_dot_product_attention(&q, &k, &v, 0.5, &cotangent).unwrap();
    assert_eq!(bar_q.shape, vec![1, 2, 2]);
    assert_eq!(bar_k.shape, vec![1, 2, 2]);
    assert_eq!(bar_v.shape, vec![1, 2, 2]);

    // Verify bar_V numerically
    let q_clone = q.clone();
    let k_clone = k.clone();
    let report_v = FiniteDifferenceVerifier::verify_tensor_function(
        |v_t| {
            let out = DenseTensor::<f64>::scaled_dot_product_attention(&q_clone, &k_clone, v_t, 0.5f64).unwrap();
            out.data.iter().sum()
        },
        &v,
        &bar_v,
        1e-5,
        1e-6,
    )
    .expect("Attention V gradient verification failed");
    assert!(report_v.passed);

    // Verify bar_Q numerically
    let k_clone_q = k.clone();
    let v_clone_q = v.clone();
    let report_q = FiniteDifferenceVerifier::verify_tensor_function(
        |q_t| {
            let out = DenseTensor::<f64>::scaled_dot_product_attention(q_t, &k_clone_q, &v_clone_q, 0.5f64).unwrap();
            out.data.iter().sum()
        },
        &q,
        &bar_q,
        1e-5,
        1e-6,
    )
    .expect("Attention Q gradient verification failed");
    assert!(report_q.passed);

    // Verify bar_K numerically
    let q_clone_k = q.clone();
    let v_clone_k = v.clone();
    let report_k = FiniteDifferenceVerifier::verify_tensor_function(
        |k_t| {
            let out = DenseTensor::<f64>::scaled_dot_product_attention(&q_clone_k, k_t, &v_clone_k, 0.5f64).unwrap();
            out.data.iter().sum()
        },
        &k,
        &bar_k,
        1e-5,
        1e-6,
    )
    .expect("Attention K gradient verification failed");
    assert!(report_k.passed);
}

#[test]
fn test_discontinuous_step_rejected() {
    // Step function at x = 0 is non-differentiable
    let step = |x: &[f64]| if x[0] >= 0.0 { 1.0 } else { 0.0 };
    let x = [0.0];
    let false_grad = [0.0];

    let result = FiniteDifferenceVerifier::verify_scalar_function(
        step,
        &x,
        &false_grad,
        1e-5,
        1e-6,
    );
    assert!(result.is_err(), "Discontinuity should be detected and rejected");
}

// =========================================================================
// 5. INTERACTION NETS DIALECT TESTS
// =========================================================================

#[test]
fn test_unique_principal_port_invariant() {
    let mut net = InetGraph::new(2);
    let cons = net.add_node(AgentKind::Cons);
    assert!(Port::principal(cons).is_principal());
    assert!(!Port::aux(cons, 0).is_principal());

    // Attempting to connect to invalid slot
    let err = net.connect_ports(Port { node: cons, slot: 99 }, Port::principal(cons));
    assert!(matches!(err, Err(InetError::PortOutOfBounds { .. })));
}

#[test]
fn test_annihilation_cons_cons() {
    let mut net = InetGraph::new(4);
    let c1 = net.add_node(AgentKind::Cons);
    let c2 = net.add_node(AgentKind::Cons);

    // Meet at principal ports
    net.connect_ports(Port::principal(c1), Port::principal(c2)).unwrap();
    net.connect_root(0, Port::aux(c1, 0)).unwrap();
    net.connect_root(1, Port::aux(c1, 1)).unwrap();
    net.connect_root(2, Port::aux(c2, 0)).unwrap();
    net.connect_root(3, Port::aux(c2, 1)).unwrap();

    let rep = net.reduce_parallel(1, 100).unwrap();
    assert_eq!(rep.total_rewrites, 1);
    assert_eq!(rep.final_node_count, 0); // Both Cons annihilated
}

#[test]
fn test_commutation_cons_fan_duplication() {
    let mut net = InetGraph::new(4);
    let cons = net.add_node(AgentKind::Cons);
    let fan = net.add_node(AgentKind::Fan { tag: 1 });

    net.connect_ports(Port::principal(cons), Port::principal(fan)).unwrap();
    net.connect_root(0, Port::aux(cons, 0)).unwrap();
    net.connect_root(1, Port::aux(cons, 1)).unwrap();
    net.connect_root(2, Port::aux(fan, 0)).unwrap();
    net.connect_root(3, Port::aux(fan, 1)).unwrap();

    let rep = net.reduce_parallel(1, 100).unwrap();
    assert_eq!(rep.total_rewrites, 1);
    assert_eq!(rep.final_node_count, 4); // 2 Fans and 2 Cons created
}

#[test]
fn test_peano_addition_eval_two_plus_three() {
    // 2 = Succ(Succ(Zero)), 3 = Succ(Succ(Succ(Zero)))
    let mut net = InetGraph::new(1);

    // Build 2
    let z2 = net.add_node(AgentKind::Zero);
    let s2_1 = net.add_node(AgentKind::Succ);
    let s2_2 = net.add_node(AgentKind::Succ);
    net.connect_ports(Port::principal(z2), Port::aux(s2_1, 0)).unwrap();
    net.connect_ports(Port::principal(s2_1), Port::aux(s2_2, 0)).unwrap();

    // Build 3
    let z3 = net.add_node(AgentKind::Zero);
    let s3_1 = net.add_node(AgentKind::Succ);
    let s3_2 = net.add_node(AgentKind::Succ);
    let s3_3 = net.add_node(AgentKind::Succ);
    net.connect_ports(Port::principal(z3), Port::aux(s3_1, 0)).unwrap();
    net.connect_ports(Port::principal(s3_1), Port::aux(s3_2, 0)).unwrap();
    net.connect_ports(Port::principal(s3_2), Port::aux(s3_3, 0)).unwrap();

    // Add node
    let add = net.add_node(AgentKind::Add);
    net.connect_ports(Port::principal(add), Port::principal(s2_2)).unwrap();
    net.connect_ports(Port::aux(add, 0), Port::principal(s3_3)).unwrap();
    net.connect_root(0, Port::aux(add, 1)).unwrap(); // Output wire

    let rep = net.reduce_parallel(1, 100).unwrap();
    assert_eq!(rep.total_rewrites, 3); // 2 step rewrites + 1 zero base rewrite

    // Result must be 5: 5 Succ nodes + 1 Zero node = 6 nodes
    assert_eq!(rep.final_node_count, 6);
}

#[test]
fn test_strong_confluence_across_1_to_64_threads() {
    // Build a net with multiple independent active pairs
    let build_net = || -> InetGraph {
        let mut net = InetGraph::new(8);
        for i in 0..4 {
            let c1 = net.add_node(AgentKind::Cons);
            let c2 = net.add_node(AgentKind::Cons);
            net.connect_ports(Port::principal(c1), Port::principal(c2)).unwrap();
            net.connect_root(i * 2, Port::aux(c1, 0)).unwrap();
            net.connect_root(i * 2 + 1, Port::aux(c2, 0)).unwrap();
        }
        net
    };

    let mut net_seq = build_net();
    let rep_seq = net_seq.reduce_parallel(1, 1000).unwrap();

    for threads in [2, 4, 8, 16, 32, 64] {
        let mut net_par = build_net();
        let rep_par = net_par.reduce_parallel(threads, 1000).unwrap();
        assert_eq!(
            rep_seq.normal_form_digest, rep_par.normal_form_digest,
            "Confluence divergence at thread count {threads}"
        );
    }
}

// =========================================================================
// 6. HARDWARE SPATIAL DIALECT TESTS
// =========================================================================

#[test]
fn test_circuit_validation_multiple_writers_rejection() {
    let circuit = SpatialCircuit {
        name: "invalid_multi_writer".to_string(),
        ports: vec![
            HwPort { name: "clk".into(), direction: PortDirection::In, ty: HwType::Clock },
            HwPort { name: "rst".into(), direction: PortDirection::In, ty: HwType::Reset },
        ],
        registers: vec![
            HwReg {
                name: "reg_a".into(),
                ty: HwType::Bits(32),
                reset_val: 0,
                clk_port: "clk".into(),
                rst_port: "rst".into(),
                next_d: Signal::Const(1, HwType::Bits(32)),
            },
        ],
        alus: vec![],
        stages: vec![
            PipelineStage {
                stage_idx: 0,
                name: "s0".into(),
                operations: vec![
                    StageOp::WriteReg { reg_name: "reg_a".into(), src: Signal::Const(1, HwType::Bits(32)) },
                    StageOp::WriteReg { reg_name: "reg_a".into(), src: Signal::Const(2, HwType::Bits(32)) },
                ],
            },
        ],
    };

    assert!(circuit.validate().is_err());
    assert!(matches!(circuit.validate(), Err(HwError::MultipleWriters(_))));
}

#[test]
fn test_circuit_validation_combinational_loop_rejection() {
    let circuit = SpatialCircuit {
        name: "comb_loop".to_string(),
        ports: vec![],
        registers: vec![],
        alus: vec![
            HwAlu {
                name: "alu_0".into(),
                op: AluOp::Add,
                inputs: vec![Signal::AluOut("alu_1".into()), Signal::Const(1, HwType::Bits(32))],
                out_ty: HwType::Bits(32),
            },
            HwAlu {
                name: "alu_1".into(),
                op: AluOp::Add,
                inputs: vec![Signal::AluOut("alu_0".into()), Signal::Const(1, HwType::Bits(32))],
                out_ty: HwType::Bits(32),
            },
        ],
        stages: vec![],
    };

    assert!(circuit.validate().is_err());
    assert!(matches!(circuit.validate(), Err(HwError::CombinationalLoop(_))));
}

#[test]
fn test_calyx_futil_emitter_syntax() {
    let circuit = SpatialCircuit {
        name: "simple_adder".to_string(),
        ports: vec![
            HwPort { name: "clk".into(), direction: PortDirection::In, ty: HwType::Clock },
            HwPort { name: "rst".into(), direction: PortDirection::In, ty: HwType::Reset },
            HwPort { name: "in_a".into(), direction: PortDirection::In, ty: HwType::Bits(32) },
            HwPort { name: "out_z".into(), direction: PortDirection::Out, ty: HwType::Bits(32) },
        ],
        registers: vec![
            HwReg {
                name: "r0".into(),
                ty: HwType::Bits(32),
                reset_val: 0,
                clk_port: "clk".into(),
                rst_port: "rst".into(),
                next_d: Signal::Port("in_a".into()),
            },
        ],
        alus: vec![],
        stages: vec![
            PipelineStage {
                stage_idx: 0,
                name: "stage_0".into(),
                operations: vec![
                    StageOp::WriteReg { reg_name: "r0".into(), src: Signal::Port("in_a".into()) },
                    StageOp::WritePort { port_name: "out_z".into(), src: Signal::RegOut("r0".into()) },
                ],
            },
        ],
    };

    let calyx = circuit.emit_calyx().unwrap();
    assert!(calyx.contains("import \"primitives/core.futil\";"));
    assert!(calyx.contains("component simple_adder("));
    assert!(calyx.contains("r0 = std_reg(32);"));
    assert!(calyx.contains("group stage_0"));
}

#[test]
fn test_systemverilog_emitter_syntax() {
    let circuit = SpatialCircuit {
        name: "mac_unit".to_string(),
        ports: vec![
            HwPort { name: "clk".into(), direction: PortDirection::In, ty: HwType::Clock },
            HwPort { name: "rst".into(), direction: PortDirection::In, ty: HwType::Reset },
            HwPort { name: "a".into(), direction: PortDirection::In, ty: HwType::SignedBits(32) },
            HwPort { name: "b".into(), direction: PortDirection::In, ty: HwType::SignedBits(32) },
            HwPort { name: "out_acc".into(), direction: PortDirection::Out, ty: HwType::SignedBits(32) },
        ],
        registers: vec![
            HwReg {
                name: "acc_reg".into(),
                ty: HwType::SignedBits(32),
                reset_val: 0,
                clk_port: "clk".into(),
                rst_port: "rst".into(),
                next_d: Signal::AluOut("add_0".into()),
            },
        ],
        alus: vec![
            HwAlu {
                name: "mul_0".into(),
                op: AluOp::Mul,
                inputs: vec![Signal::Port("a".into()), Signal::Port("b".into())],
                out_ty: HwType::SignedBits(32),
            },
            HwAlu {
                name: "add_0".into(),
                op: AluOp::Add,
                inputs: vec![Signal::RegOut("acc_reg".into()), Signal::AluOut("mul_0".into())],
                out_ty: HwType::SignedBits(32),
            },
        ],
        stages: vec![
            PipelineStage {
                stage_idx: 0,
                name: "s0".into(),
                operations: vec![
                    StageOp::ComputeAlu("mul_0".into()),
                    StageOp::ComputeAlu("add_0".into()),
                    StageOp::WriteReg { reg_name: "acc_reg".into(), src: Signal::AluOut("add_0".into()) },
                    StageOp::WritePort { port_name: "out_acc".into(), src: Signal::RegOut("acc_reg".into()) },
                ],
            },
        ],
    };

    let sv = circuit.emit_systemverilog().unwrap();
    assert!(sv.contains("module mac_unit ("));
    assert!(sv.contains("logic signed [31:0] acc_reg;"));
    assert!(sv.contains("assign mul_0_out = a * b;"));
    assert!(sv.contains("always_ff @(posedge clk) begin"));
}

#[test]
fn test_rtl_simulator_latency_and_ii1_streaming() {
    // 2-Stage Pipelined MAC:
    // Stage 0: mult_reg <= a * b
    // Stage 1: acc_reg <= acc_reg + mult_reg
    let circuit = SpatialCircuit {
        name: "pipelined_mac".to_string(),
        ports: vec![
            HwPort { name: "clk".into(), direction: PortDirection::In, ty: HwType::Clock },
            HwPort { name: "rst".into(), direction: PortDirection::In, ty: HwType::Reset },
            HwPort { name: "a".into(), direction: PortDirection::In, ty: HwType::SignedBits(32) },
            HwPort { name: "b".into(), direction: PortDirection::In, ty: HwType::SignedBits(32) },
            HwPort { name: "acc_out".into(), direction: PortDirection::Out, ty: HwType::SignedBits(32) },
        ],
        registers: vec![
            HwReg {
                name: "mult_reg".into(),
                ty: HwType::SignedBits(32),
                reset_val: 0,
                clk_port: "clk".into(),
                rst_port: "rst".into(),
                next_d: Signal::AluOut("mul_0".into()),
            },
            HwReg {
                name: "acc_reg".into(),
                ty: HwType::SignedBits(32),
                reset_val: 0,
                clk_port: "clk".into(),
                rst_port: "rst".into(),
                next_d: Signal::AluOut("add_0".into()),
            },
        ],
        alus: vec![
            HwAlu {
                name: "mul_0".into(),
                op: AluOp::Mul,
                inputs: vec![Signal::Port("a".into()), Signal::Port("b".into())],
                out_ty: HwType::SignedBits(32),
            },
            HwAlu {
                name: "add_0".into(),
                op: AluOp::Add,
                inputs: vec![Signal::RegOut("acc_reg".into()), Signal::RegOut("mult_reg".into())],
                out_ty: HwType::SignedBits(32),
            },
        ],
        stages: vec![
            PipelineStage {
                stage_idx: 0,
                name: "stage_0".into(),
                operations: vec![
                    StageOp::ComputeAlu("mul_0".into()),
                    StageOp::WriteReg { reg_name: "mult_reg".into(), src: Signal::AluOut("mul_0".into()) },
                ],
            },
            PipelineStage {
                stage_idx: 1,
                name: "stage_1".into(),
                operations: vec![
                    StageOp::ComputeAlu("add_0".into()),
                    StageOp::WriteReg { reg_name: "acc_reg".into(), src: Signal::AluOut("add_0".into()) },
                    StageOp::WritePort { port_name: "acc_out".into(), src: Signal::RegOut("acc_reg".into()) },
                ],
            },
        ],
    };

    let mut sim = RtlSimulator::new(circuit).unwrap();

    // Cycle 0: Feed a=2, b=3. mult_reg will latch 6 on cycle 1 edge.
    let mut inputs = HashMap::new();
    inputs.insert("rst".to_string(), 0);
    inputs.insert("a".to_string(), 2);
    inputs.insert("b".to_string(), 3);
    sim.step(&inputs).unwrap();
    assert_eq!(sim.get_reg("mult_reg"), Some(6));
    assert_eq!(sim.get_reg("acc_reg"), Some(0));

    // Cycle 1: Feed a=4, b=5. mult_reg will latch 20, acc_reg will latch 6.
    inputs.insert("a".to_string(), 4);
    inputs.insert("b".to_string(), 5);
    sim.step(&inputs).unwrap();
    assert_eq!(sim.get_reg("mult_reg"), Some(20));
    assert_eq!(sim.get_reg("acc_reg"), Some(6));

    // Cycle 2: Flush with a=0, b=0. acc_reg will latch 6 + 20 = 26.
    inputs.insert("a".to_string(), 0);
    inputs.insert("b".to_string(), 0);
    let out = sim.step(&inputs).unwrap();
    assert_eq!(sim.get_reg("acc_reg"), Some(26));
    assert_eq!(out.get("acc_out"), Some(&26));
}

#[test]
fn test_rtl_simulator_synchronous_reset_determinism() {
    let circuit = SpatialCircuit {
        name: "reset_test".to_string(),
        ports: vec![
            HwPort { name: "clk".into(), direction: PortDirection::In, ty: HwType::Clock },
            HwPort { name: "rst".into(), direction: PortDirection::In, ty: HwType::Reset },
            HwPort { name: "in_val".into(), direction: PortDirection::In, ty: HwType::Bits(32) },
        ],
        registers: vec![
            HwReg {
                name: "reg_0".into(),
                ty: HwType::Bits(32),
                reset_val: 0,
                clk_port: "clk".into(),
                rst_port: "rst".into(),
                next_d: Signal::Port("in_val".into()),
            },
        ],
        alus: vec![],
        stages: vec![
            PipelineStage {
                stage_idx: 0,
                name: "s0".into(),
                operations: vec![
                    StageOp::WriteReg { reg_name: "reg_0".into(), src: Signal::Port("in_val".into()) },
                ],
            },
        ],
    };

    let mut sim = RtlSimulator::new(circuit).unwrap();

    let mut inputs = HashMap::new();
    inputs.insert("rst".to_string(), 0);
    inputs.insert("in_val".to_string(), 42);
    sim.step(&inputs).unwrap();
    assert_eq!(sim.get_reg("reg_0"), Some(42));

    // Assert rst = 1
    inputs.insert("rst".to_string(), 1);
    inputs.insert("in_val".to_string(), 99);
    sim.step(&inputs).unwrap();
    assert_eq!(sim.get_reg("reg_0"), Some(0)); // Reset overrides input!
}

#[test]
fn test_rtl_simulator_numerical_mac_equivalence() {
    let circuit = SpatialCircuit {
        name: "mac_accum".to_string(),
        ports: vec![
            HwPort { name: "clk".into(), direction: PortDirection::In, ty: HwType::Clock },
            HwPort { name: "rst".into(), direction: PortDirection::In, ty: HwType::Reset },
            HwPort { name: "a".into(), direction: PortDirection::In, ty: HwType::SignedBits(32) },
            HwPort { name: "b".into(), direction: PortDirection::In, ty: HwType::SignedBits(32) },
            HwPort { name: "acc_out".into(), direction: PortDirection::Out, ty: HwType::SignedBits(32) },
        ],
        registers: vec![
            HwReg {
                name: "acc".into(),
                ty: HwType::SignedBits(32),
                reset_val: 0,
                clk_port: "clk".into(),
                rst_port: "rst".into(),
                next_d: Signal::AluOut("add_0".into()),
            },
        ],
        alus: vec![
            HwAlu {
                name: "mul_0".into(),
                op: AluOp::Mul,
                inputs: vec![Signal::Port("a".into()), Signal::Port("b".into())],
                out_ty: HwType::SignedBits(32),
            },
            HwAlu {
                name: "add_0".into(),
                op: AluOp::Add,
                inputs: vec![Signal::RegOut("acc".into()), Signal::AluOut("mul_0".into())],
                out_ty: HwType::SignedBits(32),
            },
        ],
        stages: vec![
            PipelineStage {
                stage_idx: 0,
                name: "s0".into(),
                operations: vec![
                    StageOp::ComputeAlu("mul_0".into()),
                    StageOp::ComputeAlu("add_0".into()),
                    StageOp::WriteReg { reg_name: "acc".into(), src: Signal::AluOut("add_0".into()) },
                    StageOp::WritePort { port_name: "acc_out".into(), src: Signal::RegOut("acc".into()) },
                ],
            },
        ],
    };

    let mut sim = RtlSimulator::new(circuit).unwrap();

    let mut golden_sum: i64 = 0;
    let mut inputs = HashMap::new();
    inputs.insert("rst".to_string(), 0);

    for i in 1..=10 {
        let a = i as i64;
        let b = (i * 2) as i64;
        golden_sum += a * b;

        inputs.insert("a".to_string(), a);
        inputs.insert("b".to_string(), b);
        sim.step(&inputs).unwrap();
    }

    assert_eq!(sim.get_reg("acc"), Some(golden_sum));
}

// =========================================================================
// 8. AST SOURCE-TO-SOURCE AUTODIFF TESTS
// =========================================================================

#[test]
fn test_ast_reverse_mode_ad_polynomial() {
    use axiom_codec::wire::ast::{WireExpr, WireFunc};
    use axiom_dialects::autodiff::{eval_scalar_wire_expr, ReverseModeAd};
    use std::collections::BTreeMap;

    // Polynomial: P(x) = x^2 + x = Ret(Add(Mul(x, x), x))
    let body = WireExpr::Ret(Box::new(WireExpr::Add(
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::FreeVar("x".to_string())),
            Box::new(WireExpr::FreeVar("x".to_string())),
        )),
        Box::new(WireExpr::FreeVar("x".to_string())),
    )));

    let func = WireFunc::new(
        "poly".to_string(),
        vec!["x".to_string()],
        "f64".to_string(),
        vec!["pure".to_string()],
        body,
    );

    let dual_rev = ReverseModeAd::differentiate(&func).expect("ReverseModeAd failed");
    assert_eq!(dual_rev.name, "poly");
    assert!(dual_rev.is_reverse_mode);
    assert_eq!(dual_rev.adjoint_func.name, "poly_pullback");
    assert_eq!(dual_rev.adjoint_func.params, vec!["x", "d_out"]);
    assert_eq!(dual_rev.adjoint_func.effects, vec!["pure"]);

    // Evaluate pullback at x = 2.0, d_out = 1.0: P'(x) = 2x + 1 => P'(2) = 5.0
    let mut env = BTreeMap::new();
    env.insert("x".to_string(), 2.0);
    env.insert("d_out".to_string(), 1.0);

    let grad_at_2 = eval_scalar_wire_expr(&dual_rev.adjoint_func.body, &env)
        .expect("Evaluation of adjoint body at x=2 failed");
    assert_eq!(grad_at_2, 5.0, "Expected P'(2) = 5.0, got: {grad_at_2}");

    // Evaluate pullback at x = 3.0, d_out = 1.0: P'(3) = 2(3) + 1 = 7.0
    env.insert("x".to_string(), 3.0);
    let grad_at_3 = eval_scalar_wire_expr(&dual_rev.adjoint_func.body, &env)
        .expect("Evaluation of adjoint body at x=3 failed");
    assert_eq!(grad_at_3, 7.0, "Expected P'(3) = 7.0, got: {grad_at_3}");
}

#[test]
fn test_ast_forward_mode_ad_polynomial() {
    use axiom_codec::wire::ast::{WireExpr, WireFunc};
    use axiom_dialects::autodiff::{eval_dual_wire_expr, ForwardModeAd};
    use std::collections::BTreeMap;

    // Polynomial: P(x) = x^2 + x = Ret(Add(Mul(x, x), x))
    let body = WireExpr::Ret(Box::new(WireExpr::Add(
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::FreeVar("x".to_string())),
            Box::new(WireExpr::FreeVar("x".to_string())),
        )),
        Box::new(WireExpr::FreeVar("x".to_string())),
    )));

    let func = WireFunc::new(
        "poly".to_string(),
        vec!["x".to_string()],
        "f64".to_string(),
        vec!["pure".to_string()],
        body,
    );

    let dual_fwd = ForwardModeAd::differentiate(&func).expect("ForwardModeAd failed");
    assert_eq!(dual_fwd.name, "poly");
    assert!(!dual_fwd.is_reverse_mode);
    assert_eq!(dual_fwd.adjoint_func.name, "poly_forward_jvp");
    assert_eq!(dual_fwd.adjoint_func.params, vec!["x_val", "x_tan"]);

    // Evaluate at x_val = 2.0, x_tan = 1.0: primal = 2^2 + 2 = 6.0, tangent = 2(2) + 1 = 5.0
    let mut env = BTreeMap::new();
    env.insert("x_val".to_string(), 2.0);
    env.insert("x_tan".to_string(), 1.0);

    let (primal_2, tan_2) = eval_dual_wire_expr(&dual_fwd.adjoint_func.body, &env)
        .expect("Dual evaluation at x=2 failed");
    assert_eq!(primal_2, 6.0, "Expected primal = 6.0, got {primal_2}");
    assert_eq!(tan_2, 5.0, "Expected tangent = 5.0, got {tan_2}");

    // Evaluate at x_val = 3.0, x_tan = 1.0: primal = 3^2 + 3 = 12.0, tangent = 2(3) + 1 = 7.0
    env.insert("x_val".to_string(), 3.0);
    let (primal_3, tan_3) = eval_dual_wire_expr(&dual_fwd.adjoint_func.body, &env)
        .expect("Dual evaluation at x=3 failed");
    assert_eq!(primal_3, 12.0, "Expected primal = 12.0, got {primal_3}");
    assert_eq!(tan_3, 7.0, "Expected tangent = 7.0, got {tan_3}");
}

#[test]
fn test_ast_reverse_mode_ad_perceus_reuse_structure() {
    use axiom_codec::wire::ast::{WireExpr, WireFunc};
    use axiom_dialects::autodiff::ReverseModeAd;

    // Polynomial: P(x) = x^2 + x = Ret(Add(Mul(x, x), x))
    let body = WireExpr::Ret(Box::new(WireExpr::Add(
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::FreeVar("x".to_string())),
            Box::new(WireExpr::FreeVar("x".to_string())),
        )),
        Box::new(WireExpr::FreeVar("x".to_string())),
    )));

    let func = WireFunc::new(
        "poly".to_string(),
        vec!["x".to_string()],
        "f64".to_string(),
        vec!["pure".to_string()],
        body,
    );

    let dual_rev = ReverseModeAd::differentiate(&func).expect("ReverseModeAd failed");

    // 1. Verify root is Ret and contains NO nested Ret statements
    let inner = match &dual_rev.adjoint_func.body {
        WireExpr::Ret(inner) => inner.as_ref(),
        other => panic!("Expected top-level WireExpr::Ret, got: {other:?}"),
    };

    fn assert_no_nested_ret(e: &WireExpr) {
        match e {
            WireExpr::Ret(_) => panic!("Nested WireExpr::Ret detected in adjoint body: {e:?}"),
            WireExpr::Add(l, r) | WireExpr::Sub(l, r) | WireExpr::Mul(l, r) => {
                assert_no_nested_ret(l);
                assert_no_nested_ret(r);
            }
            WireExpr::Let(b, e2) => {
                assert_no_nested_ret(b);
                assert_no_nested_ret(e2);
            }
            WireExpr::Reuse(_, _, args) => {
                for a in args {
                    assert_no_nested_ret(a);
                }
            }
            _ => {}
        }
    }
    assert_no_nested_ret(inner);

    // 2. Verify Perceus reuse tokens: each DropReuse(tok) is paired with Reuse(tok, tag, args)
    fn collect_reuse_pairs(e: &WireExpr, drop_tokens: &mut Vec<u32>, reuse_tokens: &mut Vec<(u32, String)>) {
        match e {
            WireExpr::DropReuse(tok) => drop_tokens.push(*tok),
            WireExpr::Reuse(tok, tag, args) => {
                reuse_tokens.push((*tok, tag.clone()));
                for a in args {
                    collect_reuse_pairs(a, drop_tokens, reuse_tokens);
                }
            }
            WireExpr::Let(b, body) => {
                collect_reuse_pairs(b, drop_tokens, reuse_tokens);
                collect_reuse_pairs(body, drop_tokens, reuse_tokens);
            }
            WireExpr::Add(l, r) | WireExpr::Sub(l, r) | WireExpr::Mul(l, r) => {
                collect_reuse_pairs(l, drop_tokens, reuse_tokens);
                collect_reuse_pairs(r, drop_tokens, reuse_tokens);
            }
            _ => {}
        }
    }

    let mut drops = Vec::new();
    let mut reuses = Vec::new();
    collect_reuse_pairs(inner, &mut drops, &mut reuses);

    assert_eq!(
        drops,
        vec![0, 0],
        "Perceus drop_reuse tokens must reference valid in-bounds de Bruijn index 0"
    );
    assert_eq!(reuses.len(), 2);
    assert_eq!(reuses[0].0, 1);
    assert_eq!(reuses[0].1, "CotangentAdd");
    assert_eq!(reuses[1].0, 1);
    assert_eq!(reuses[1].1, "CotangentMul");
}

#[test]
fn test_autodiff_source_to_source_reverse_mode_eval() {
    use axiom_codec::wire::ast::{WireExpr, WireFunc};
    use axiom_dialects::autodiff::{eval_scalar_wire_expr, ReverseModeAd};
    use std::collections::BTreeMap;

    // f(x) = Ret(Add(Mul(x, ConstF64(4.0)), x))
    // df/dx = 4.0 + 1.0 = 5.0
    let four_bits = 4.0f64.to_bits();
    let body = WireExpr::Ret(Box::new(WireExpr::Add(
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::FreeVar("x".to_string())),
            Box::new(WireExpr::ConstF64(four_bits)),
        )),
        Box::new(WireExpr::FreeVar("x".to_string())),
    )));

    let func = WireFunc::new(
        "mul_add".to_string(),
        vec!["x".to_string()],
        "f64".to_string(),
        vec!["pure".to_string()],
        body,
    );

    let dual_rev = ReverseModeAd::differentiate(&func).expect("ReverseModeAd failed");
    assert_eq!(dual_rev.name, "mul_add");
    assert!(dual_rev.is_reverse_mode);
    assert_eq!(dual_rev.adjoint_func.name, "mul_add_pullback");
    assert_eq!(dual_rev.adjoint_func.params, vec!["x", "d_out"]);
    assert_eq!(dual_rev.adjoint_func.effects, vec!["pure"]);

    // Evaluate pullback at x = 3.0, d_out = 1.0: df/dx = 4.0 + 1.0 = 5.0
    let mut env = BTreeMap::new();
    env.insert("x".to_string(), 3.0);
    env.insert("d_out".to_string(), 1.0);

    let val = eval_scalar_wire_expr(&dual_rev.adjoint_func.body, &env)
        .expect("Evaluation of adjoint body failed");
    assert_eq!(val, 5.0, "Expected df/dx = 5.0, got: {val}");
}

#[test]
fn test_autodiff_source_to_source_forward_mode_eval() {
    use axiom_codec::wire::ast::{WireExpr, WireFunc};
    use axiom_dialects::autodiff::{eval_dual_wire_expr, ForwardModeAd};
    use std::collections::BTreeMap;

    // fn mul_add(x, y) = Ret(Add(Mul(x, y), x))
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

    let dual_fwd = ForwardModeAd::differentiate(&func).expect("ForwardModeAd failed");
    assert_eq!(dual_fwd.name, "mul_add");
    assert!(!dual_fwd.is_reverse_mode);
    assert_eq!(dual_fwd.adjoint_func.name, "mul_add_forward_jvp");
    assert_eq!(dual_fwd.adjoint_func.params, vec!["x_val", "x_tan", "y_val", "y_tan"]);

    // Evaluate dual with tangent along x: x_val=3.0, x_tan=1.0, y_val=4.0, y_tan=0.0
    let mut env_x = BTreeMap::new();
    env_x.insert("x_val".to_string(), 3.0);
    env_x.insert("x_tan".to_string(), 1.0);
    env_x.insert("y_val".to_string(), 4.0);
    env_x.insert("y_tan".to_string(), 0.0);

    let (primal, tangent_x) = eval_dual_wire_expr(&dual_fwd.adjoint_func.body, &env_x)
        .expect("Dual evaluation along x failed");
    assert_eq!(primal, 15.0, "Expected primal = 15.0 (3*4 + 3), got: {primal}");
    assert_eq!(tangent_x, 5.0, "Expected tangent along x = 5.0, got: {tangent_x}");

    // Evaluate dual with tangent along y: x_val=3.0, x_tan=0.0, y_val=4.0, y_tan=1.0
    let mut env_y = BTreeMap::new();
    env_y.insert("x_val".to_string(), 3.0);
    env_y.insert("x_tan".to_string(), 0.0);
    env_y.insert("y_val".to_string(), 4.0);
    env_y.insert("y_tan".to_string(), 1.0);

    let (_, tangent_y) = eval_dual_wire_expr(&dual_fwd.adjoint_func.body, &env_y)
        .expect("Dual evaluation along y failed");
    assert_eq!(tangent_y, 3.0, "Expected tangent along y = 3.0, got: {tangent_y}");
}

#[test]
fn test_autodiff_subtraction_constants_eval() {
    use axiom_codec::wire::ast::{WireExpr, WireFunc};
    use axiom_dialects::autodiff::{eval_dual_wire_expr, eval_scalar_wire_expr, ForwardModeAd, ReverseModeAd};
    use std::collections::BTreeMap;

    // f(x) = Ret(Sub(Mul(x, ConstF64(2.0)), ConstF64(5.0)))
    let two_bits = 2.0f64.to_bits();
    let five_bits = 5.0f64.to_bits();
    let body = WireExpr::Ret(Box::new(WireExpr::Sub(
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::FreeVar("x".to_string())),
            Box::new(WireExpr::ConstF64(two_bits)),
        )),
        Box::new(WireExpr::ConstF64(five_bits)),
    )));

    let func = WireFunc::new(
        "linear".to_string(),
        vec!["x".to_string()],
        "f64".to_string(),
        vec!["pure".to_string()],
        body,
    );

    // Reverse-mode
    let dual_rev = ReverseModeAd::differentiate(&func).unwrap();
    let mut env_rev = BTreeMap::new();
    env_rev.insert("x".into(), 10.0);
    env_rev.insert("d_out".into(), 1.0);
    let grad = eval_scalar_wire_expr(&dual_rev.adjoint_func.body, &env_rev).unwrap();
    assert_eq!(grad, 2.0, "Expected df/dx = 2.0, got: {grad}");

    // Forward-mode
    let dual_fwd = ForwardModeAd::differentiate(&func).unwrap();
    let mut env_fwd = BTreeMap::new();
    env_fwd.insert("x_val".into(), 10.0);
    env_fwd.insert("x_tan".into(), 1.0);
    let (primal, tan) = eval_dual_wire_expr(&dual_fwd.adjoint_func.body, &env_fwd).unwrap();
    assert_eq!(primal, 15.0, "Expected primal = 2*10 - 5 = 15.0, got: {primal}");
    assert_eq!(tan, 2.0, "Expected tangent = 2.0, got: {tan}");
}

#[test]
fn test_autodiff_dialect_op_matmul_ast() {
    use axiom_codec::wire::ast::{WireExpr, WireFunc};
    use axiom_dialects::autodiff::{ForwardModeAd, ReverseModeAd};

    let body = WireExpr::Ret(Box::new(WireExpr::DialectOp {
        dialect: "tensor".to_string(),
        op: "matmul".to_string(),
        args: vec![
            WireExpr::FreeVar("A".to_string()),
            WireExpr::FreeVar("B".to_string()),
        ],
        attrs: vec![("transpose_b".to_string(), "false".to_string())],
    }));

    let func = WireFunc::new(
        "mm".to_string(),
        vec!["A".to_string(), "B".to_string()],
        "tensor".to_string(),
        vec!["pure".to_string()],
        body,
    );

    let dual_rev = ReverseModeAd::differentiate(&func).unwrap();
    let adjoint_rev_str = format!("{:?}", dual_rev.adjoint_func.body);
    assert!(adjoint_rev_str.contains("matmul_vjp"), "Must generate matmul_vjp");
    assert!(adjoint_rev_str.contains("d_out"), "VJP args must include incoming cotangent d_out");

    let dual_fwd = ForwardModeAd::differentiate(&func).unwrap();
    let adjoint_fwd_str = format!("{:?}", dual_fwd.adjoint_func.body);
    assert!(adjoint_fwd_str.contains("matmul_jvp"), "Must generate matmul_jvp");
    assert!(adjoint_fwd_str.contains("A_val") && adjoint_fwd_str.contains("A_tan"));
}

#[test]
fn test_rev_bck_002_calyx_mux_wiring_and_arity_validation() {
    use axiom_dialects::hw_spatial::{
        AluOp, HwAlu, HwError, HwPort, HwType, PipelineStage, PortDirection, Signal, SpatialCircuit, StageOp,
    };

    // 1. Valid MUX circuit with 3 inputs (cond, tru, fal)
    let valid_circuit = SpatialCircuit {
        name: "test_calyx_mux".to_string(),
        ports: vec![
            HwPort {
                name: "clk".to_string(),
                direction: PortDirection::In,
                ty: HwType::Clock,
            },
            HwPort {
                name: "rst".to_string(),
                direction: PortDirection::In,
                ty: HwType::Reset,
            },
            HwPort {
                name: "c".to_string(),
                direction: PortDirection::In,
                ty: HwType::Bool,
            },
            HwPort {
                name: "a".to_string(),
                direction: PortDirection::In,
                ty: HwType::Bits(32),
            },
            HwPort {
                name: "b".to_string(),
                direction: PortDirection::In,
                ty: HwType::Bits(32),
            },
            HwPort {
                name: "out".to_string(),
                direction: PortDirection::Out,
                ty: HwType::Bits(32),
            },
        ],
        registers: vec![],
        alus: vec![HwAlu {
            name: "mux0".to_string(),
            op: AluOp::Mux,
            inputs: vec![
                Signal::Port("c".to_string()),
                Signal::Port("a".to_string()),
                Signal::Port("b".to_string()),
            ],
            out_ty: HwType::Bits(32),
        }],
        stages: vec![PipelineStage {
            name: "st0".to_string(),
            stage_idx: 0,
            operations: vec![
                StageOp::ComputeAlu("mux0".to_string()),
                StageOp::WritePort {
                    port_name: "out".to_string(),
                    src: Signal::AluOut("mux0".to_string()),
                },
            ],
        }],
    };

    assert!(valid_circuit.validate().is_ok());
    let calyx = valid_circuit.emit_calyx().expect("Emit Calyx");
    assert!(calyx.contains("mux0.cond = c;"), "Must wire .cond");
    assert!(calyx.contains("mux0.tru = a;"), "Must wire .tru");
    assert!(calyx.contains("mux0.fal = b;"), "Must wire .fal");

    // 2. Invalid MUX circuit with only 2 inputs -> must fail validation with InvalidArity
    let invalid_mux = SpatialCircuit {
        name: "test_bad_mux".to_string(),
        ports: vec![
            HwPort {
                name: "clk".to_string(),
                direction: PortDirection::In,
                ty: HwType::Clock,
            },
            HwPort {
                name: "rst".to_string(),
                direction: PortDirection::In,
                ty: HwType::Reset,
            },
        ],
        registers: vec![],
        alus: vec![HwAlu {
            name: "bad_mux".to_string(),
            op: AluOp::Mux,
            inputs: vec![Signal::Const(1, HwType::Bool), Signal::Const(2, HwType::Bits(32))],
            out_ty: HwType::Bits(32),
        }],
        stages: vec![],
    };

    match invalid_mux.validate() {
        Err(HwError::InvalidArity(msg)) => {
            assert!(msg.contains("AluOp::Mux") && msg.contains("3"), "Got: {msg}");
        }
        other => panic!("Expected HwError::InvalidArity, got: {other:?}"),
    }

    // 3. Invalid binary ALU with only 1 input -> must fail validation with InvalidArity
    let invalid_binary = SpatialCircuit {
        name: "test_bad_add".to_string(),
        ports: vec![
            HwPort {
                name: "clk".to_string(),
                direction: PortDirection::In,
                ty: HwType::Clock,
            },
            HwPort {
                name: "rst".to_string(),
                direction: PortDirection::In,
                ty: HwType::Reset,
            },
        ],
        registers: vec![],
        alus: vec![HwAlu {
            name: "bad_add".to_string(),
            op: AluOp::Add,
            inputs: vec![Signal::Const(1, HwType::Bits(32))],
            out_ty: HwType::Bits(32),
        }],
        stages: vec![],
    };

    match invalid_binary.validate() {
        Err(HwError::InvalidArity(msg)) => {
            assert!(msg.contains("bad_add") && msg.contains("2"), "Got: {msg}");
        }
        other => panic!("Expected HwError::InvalidArity, got: {other:?}"),
    }
}

#[test]
fn test_rev_bck_007_reverse_mode_let_binding_cotangent_pullback() {
    use axiom_codec::wire::ast::{WireExpr, WireFunc};
    use axiom_dialects::autodiff::{eval_scalar_wire_expr, ReverseModeAd};
    use std::collections::BTreeMap;

    // Test 1: f(x) = let y = x * x in y + x
    // In de Bruijn notation:
    // binding: Mul(FreeVar("x"), FreeVar("x"))
    // body: Add(Var(0), FreeVar("x"))
    // Analytical derivative: f'(x) = 2x + 1
    let body1 = WireExpr::Ret(Box::new(WireExpr::Let(
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::FreeVar("x".to_string())),
            Box::new(WireExpr::FreeVar("x".to_string())),
        )),
        Box::new(WireExpr::Add(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::FreeVar("x".to_string())),
        )),
    )));

    let func1 = WireFunc::new(
        "let_poly".to_string(),
        vec!["x".to_string()],
        "f64".to_string(),
        vec!["pure".to_string()],
        body1,
    );

    let dual_rev1 = ReverseModeAd::differentiate(&func1).expect("ReverseModeAd failed for let_poly");
    assert_eq!(dual_rev1.adjoint_func.name, "let_poly_pullback");
    assert_eq!(dual_rev1.adjoint_func.params, vec!["x", "d_out"]);

    let mut env1 = BTreeMap::new();
    env1.insert("x".to_string(), 2.0);
    env1.insert("d_out".to_string(), 1.0);
    let grad_at_2 = eval_scalar_wire_expr(&dual_rev1.adjoint_func.body, &env1)
        .expect("Evaluation at x=2 failed");
    assert_eq!(grad_at_2, 5.0, "Expected f'(2) = 2(2) + 1 = 5.0, got: {grad_at_2}");

    env1.insert("x".to_string(), 4.0);
    let grad_at_4 = eval_scalar_wire_expr(&dual_rev1.adjoint_func.body, &env1)
        .expect("Evaluation at x=4 failed");
    assert_eq!(grad_at_4, 9.0, "Expected f'(4) = 2(4) + 1 = 9.0, got: {grad_at_4}");

    // Test 2: f(x) = let y = 2.0 * x in y * x
    // Analytical derivative: y = 2x => f(x) = 2x^2 => f'(x) = 4x
    let two_bits = 2.0f64.to_bits();
    let body2 = WireExpr::Ret(Box::new(WireExpr::Let(
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::ConstF64(two_bits)),
            Box::new(WireExpr::FreeVar("x".to_string())),
        )),
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::FreeVar("x".to_string())),
        )),
    )));

    let func2 = WireFunc::new(
        "let_scaled_mul".to_string(),
        vec!["x".to_string()],
        "f64".to_string(),
        vec!["pure".to_string()],
        body2,
    );

    let dual_rev2 = ReverseModeAd::differentiate(&func2).expect("ReverseModeAd failed for let_scaled_mul");
    let mut env2 = BTreeMap::new();
    env2.insert("x".to_string(), 3.0);
    env2.insert("d_out".to_string(), 1.0);
    let grad2_at_3 = eval_scalar_wire_expr(&dual_rev2.adjoint_func.body, &env2)
        .expect("Evaluation at x=3 failed");
    assert_eq!(grad2_at_3, 12.0, "Expected f'(3) = 4(3) = 12.0, got: {grad2_at_3}");

    env2.insert("x".to_string(), -1.5);
    let grad2_at_neg1_5 = eval_scalar_wire_expr(&dual_rev2.adjoint_func.body, &env2)
        .expect("Evaluation at x=-1.5 failed");
    assert_eq!(grad2_at_neg1_5, -6.0, "Expected f'(-1.5) = 4(-1.5) = -6.0, got: {grad2_at_neg1_5}");

    // Test 3: Nested lets
    // f(x) = let y = x * 2.0 in let z = y + 3.0 in z * y
    // y = 2x, z = 2x + 3
    // f(x) = (2x + 3)(2x) = 4x^2 + 6x => f'(x) = 8x + 6
    let three_bits = 3.0f64.to_bits();
    let body3 = WireExpr::Ret(Box::new(WireExpr::Let(
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::FreeVar("x".to_string())),
            Box::new(WireExpr::ConstF64(two_bits)),
        )),
        Box::new(WireExpr::Let(
            Box::new(WireExpr::Add(
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::ConstF64(three_bits)),
            )),
            Box::new(WireExpr::Mul(
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::Var(1)),
            )),
        )),
    )));

    let func3 = WireFunc::new(
        "nested_lets".to_string(),
        vec!["x".to_string()],
        "f64".to_string(),
        vec!["pure".to_string()],
        body3,
    );

    let dual_rev3 = ReverseModeAd::differentiate(&func3).expect("ReverseModeAd failed for nested_lets");
    let mut env3 = BTreeMap::new();
    env3.insert("x".to_string(), 2.0);
    env3.insert("d_out".to_string(), 1.0);
    let grad3_at_2 = eval_scalar_wire_expr(&dual_rev3.adjoint_func.body, &env3)
        .expect("Evaluation at x=2 failed");
    assert_eq!(grad3_at_2, 22.0, "Expected f'(2) = 8(2) + 6 = 22.0, got: {grad3_at_2}");

    env3.insert("x".to_string(), 0.0);
    let grad3_at_0 = eval_scalar_wire_expr(&dual_rev3.adjoint_func.body, &env3)
        .expect("Evaluation at x=0 failed");
    assert_eq!(grad3_at_0, 6.0, "Expected f'(0) = 8(0) + 6 = 6.0, got: {grad3_at_0}");

    // Verify Perceus DropReuse / Reuse token presence in adjoint body
    let adjoint_debug = format!("{:?}", dual_rev1.adjoint_func.body);
    assert!(adjoint_debug.contains("DropReuse"), "Adjoint body must contain Perceus DropReuse");
    assert!(adjoint_debug.contains("Reuse"), "Adjoint body must contain Perceus Reuse");
}


