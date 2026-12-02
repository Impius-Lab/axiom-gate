#![forbid(unsafe_code)]

//! Track 3 Empirical Challenger Test Suite: Focus 1
//! Adversarial stress-testing of `DimExpr::Max` and tensor broadcast algebra:
//! 1. Evaluation on constants (extremes, zeros, ones, bounds).
//! 2. Evaluation on variables, partial environments, unbound symbols, child overflows.
//! 3. Nested max expressions (associativity, commutativity, multi-way trees).
//! 4. Algebraic simplifications (max(x, 1), max(1, x), max(x, x), nested reductions).
//! 5. SMT-LIB2 format emission and raw Z3 theorem prover refutations.
//! 6. TensorOp::Broadcast shape inference with symbolic max dimensions.

use axiom_dialects::*;
use axiom_verify::tier1::smt::{SmtVerdict, Z3Config, Z3ProcessDriver};
use std::collections::BTreeMap;

#[test]
fn test_adv_dim_expr_max_constant_eval_matrix() {
    let empty_env = BTreeMap::new();
    let test_cases: Vec<(u64, u64, u64)> = vec![
        (0, 0, 0),
        (0, 1, 1),
        (1, 0, 1),
        (1, 1, 1),
        (0, 100, 100),
        (100, 0, 100),
        (42, 42, 42),
        (17, 99, 99),
        (99, 17, 99),
        (u32::MAX as u64, (u32::MAX as u64) + 1, (u32::MAX as u64) + 1),
        (u64::MAX - 1, u64::MAX, u64::MAX),
        (u64::MAX, u64::MAX - 1, u64::MAX),
        (u64::MAX, u64::MAX, u64::MAX),
    ];

    for (a, b, expected) in test_cases {
        let expr = DimExpr::max(DimExpr::lit(a), DimExpr::lit(b));
        let result = expr.eval(&empty_env).unwrap();
        assert_eq!(
            result, expected,
            "max({a}, {b}) must evaluate to {expected}, got {result}"
        );
    }
}

#[test]
fn test_adv_dim_expr_max_variable_eval_and_error_propagation() {
    let mut env = BTreeMap::new();
    env.insert("x".to_string(), 10u64);
    env.insert("y".to_string(), 25u64);
    env.insert("z".to_string(), 100u64);

    // Bound variables
    let expr1 = DimExpr::max(DimExpr::sym("x"), DimExpr::sym("y"));
    assert_eq!(expr1.eval(&env).unwrap(), 25);

    let expr2 = DimExpr::max(DimExpr::sym("z"), DimExpr::sym("x"));
    assert_eq!(expr2.eval(&env).unwrap(), 100);

    // Unbound symbol on lhs
    let expr_unbound_l = DimExpr::max(DimExpr::sym("unbound_a"), DimExpr::sym("x"));
    match expr_unbound_l.eval(&env) {
        Err(ShapeError::UnboundSymbol(s)) => assert_eq!(s, "unbound_a"),
        other => panic!("Expected UnboundSymbol('unbound_a'), got {other:?}"),
    }

    // Unbound symbol on rhs
    let expr_unbound_r = DimExpr::max(DimExpr::sym("x"), DimExpr::sym("unbound_b"));
    match expr_unbound_r.eval(&env) {
        Err(ShapeError::UnboundSymbol(s)) => assert_eq!(s, "unbound_b"),
        other => panic!("Expected UnboundSymbol('unbound_b'), got {other:?}"),
    }

    // Arithmetic overflow in child
    let expr_overflow = DimExpr::max(
        DimExpr::add(DimExpr::lit(u64::MAX), DimExpr::lit(1)),
        DimExpr::sym("x"),
    );
    match expr_overflow.eval(&env) {
        Err(ShapeError::ArithmeticOverflow) => {}
        other => panic!("Expected ArithmeticOverflow, got {other:?}"),
    }

    // Division by zero in child
    let expr_div_zero = DimExpr::max(
        DimExpr::div(DimExpr::sym("x"), DimExpr::lit(0)),
        DimExpr::sym("y"),
    );
    match expr_div_zero.eval(&env) {
        Err(ShapeError::DivisionByZero) => {}
        other => panic!("Expected DivisionByZero, got {other:?}"),
    }
}

#[test]
fn test_adv_dim_expr_max_nested_eval_properties() {
    let mut env = BTreeMap::new();
    let values = [0u64, 1, 2, 7, 15, 64, 128, 1024, 65535, u32::MAX as u64];

    for &a in &values {
        for &b in &values {
            for &c in &values {
                env.insert("a".to_string(), a);
                env.insert("b".to_string(), b);
                env.insert("c".to_string(), c);

                let left_assoc = DimExpr::max(
                    DimExpr::max(DimExpr::sym("a"), DimExpr::sym("b")),
                    DimExpr::sym("c"),
                );
                let right_assoc = DimExpr::max(
                    DimExpr::sym("a"),
                    DimExpr::max(DimExpr::sym("b"), DimExpr::sym("c")),
                );
                let commuted = DimExpr::max(
                    DimExpr::sym("c"),
                    DimExpr::max(DimExpr::sym("b"), DimExpr::sym("a")),
                );

                let v_left = left_assoc.eval(&env).unwrap();
                let v_right = right_assoc.eval(&env).unwrap();
                let v_comm = commuted.eval(&env).unwrap();
                let v_oracle = a.max(b).max(c);

                assert_eq!(v_left, v_oracle);
                assert_eq!(v_right, v_oracle);
                assert_eq!(v_comm, v_oracle);
            }
        }
    }
}

#[test]
fn test_adv_dim_expr_max_algebraic_simplifications() {
    let x = DimExpr::sym("x");
    let y = DimExpr::sym("y");

    // Rule: max(x, 1) -> x
    let sim1 = DimExpr::max(x.clone(), DimExpr::lit(1)).simplify();
    assert_eq!(sim1, x, "max(x, 1) must simplify to x");

    // Rule: max(1, x) -> x
    let sim2 = DimExpr::max(DimExpr::lit(1), x.clone()).simplify();
    assert_eq!(sim2, x, "max(1, x) must simplify to x");

    // Rule: max(x, x) -> x
    let sim3 = DimExpr::max(x.clone(), x.clone()).simplify();
    assert_eq!(sim3, x, "max(x, x) must simplify to x");

    // Rule: max(Lit(a), Lit(b)) -> Lit(max(a, b))
    assert_eq!(
        DimExpr::max(DimExpr::lit(10), DimExpr::lit(20)).simplify(),
        DimExpr::lit(20)
    );
    assert_eq!(
        DimExpr::max(DimExpr::lit(35), DimExpr::lit(7)).simplify(),
        DimExpr::lit(35)
    );
    assert_eq!(
        DimExpr::max(DimExpr::lit(42), DimExpr::lit(42)).simplify(),
        DimExpr::lit(42)
    );

    // Deep nested simplifications
    // max(max(x, 1), 1) -> x
    let nested1 = DimExpr::max(
        DimExpr::max(x.clone(), DimExpr::lit(1)),
        DimExpr::lit(1),
    )
    .simplify();
    assert_eq!(nested1, x);

    // max(1, max(1, x)) -> x
    let nested2 = DimExpr::max(
        DimExpr::lit(1),
        DimExpr::max(DimExpr::lit(1), x.clone()),
    )
    .simplify();
    assert_eq!(nested2, x);

    // max(max(x, x), max(x, 1)) -> max(x, x) -> x
    let nested3 = DimExpr::max(
        DimExpr::max(x.clone(), x.clone()),
        DimExpr::max(x.clone(), DimExpr::lit(1)),
    )
    .simplify();
    assert_eq!(nested3, x);

    // max(x, max(y, 1)) -> max(x, y)
    let nested4 = DimExpr::max(
        x.clone(),
        DimExpr::max(y.clone(), DimExpr::lit(1)),
    )
    .simplify();
    assert_eq!(nested4, DimExpr::max(x.clone(), y.clone()));

    // max(max(x, 1), y) -> max(x, y)
    let nested5 = DimExpr::max(
        DimExpr::max(x.clone(), DimExpr::lit(1)),
        y.clone(),
    )
    .simplify();
    assert_eq!(nested5, DimExpr::max(x.clone(), y.clone()));

    // Reductions interacting with Add/Mul identity
    // max(x + 0, 1) -> max(x, 1) -> x
    let nested_add = DimExpr::max(
        DimExpr::add(x.clone(), DimExpr::lit(0)),
        DimExpr::lit(1),
    )
    .simplify();
    assert_eq!(nested_add, x);

    // max(1, x * 1) -> max(1, x) -> x
    let nested_mul = DimExpr::max(
        DimExpr::lit(1),
        DimExpr::mul(x.clone(), DimExpr::lit(1)),
    )
    .simplify();
    assert_eq!(nested_mul, x);
}

#[test]
fn test_adv_dim_expr_max_to_smtlib2_and_display() {
    let x = DimExpr::sym("x");
    let y = DimExpr::sym("y");
    let z = DimExpr::sym("z");

    let max_xy = DimExpr::max(x.clone(), y.clone());
    assert_eq!(max_xy.to_smtlib2(), "(ite (>= x y) x y)");
    assert_eq!(format!("{max_xy}"), "max(x, y)");

    let max_nested = DimExpr::max(max_xy.clone(), z.clone());
    assert_eq!(
        max_nested.to_smtlib2(),
        "(ite (>= (ite (>= x y) x y) z) (ite (>= x y) x y) z)"
    );
    assert_eq!(format!("{max_nested}"), "max(max(x, y), z)");

    // Free variable collection
    let fv = max_nested.free_vars();
    assert!(fv.contains("x"));
    assert!(fv.contains("y"));
    assert!(fv.contains("z"));
    assert_eq!(fv.len(), 3);
}

#[test]
fn test_adv_dim_expr_max_z3_refutation_theorems() {
    let config = Z3Config {
        custom_binary_path: None,
        timeout_ms: 5000,
        produce_models: true,
    };
    let mut driver = match Z3ProcessDriver::new(config) {
        Ok(d) => d,
        Err(e) => {
            eprintln!("Skipping Z3 prover test (solver unavailable): {e}");
            return;
        }
    };

    // Theorem 1: max(x, y) == max(y, x) (Commutativity)
    // Refutation: (assert (not (= (ite (>= x y) x y) (ite (>= y x) y x))))
    let script1 = r#"
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert (>= x 0))
(assert (>= y 0))
(assert (not (= (ite (>= x y) x y) (ite (>= y x) y x))))
(check-sat)
"#;
    let verdict1 = driver.check_sat_raw_script(script1).unwrap();
    assert_eq!(verdict1, SmtVerdict::Unsat, "Commutativity must be proven UNSAT on negation");

    // Theorem 2: For all x >= 1, max(x, 1) == x (Identity simplification)
    let script2 = r#"
(set-logic QF_LIA)
(declare-const x Int)
(assert (>= x 1))
(assert (not (= (ite (>= x 1) x 1) x)))
(check-sat)
"#;
    let verdict2 = driver.check_sat_raw_script(script2).unwrap();
    assert_eq!(verdict2, SmtVerdict::Unsat, "max(x, 1) == x for x >= 1 must be proven UNSAT on negation");

    // Theorem 3: Associativity: max(max(x, y), z) == max(x, max(y, z))
    let script3 = r#"
(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(declare-const z Int)
(assert (>= x 0))
(assert (>= y 0))
(assert (>= z 0))
(assert (not (= (ite (>= (ite (>= x y) x y) z) (ite (>= x y) x y) z)
                (ite (>= x (ite (>= y z) y z)) x (ite (>= y z) y z)))))
(check-sat)
"#;
    let verdict3 = driver.check_sat_raw_script(script3).unwrap();
    assert_eq!(verdict3, SmtVerdict::Unsat, "Associativity of max must be proven UNSAT on negation");
}

#[test]
fn test_adv_tensor_broadcast_shape_derivation_matrix() {
    let mut verifier = match ShapeVerifier::new() {
        Ok(v) => v,
        Err(e) => {
            eprintln!("Skipping Z3 verifier test (solver unavailable): {e}");
            return;
        }
    };

    // Case 1: Rank extension and 1-broadcasting
    // LHS: [K] -> extended to [1, 1, K]
    // RHS: [B, M, 1] -> [B, M, 1]
    // Expected output: [B, M, K]
    let lhs1 = VerifiedTensorType::new(vec![DimExpr::sym("K")], ElemKind::F32);
    let rhs1 = VerifiedTensorType::new(
        vec![DimExpr::sym("B"), DimExpr::sym("M"), DimExpr::lit(1)],
        ElemKind::F32,
    );

    let kernel1 = TensorKernel {
        name: "broadcast_rank_extension".to_string(),
        constraints: vec![
            DimConstraint::GtZero("B".to_string()),
            DimConstraint::GtZero("M".to_string()),
            DimConstraint::GtZero("K".to_string()),
        ],
        operations: vec![TensorOp::Broadcast {
            lhs: lhs1,
            rhs: rhs1,
        }],
    };

    let report1 = verifier.verify_kernel(&kernel1).expect("Broadcast should verify");
    assert_eq!(report1.output_types.len(), 1);
    let out_shape1 = &report1.output_types[0].shape;
    assert_eq!(out_shape1.len(), 3);
    assert_eq!(out_shape1[0], DimExpr::sym("B"));
    assert_eq!(out_shape1[1], DimExpr::sym("M"));
    assert_eq!(out_shape1[2], DimExpr::sym("K"));

    // Case 2: Identical symbolic dimensions: [B, S] and [B, S] -> [B, S]
    let lhs2 = VerifiedTensorType::new(vec![DimExpr::sym("B"), DimExpr::sym("S")], ElemKind::F32);
    let rhs2 = VerifiedTensorType::new(vec![DimExpr::sym("B"), DimExpr::sym("S")], ElemKind::F32);

    let kernel2 = TensorKernel {
        name: "broadcast_identical_shapes".to_string(),
        constraints: vec![
            DimConstraint::GtZero("B".to_string()),
            DimConstraint::GtZero("S".to_string()),
        ],
        operations: vec![TensorOp::Broadcast {
            lhs: lhs2,
            rhs: rhs2,
        }],
    };

    let report2 = verifier.verify_kernel(&kernel2).expect("Broadcast should verify");
    let out_shape2 = &report2.output_types[0].shape;
    assert_eq!(out_shape2, &[DimExpr::sym("B"), DimExpr::sym("S")]);

    // Case 3: Symbolic Max Dimension: [X] and [Y] with constraint (= X Y)
    let lhs3 = VerifiedTensorType::new(vec![DimExpr::sym("X")], ElemKind::F32);
    let rhs3 = VerifiedTensorType::new(vec![DimExpr::sym("Y")], ElemKind::F32);

    let kernel3 = TensorKernel {
        name: "broadcast_symbolic_max".to_string(),
        constraints: vec![
            DimConstraint::GtZero("X".to_string()),
            DimConstraint::GtZero("Y".to_string()),
            DimConstraint::Eq(DimExpr::sym("X"), DimExpr::sym("Y")),
        ],
        operations: vec![TensorOp::Broadcast {
            lhs: lhs3,
            rhs: rhs3,
        }],
    };

    let report3 = verifier.verify_kernel(&kernel3).expect("Broadcast should verify with (= X Y)");
    let out_shape3 = &report3.output_types[0].shape;
    assert_eq!(out_shape3.len(), 1);
    // Since X != Y syntactically, out_dim is DimExpr::Max(X, Y)
    assert_eq!(out_shape3[0], DimExpr::max(DimExpr::sym("X"), DimExpr::sym("Y")));

    // When evaluated with X = 16, Y = 16, out_shape evaluates to 16
    let mut env = BTreeMap::new();
    env.insert("X".to_string(), 16);
    env.insert("Y".to_string(), 16);
    assert_eq!(out_shape3[0].eval(&env).unwrap(), 16);
}
