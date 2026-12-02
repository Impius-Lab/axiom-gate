#![forbid(unsafe_code)]
#![allow(clippy::uninlined_format_args)]

//! Adversarial empirical stress tests for REV-BCK-007:
//! Reverse-mode AD cotangent pullback across complex nested let-bindings.

use axiom_codec::wire::ast::{WireExpr, WireFunc};
use axiom_dialects::autodiff::{
    eval_scalar_wire_expr, FiniteDifferenceVerifier, ReverseModeAd,
};
use std::collections::BTreeMap;

#[test]
fn test_adv_quartic_multi_use_let() {
    // f(x) = let y = x * x in y * y
    // y = x^2 => f(x) = x^4 => f'(x) = 4 * x^3
    let body = WireExpr::Ret(Box::new(WireExpr::Let(
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::FreeVar("x".to_string())),
            Box::new(WireExpr::FreeVar("x".to_string())),
        )),
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::Var(0)),
        )),
    )));

    let func = WireFunc::new(
        "quartic_let".to_string(),
        vec!["x".to_string()],
        "f64".to_string(),
        vec!["pure".to_string()],
        body,
    );

    let dual = ReverseModeAd::differentiate(&func).expect("Differentiate quartic_let");

    let test_points = [
        (0.0, 0.0),
        (1.0, 4.0),
        (2.0, 32.0),
        (3.0, 108.0),
        (-2.0, -32.0),
        (-0.5, -0.5), // 4 * (-0.125) = -0.5
    ];

    for (x, expected_grad) in test_points {
        let mut env = BTreeMap::new();
        env.insert("x".to_string(), x);
        env.insert("d_out".to_string(), 1.0);

        let computed_grad = eval_scalar_wire_expr(&dual.adjoint_func.body, &env)
            .unwrap_or_else(|e| panic!("Eval failed at x={x}: {e:?}"));

        assert!(
            (computed_grad - expected_grad).abs() < 1e-12,
            "Quartic grad at x={x}: expected {expected_grad}, got {computed_grad}"
        );
    }
}

#[test]
fn test_adv_mixed_direct_and_bound_let() {
    // f(x) = let y = 3.0 * x in (y * y) + (x * y)
    // y = 3x => f(x) = (3x)^2 + x(3x) = 9x^2 + 3x^2 = 12x^2
    // f'(x) = 24x
    let three_bits = 3.0f64.to_bits();
    let body = WireExpr::Ret(Box::new(WireExpr::Let(
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::ConstF64(three_bits)),
            Box::new(WireExpr::FreeVar("x".to_string())),
        )),
        Box::new(WireExpr::Add(
            Box::new(WireExpr::Mul(
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::Var(0)),
            )),
            Box::new(WireExpr::Mul(
                Box::new(WireExpr::FreeVar("x".to_string())),
                Box::new(WireExpr::Var(0)),
            )),
        )),
    )));

    let func = WireFunc::new(
        "mixed_let".to_string(),
        vec!["x".to_string()],
        "f64".to_string(),
        vec!["pure".to_string()],
        body,
    );

    let dual = ReverseModeAd::differentiate(&func).expect("Differentiate mixed_let");

    let test_points = [
        (0.0, 0.0),
        (1.0, 24.0),
        (2.5, 60.0),
        (-1.5, -36.0),
        (-3.0, -72.0),
    ];

    for (x, expected_grad) in test_points {
        let mut env = BTreeMap::new();
        env.insert("x".to_string(), x);
        env.insert("d_out".to_string(), 1.0);

        let computed_grad = eval_scalar_wire_expr(&dual.adjoint_func.body, &env)
            .unwrap_or_else(|e| panic!("Eval failed at x={x}: {e:?}"));

        assert!(
            (computed_grad - expected_grad).abs() < 1e-12,
            "Mixed let grad at x={x}: expected {expected_grad}, got {computed_grad}"
        );
    }
}

#[test]
fn test_adv_nested_three_level_lets() {
    // f(x) =
    // let a = x + 1.0 in
    // let b = a * 2.0 in
    // let c = b + a in
    // c * x
    //
    // a = x + 1
    // b = 2(x + 1) = 2x + 2
    // c = (2x + 2) + (x + 1) = 3x + 3
    // f(x) = (3x + 3)x = 3x^2 + 3x => f'(x) = 6x + 3
    let one_bits = 1.0f64.to_bits();
    let two_bits = 2.0f64.to_bits();

    let body = WireExpr::Ret(Box::new(WireExpr::Let(
        // a = x + 1.0
        Box::new(WireExpr::Add(
            Box::new(WireExpr::FreeVar("x".to_string())),
            Box::new(WireExpr::ConstF64(one_bits)),
        )),
        Box::new(WireExpr::Let(
            // b = a * 2.0 (a is Var(0))
            Box::new(WireExpr::Mul(
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::ConstF64(two_bits)),
            )),
            Box::new(WireExpr::Let(
                // c = b + a (b is Var(0), a is Var(1))
                Box::new(WireExpr::Add(
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::Var(1)),
                )),
                // c * x (c is Var(0), x is FreeVar("x"))
                Box::new(WireExpr::Mul(
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::FreeVar("x".to_string())),
                )),
            )),
        )),
    )));

    let func = WireFunc::new(
        "three_level_lets".to_string(),
        vec!["x".to_string()],
        "f64".to_string(),
        vec!["pure".to_string()],
        body,
    );

    let dual = ReverseModeAd::differentiate(&func).expect("Differentiate three_level_lets");

    let test_points = [
        (0.0, 3.0),
        (1.0, 9.0),
        (2.0, 15.0),
        (-1.0, -3.0),
        (-0.5, 0.0),
        (4.0, 27.0),
    ];

    for (x, expected_grad) in test_points {
        let mut env = BTreeMap::new();
        env.insert("x".to_string(), x);
        env.insert("d_out".to_string(), 1.0);

        let computed_grad = eval_scalar_wire_expr(&dual.adjoint_func.body, &env)
            .unwrap_or_else(|e| panic!("Eval failed at x={x}: {e:?}"));

        assert!(
            (computed_grad - expected_grad).abs() < 1e-12,
            "Three level let grad at x={x}: expected {expected_grad}, got {computed_grad}"
        );
    }
}

#[test]
fn test_adv_unused_let_binding_does_not_corrupt_gradient() {
    // f(x) = let y = x * 100.0 in x + 5.0
    // f'(x) = 1.0
    let hundred_bits = 100.0f64.to_bits();
    let five_bits = 5.0f64.to_bits();

    let body = WireExpr::Ret(Box::new(WireExpr::Let(
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::FreeVar("x".to_string())),
            Box::new(WireExpr::ConstF64(hundred_bits)),
        )),
        Box::new(WireExpr::Add(
            Box::new(WireExpr::FreeVar("x".to_string())),
            Box::new(WireExpr::ConstF64(five_bits)),
        )),
    )));

    let func = WireFunc::new(
        "dead_binding_let".to_string(),
        vec!["x".to_string()],
        "f64".to_string(),
        vec!["pure".to_string()],
        body,
    );

    let dual = ReverseModeAd::differentiate(&func).expect("Differentiate dead_binding_let");

    for x in [-10.0, 0.0, 5.0, 42.0] {
        let mut env = BTreeMap::new();
        env.insert("x".to_string(), x);
        env.insert("d_out".to_string(), 1.0);

        let computed_grad = eval_scalar_wire_expr(&dual.adjoint_func.body, &env).unwrap();
        assert_eq!(
            computed_grad, 1.0,
            "Dead let binding must have grad 1.0, got {computed_grad} at x={x}"
        );
    }
}

#[test]
fn test_adv_let_mut_binding_matches_let() {
    // f(x) = let mut y = x * x in y + x
    // f'(x) = 2x + 1
    let body = WireExpr::Ret(Box::new(WireExpr::LetMut(
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::FreeVar("x".to_string())),
            Box::new(WireExpr::FreeVar("x".to_string())),
        )),
        Box::new(WireExpr::Add(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::FreeVar("x".to_string())),
        )),
    )));

    let func = WireFunc::new(
        "let_mut_poly".to_string(),
        vec!["x".to_string()],
        "f64".to_string(),
        vec!["pure".to_string()],
        body,
    );

    let dual = ReverseModeAd::differentiate(&func).expect("Differentiate let_mut_poly");

    let test_points = [(0.0, 1.0), (1.0, 3.0), (2.0, 5.0), (3.0, 7.0), (-2.0, -3.0)];

    for (x, expected_grad) in test_points {
        let mut env = BTreeMap::new();
        env.insert("x".to_string(), x);
        env.insert("d_out".to_string(), 1.0);

        let computed_grad = eval_scalar_wire_expr(&dual.adjoint_func.body, &env).unwrap();
        assert!(
            (computed_grad - expected_grad).abs() < 1e-12,
            "LetMut at x={x}: expected {expected_grad}, got {computed_grad}"
        );
    }
}

#[test]
fn test_adv_subtraction_in_let_and_body() {
    // f(x) = let y = 5.0 - x in y * x
    // f(x) = 5x - x^2 => f'(x) = 5 - 2x
    let five_bits = 5.0f64.to_bits();
    let body = WireExpr::Ret(Box::new(WireExpr::Let(
        Box::new(WireExpr::Sub(
            Box::new(WireExpr::ConstF64(five_bits)),
            Box::new(WireExpr::FreeVar("x".to_string())),
        )),
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::FreeVar("x".to_string())),
        )),
    )));

    let func = WireFunc::new(
        "sub_in_let".to_string(),
        vec!["x".to_string()],
        "f64".to_string(),
        vec!["pure".to_string()],
        body,
    );

    let dual = ReverseModeAd::differentiate(&func).expect("Differentiate sub_in_let");

    let test_points = [
        (0.0, 5.0),
        (1.0, 3.0),
        (2.0, 1.0),
        (2.5, 0.0),
        (4.0, -3.0),
        (5.0, -5.0),
    ];

    for (x, expected_grad) in test_points {
        let mut env = BTreeMap::new();
        env.insert("x".to_string(), x);
        env.insert("d_out".to_string(), 1.0);

        let computed_grad = eval_scalar_wire_expr(&dual.adjoint_func.body, &env).unwrap();
        assert!(
            (computed_grad - expected_grad).abs() < 1e-12,
            "Sub in let at x={x}: expected {expected_grad}, got {computed_grad}"
        );
    }
}

#[test]
fn test_adv_finite_difference_cross_validation() {
    // Cross-validate using FiniteDifferenceVerifier against ground-truth math:
    // f(x) = let y = x * x in y * y (x^4)
    let body = WireExpr::Ret(Box::new(WireExpr::Let(
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::FreeVar("x".to_string())),
            Box::new(WireExpr::FreeVar("x".to_string())),
        )),
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::Var(0)),
        )),
    )));

    let func = WireFunc::new(
        "fd_check_quartic".to_string(),
        vec!["x".to_string()],
        "f64".to_string(),
        vec!["pure".to_string()],
        body,
    );

    let dual = ReverseModeAd::differentiate(&func).unwrap();

    let ground_truth_f = |x: &[f64]| x[0].powi(4);

    for x_val in [0.5, 1.2, 2.0, -1.5] {
        let mut env = BTreeMap::new();
        env.insert("x".to_string(), x_val);
        env.insert("d_out".to_string(), 1.0);

        let ad_grad = eval_scalar_wire_expr(&dual.adjoint_func.body, &env).unwrap();

        let report = FiniteDifferenceVerifier::verify_scalar_function(
            ground_truth_f,
            &[x_val],
            &[ad_grad],
            1e-5,
            1e-6,
        )
        .expect("Finite difference verification");

        assert!(
            report.passed,
            "Finite difference validation failed at x={x_val}: {:?}",
            report
        );
    }
}
