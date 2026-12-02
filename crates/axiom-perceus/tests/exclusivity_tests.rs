#![forbid(unsafe_code)]
#![allow(clippy::uninlined_format_args)]

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_perceus::error::{
    MemoryError, E0402_EXCLUSIVITY_VIOLATION, E0403_IMMUTABLE_MUTATION,
};
use axiom_perceus::exclusivity::check_mvs_exclusivity;

fn make_test_module(decls: Vec<WireDecl>) -> WireModule {
    WireModule {
        hash: [0u8; 32],
        decls,
    }
}

#[test]
fn test_disjoint_projections_allowed() {
    // Callee takes two mutable trees: (mut Tree, mut Tree)
    let kernel = WireFunc::new(
        "kernel",
        vec!["mut Tree".into(), "mut Tree".into()],
        "unit",
        vec![],
        WireExpr::ConstUnit,
    );

    // Caller calls kernel with (x.left, x.right): disjoint fields of same root x!
    let caller = WireFunc::new(
        "caller",
        vec!["mut Tree".into()],
        "unit",
        vec![],
        WireExpr::Call(
            "kernel".into(),
            vec![
                WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "left".into()),
                WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "right".into()),
            ],
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(kernel), WireDecl::Func(caller)]);
    let summary = check_mvs_exclusivity(&module).expect("Disjoint projections must succeed");
    assert_eq!(summary.call_sites_verified, 1);
    assert_eq!(summary.disjoint_projections_allowed, 1);
}

#[test]
fn test_identical_mutable_projections_rejected() {
    // Callee takes two mutable trees
    let kernel = WireFunc::new(
        "kernel",
        vec!["mut Tree".into(), "mut Tree".into()],
        "unit",
        vec![],
        WireExpr::ConstUnit,
    );

    // Caller calls kernel with (x.left, x.left): overlapping identical paths!
    let caller = WireFunc::new(
        "caller",
        vec!["mut Tree".into()],
        "unit",
        vec![],
        WireExpr::Call(
            "kernel".into(),
            vec![
                WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "left".into()),
                WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "left".into()),
            ],
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(kernel), WireDecl::Func(caller)]);
    let err = check_mvs_exclusivity(&module).unwrap_err();

    match &err {
        MemoryError::ExclusivityViolation { path1, path2, .. } => {
            assert_eq!(path1, "v_0.left");
            assert_eq!(path2, "v_0.left");
        }
        other => panic!("Expected ExclusivityViolation error, got: {:?}", other),
    }

    assert_eq!(err.error_code(), E0402_EXCLUSIVITY_VIOLATION);
    let diag = err.to_diagnostic_graph();
    assert_eq!(diag.error_code, E0402_EXCLUSIVITY_VIOLATION);
}

#[test]
fn test_prefix_overlapping_projections_rejected() {
    // Callee takes (mut Tree, Tree)
    let kernel = WireFunc::new(
        "kernel",
        vec!["mut Tree".into(), "Tree".into()],
        "unit",
        vec![],
        WireExpr::ConstUnit,
    );

    // Caller passes x and x.left (one is write, paths overlap because root is prefix)
    let caller = WireFunc::new(
        "caller",
        vec!["mut Tree".into()],
        "unit",
        vec![],
        WireExpr::Call(
            "kernel".into(),
            vec![
                WireExpr::Var(0),
                WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "left".into()),
            ],
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(kernel), WireDecl::Func(caller)]);
    let err = check_mvs_exclusivity(&module).unwrap_err();

    assert_eq!(err.error_code(), E0402_EXCLUSIVITY_VIOLATION);
}

#[test]
fn test_simultaneous_reads_allowed() {
    // Callee takes two non-mut parameters (Tree, Tree)
    let inspect = WireFunc::new(
        "inspect",
        vec!["Tree".into(), "Tree".into()],
        "unit",
        vec![],
        WireExpr::ConstUnit,
    );

    // Caller calls inspect with (x.left, x.left): simultaneous reads are completely allowed!
    let caller = WireFunc::new(
        "caller",
        vec!["Tree".into()],
        "unit",
        vec![],
        WireExpr::Call(
            "inspect".into(),
            vec![
                WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "left".into()),
                WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "left".into()),
            ],
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(inspect), WireDecl::Func(caller)]);
    let summary = check_mvs_exclusivity(&module).expect("Simultaneous reads must succeed");
    assert_eq!(summary.call_sites_verified, 1);
}

#[test]
fn test_immutable_let_assignment_rejected() {
    // let x = 10;
    // x = 20; // ERROR: E0403 immutable mutation
    let func = WireFunc::new(
        "bad_assign",
        vec![],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::ConstI64(10)),
            Box::new(WireExpr::AssignMut(
                0,
                Box::new(WireExpr::ConstI64(20)),
                Box::new(WireExpr::ConstUnit),
            )),
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(func)]);
    let err = check_mvs_exclusivity(&module).unwrap_err();

    match &err {
        MemoryError::ImmutableMutation { target_index, .. } => {
            assert_eq!(*target_index, 0);
        }
        other => panic!("Expected ImmutableMutation error, got: {:?}", other),
    }

    assert_eq!(err.error_code(), E0403_IMMUTABLE_MUTATION);
    let diag = err.to_diagnostic_graph();
    assert_eq!(diag.error_code, E0403_IMMUTABLE_MUTATION);
}

#[test]
fn test_mutable_let_mut_assignment_allowed() {
    // let mut x = 10;
    // x = 20; // Allowed!
    let func = WireFunc::new(
        "valid_assign",
        vec![],
        "unit",
        vec![],
        WireExpr::LetMut(
            Box::new(WireExpr::ConstI64(10)),
            Box::new(WireExpr::AssignMut(
                0,
                Box::new(WireExpr::ConstI64(20)),
                Box::new(WireExpr::ConstUnit),
            )),
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(func)]);
    let summary = check_mvs_exclusivity(&module).expect("LetMut assignment must succeed");
    assert_eq!(summary.assign_muts_verified, 1);
}
