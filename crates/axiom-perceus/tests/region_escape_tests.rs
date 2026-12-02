#![forbid(unsafe_code)]
#![allow(clippy::uninlined_format_args)]

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_perceus::error::{MemoryError, E0401_REGION_ESCAPE, E0406_UNDEFINED_REGION};
use axiom_perceus::region_escape::check_region_escape;

fn make_test_module(decls: Vec<WireDecl>) -> WireModule {
    WireModule {
        hash: [0u8; 32],
        decls,
    }
}

#[test]
fn test_scalar_immunity_extract_field_passes() {
    // reg r {
    //   let p = alloc_reg(r, Point, [10, 20]);
    //   p.x // Scalar field access: safe to return from region!
    // }
    let func = WireFunc::new(
        "get_x",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::RegionAlloc(
                    "r".into(),
                    "Point".into(),
                    vec![WireExpr::ConstI64(10), WireExpr::ConstI64(20)],
                )),
                Box::new(WireExpr::FieldAccess(
                    Box::new(WireExpr::Var(0)),
                    "x".into(),
                )),
            )),
        ),
    );

    let module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Point".into(),
            fields: vec![("x".into(), "i64".into()), ("y".into(), "i64".into())],
        },
        WireDecl::Func(func),
    ]);

    let res = check_region_escape(&module);
    assert!(res.is_ok(), "Expected scalar immunity to allow returning scalar field: {:?}", res);
    let summary = res.unwrap();
    assert_eq!(summary.regions_checked, 1);
    assert_eq!(summary.allocations_verified, 1);
}

#[test]
fn test_escape_vector_1_scope_tail_return_rejected() {
    // reg r {
    //   alloc_reg(r, Point, [1, 2]) // ESCAPE! Returning region allocation from region scope
    // }
    let func = WireFunc::new(
        "escape_tail",
        vec![],
        "Point",
        vec![],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::RegionAlloc(
                "r".into(),
                "Point".into(),
                vec![WireExpr::ConstI64(1), WireExpr::ConstI64(2)],
            )),
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(func)]);
    let err = check_region_escape(&module).unwrap_err();

    match &err {
        MemoryError::RegionEscape { region, location, .. } => {
            assert_eq!(region, "r");
            assert_eq!(location, "scope_exit");
        }
        other => panic!("Expected RegionEscape error, got: {:?}", other),
    }

    assert_eq!(err.error_code(), E0401_REGION_ESCAPE);
    let diag = err.to_diagnostic_graph();
    assert_eq!(diag.error_code, E0401_REGION_ESCAPE);
    assert_eq!(diag.status, "VERIFICATION_FAILED");
}

#[test]
fn test_escape_vector_2_function_ret_rejected() {
    // reg r {
    //   let p = alloc_reg(r, Point, [1, 2]);
    //   ret p; // ESCAPE! Explicit return of region value
    // }
    let func = WireFunc::new(
        "escape_ret",
        vec![],
        "Point",
        vec![],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::RegionAlloc(
                    "r".into(),
                    "Point".into(),
                    vec![WireExpr::ConstI64(1), WireExpr::ConstI64(2)],
                )),
                Box::new(WireExpr::Ret(Box::new(WireExpr::Var(0)))),
            )),
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(func)]);
    let err = check_region_escape(&module).unwrap_err();

    match &err {
        MemoryError::RegionEscape { region, location, .. } => {
            assert_eq!(region, "r");
            assert_eq!(location, "ret_statement");
        }
        other => panic!("Expected RegionEscape error, got: {:?}", other),
    }
}

#[test]
fn test_escape_vector_3_outer_assign_mut_rejected() {
    // let mut outer = Point { x: 0, y: 0 };
    // reg r {
    //   let local = alloc_reg(r, Point, [1, 2]);
    //   outer = local; // ESCAPE! Assigning region value to outer binding
    // }
    let func = WireFunc::new(
        "escape_assign",
        vec![],
        "unit",
        vec![],
        WireExpr::LetMut(
            Box::new(WireExpr::ConstUnit),
            Box::new(WireExpr::RegionScope(
                "r".into(),
                Box::new(WireExpr::Let(
                    Box::new(WireExpr::RegionAlloc(
                        "r".into(),
                        "Point".into(),
                        vec![WireExpr::ConstI64(1), WireExpr::ConstI64(2)],
                    )),
                    // In de Bruijn: local is 0, outer is 1
                    Box::new(WireExpr::AssignMut(
                        1,
                        Box::new(WireExpr::Var(0)),
                        Box::new(WireExpr::ConstUnit),
                    )),
                )),
            )),
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(func)]);
    let err = check_region_escape(&module).unwrap_err();

    match &err {
        MemoryError::RegionEscape { region, location, .. } => {
            assert_eq!(region, "r");
            assert_eq!(location, "assign_mut");
        }
        other => panic!("Expected RegionEscape error, got: {:?}", other),
    }
}

#[test]
fn test_escape_vector_4_heap_constructor_storage_rejected() {
    // reg r {
    //   let local = alloc_reg(r, Node, [1]);
    //   ctor_HeapContainer(local) // ESCAPE! Storing region value into heap constructor
    // }
    let func = WireFunc::new(
        "escape_heap_store",
        vec![],
        "HeapContainer",
        vec![],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::RegionAlloc(
                    "r".into(),
                    "Node".into(),
                    vec![WireExpr::ConstI64(1)],
                )),
                Box::new(WireExpr::DialectOp {
                    dialect: "core".into(),
                    op: "ctor_HeapContainer".into(),
                    args: vec![WireExpr::Var(0)],
                    attrs: vec![],
                }),
            )),
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(func)]);
    let err = check_region_escape(&module).unwrap_err();

    match &err {
        MemoryError::RegionEscape { region, location, .. } => {
            assert_eq!(region, "r");
            assert_eq!(location, "heap_constructor_storage");
        }
        other => panic!("Expected RegionEscape error, got: {:?}", other),
    }
}

#[test]
fn test_undefined_region_allocation_rejected() {
    // alloc_reg(undeclared_r, Point, [1, 2]) without reg undeclared_r scope
    let func = WireFunc::new(
        "bad_region",
        vec![],
        "unit",
        vec![],
        WireExpr::RegionAlloc(
            "undeclared_r".into(),
            "Point".into(),
            vec![WireExpr::ConstI64(1), WireExpr::ConstI64(2)],
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(func)]);
    let err = check_region_escape(&module).unwrap_err();

    match &err {
        MemoryError::UndefinedRegion { region, .. } => {
            assert_eq!(region, "undeclared_r");
        }
        other => panic!("Expected UndefinedRegion error, got: {:?}", other),
    }

    assert_eq!(err.error_code(), E0406_UNDEFINED_REGION);
}
