#![forbid(unsafe_code)]
#![allow(clippy::uninlined_format_args)]

//! Adversarial Stress-Test Suite for Milestone P2-M3a
//! Pass 1 (region_escape.rs) and Pass 2 (borrow.rs)
//!
//! Areas under challenge:
//! 1. Deeply nested and shadowed region scopes
//! 2. Indirect escapes through constructor arguments
//! 3. Scalar extraction immunity
//! 4. Borrow inference complex topologies (3-node mutual recursion, conditional store/return, foreign functions)
//! 5. Cyclic call graph termination

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_perceus::borrow::infer_borrow_parameters;
use axiom_perceus::error::{MemoryError, E0401_REGION_ESCAPE};
use axiom_perceus::region_escape::check_region_escape;

fn make_test_module(decls: Vec<WireDecl>) -> WireModule {
    WireModule {
        hash: [0u8; 32],
        decls,
    }
}

// ============================================================================
// 1. DEEPLY NESTED & SHADOWED REGION SCOPES
// ============================================================================

#[test]
fn test_deeply_nested_4_regions_inward_flow_allowed() {
    // 4 nested regions: r1 { r2 { r3 { r4 { ... } } } }
    // Allocating in r1 and passing into r4 constructor is safe because r1 outlives r4.
    let func = WireFunc::new(
        "nested_inward",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::RegionScope(
            "r1".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::RegionAlloc(
                    "r1".into(),
                    "Point".into(),
                    vec![WireExpr::ConstI64(1), WireExpr::ConstI64(2)],
                )),
                Box::new(WireExpr::RegionScope(
                    "r2".into(),
                    Box::new(WireExpr::RegionScope(
                        "r3".into(),
                        Box::new(WireExpr::RegionScope(
                            "r4".into(),
                            Box::new(WireExpr::Let(
                                // Storing r1 point into r4 container: r1 outlives r4, so safe!
                                Box::new(WireExpr::RegionAlloc(
                                    "r4".into(),
                                    "Container".into(),
                                    vec![WireExpr::Var(0)],
                                )),
                                Box::new(WireExpr::ConstI64(42)),
                            )),
                        )),
                    )),
                )),
            )),
        ),
    );

    let module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Point".into(),
            fields: vec![("x".into(), "i64".into()), ("y".into(), "i64".into())],
        },
        WireDecl::TypeDef {
            name: "Container".into(),
            fields: vec![("item".into(), "Point".into())],
        },
        WireDecl::Func(func),
    ]);

    let res = check_region_escape(&module);
    assert!(
        res.is_ok(),
        "Expected inward data flow across 4 nested regions to pass: {:?}",
        res
    );
}

#[test]
fn test_deeply_nested_4_regions_escape_to_outer_rejected() {
    // 4 nested regions: r1 { r2 { r3 { r4 { alloc in r4 escaping to r2 } } } }
    let func = WireFunc::new(
        "nested_outward_escape",
        vec![],
        "unit",
        vec![],
        WireExpr::RegionScope(
            "r1".into(),
            Box::new(WireExpr::RegionScope(
                "r2".into(),
                Box::new(WireExpr::LetMut(
                    Box::new(WireExpr::ConstUnit),
                    Box::new(WireExpr::RegionScope(
                        "r3".into(),
                        Box::new(WireExpr::RegionScope(
                            "r4".into(),
                            Box::new(WireExpr::Let(
                                Box::new(WireExpr::RegionAlloc(
                                    "r4".into(),
                                    "Point".into(),
                                    vec![WireExpr::ConstI64(1), WireExpr::ConstI64(2)],
                                )),
                                // Assign r4 alloc (var 0) to outer mut slot in r2 (var 1)
                                Box::new(WireExpr::AssignMut(
                                    1,
                                    Box::new(WireExpr::Var(0)),
                                    Box::new(WireExpr::ConstUnit),
                                )),
                            )),
                        )),
                    )),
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

    let err = check_region_escape(&module).unwrap_err();
    assert_eq!(err.error_code(), E0401_REGION_ESCAPE);
    match &err {
        MemoryError::RegionEscape { region, location, .. } => {
            assert_eq!(region, "r4");
            assert_eq!(location, "assign_mut");
        }
        other => panic!("Unexpected error: {:?}", other),
    }
}

#[test]
fn test_shadowed_region_assign_mut_soundness_gap() {
    // Challenge: Shadowed region name "r"
    // reg r {
    //   let mut slot = unit;
    //   reg r { // shadowed "r"!
    //     let inner_val = alloc_reg(r, Point, [1, 2]);
    //     slot = inner_val; // Assign inner region alloc to outer slot!
    //     unit
    //   }
    //   slot // Escaped inner "r" into outer scope!
    // }
    let func = WireFunc::new(
        "shadowed_escape",
        vec![],
        "unit",
        vec![],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::LetMut(
                Box::new(WireExpr::ConstUnit),
                Box::new(WireExpr::Block(vec![
                    WireExpr::RegionScope(
                        "r".into(),
                        Box::new(WireExpr::Let(
                            Box::new(WireExpr::RegionAlloc(
                                "r".into(),
                                "Point".into(),
                                vec![WireExpr::ConstI64(1), WireExpr::ConstI64(2)],
                            )),
                            Box::new(WireExpr::AssignMut(
                                1,
                                Box::new(WireExpr::Var(0)),
                                Box::new(WireExpr::ConstUnit),
                            )),
                        )),
                    ),
                    WireExpr::ConstUnit,
                ])),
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
    // If Pass 1 is sound with shadowing, it MUST reject storing an inner-r allocation into an outer-r variable.
    println!("DEBUG test_shadowed_region_assign_mut_soundness_gap: res = {:?}", res);
    assert!(
        res.is_err(),
        "CRITICAL SOUNDNESS GAP: Shadowed region allowed inner region allocation to escape into outer variable! Res: {:?}",
        res
    );
}

#[test]
fn test_shadowed_region_constructor_storage_soundness_gap() {
    // Challenge: 3 levels with shadowed outer name:
    // reg r1 {
    //   reg r2 {
    //     reg r1 {
    //       let inner_node = alloc_reg(r1, Point, [1, 2]);
    //       alloc_reg(r2, Container, [inner_node]) // storing inner r1 into r2!
    //     }
    //   }
    // }
    // When inner r1 exits, inner_node is deallocated, but r2 is still alive!
    let func = WireFunc::new(
        "shadowed_ctor_escape",
        vec![],
        "unit",
        vec![],
        WireExpr::RegionScope(
            "r1".into(),
            Box::new(WireExpr::RegionScope(
                "r2".into(),
                Box::new(WireExpr::RegionScope(
                    "r1".into(),
                    Box::new(WireExpr::Let(
                        Box::new(WireExpr::RegionAlloc(
                            "r1".into(),
                            "Point".into(),
                            vec![WireExpr::ConstI64(1), WireExpr::ConstI64(2)],
                        )),
                        Box::new(WireExpr::Block(vec![
                            WireExpr::RegionAlloc(
                                "r2".into(),
                                "Container".into(),
                                vec![WireExpr::Var(0)],
                            ),
                            WireExpr::ConstUnit,
                        ])),
                    )),
                )),
            )),
        ),
    );

    let module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Point".into(),
            fields: vec![("x".into(), "i64".into()), ("y".into(), "i64".into())],
        },
        WireDecl::TypeDef {
            name: "Container".into(),
            fields: vec![("item".into(), "Point".into())],
        },
        WireDecl::Func(func),
    ]);

    let res = check_region_escape(&module);
    println!("DEBUG test_shadowed_region_constructor_storage_soundness_gap: res = {:?}", res);
    assert!(
        res.is_err(),
        "CRITICAL SOUNDNESS GAP: Storing inner shadowed r1 into middle r2 was not rejected! Res: {:?}",
        res
    );
}

// ============================================================================
// 2. INDIRECT ESCAPES THROUGH CONSTRUCTOR ARGUMENTS
// ============================================================================

#[test]
fn test_indirect_escape_heap_constructor_arg_rejected() {
    // Storing region allocation into heap constructor
    let func = WireFunc::new(
        "heap_ctor_escape",
        vec![],
        "HeapBox",
        vec![],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::RegionAlloc(
                    "r".into(),
                    "Point".into(),
                    vec![WireExpr::ConstI64(1), WireExpr::ConstI64(2)],
                )),
                Box::new(WireExpr::DialectOp {
                    dialect: "core".into(),
                    op: "ctor_HeapBox".into(),
                    args: vec![WireExpr::Var(0)],
                    attrs: vec![],
                }),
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

    let err = check_region_escape(&module).unwrap_err();
    assert_eq!(err.error_code(), E0401_REGION_ESCAPE);
    match &err {
        MemoryError::RegionEscape { region, location, .. } => {
            assert_eq!(region, "r");
            assert_eq!(location, "heap_constructor_storage");
        }
        other => panic!("Unexpected error: {:?}", other),
    }
}

#[test]
fn test_indirect_escape_reused_cell_arg_rejected() {
    // Storing region allocation into a reused cell
    let func = WireFunc::new(
        "reuse_escape",
        vec![],
        "HeapBox",
        vec![],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::RegionAlloc(
                    "r".into(),
                    "Point".into(),
                    vec![WireExpr::ConstI64(1), WireExpr::ConstI64(2)],
                )),
                Box::new(WireExpr::Reuse(0, "HeapBox".into(), vec![WireExpr::Var(0)])),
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

    let err = check_region_escape(&module).unwrap_err();
    assert_eq!(err.error_code(), E0401_REGION_ESCAPE);
    match &err {
        MemoryError::RegionEscape { region, location, .. } => {
            assert_eq!(region, "r");
            assert_eq!(location, "heap_constructor_storage");
        }
        other => panic!("Unexpected error: {:?}", other),
    }
}

#[test]
fn test_indirect_escape_nested_region_in_heap_ctor_rejected() {
    // Storing region allocation into another region constructor, then storing that into heap constructor
    // reg r {
    //   let p = alloc_reg(r, Point, [1, 2]);
    //   let pair = alloc_reg(r, Pair, [p]);
    //   ctor_Heap(pair)
    // }
    let func = WireFunc::new(
        "nested_heap_escape",
        vec![],
        "HeapBox",
        vec![],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::RegionAlloc(
                    "r".into(),
                    "Point".into(),
                    vec![WireExpr::ConstI64(1), WireExpr::ConstI64(2)],
                )),
                Box::new(WireExpr::Let(
                    Box::new(WireExpr::RegionAlloc(
                        "r".into(),
                        "Pair".into(),
                        vec![WireExpr::Var(0)],
                    )),
                    Box::new(WireExpr::DialectOp {
                        dialect: "core".into(),
                        op: "ctor_HeapBox".into(),
                        args: vec![WireExpr::Var(0)],
                        attrs: vec![],
                    }),
                )),
            )),
        ),
    );

    let module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Point".into(),
            fields: vec![("x".into(), "i64".into()), ("y".into(), "i64".into())],
        },
        WireDecl::TypeDef {
            name: "Pair".into(),
            fields: vec![("p".into(), "Point".into())],
        },
        WireDecl::Func(func),
    ]);

    let err = check_region_escape(&module).unwrap_err();
    assert_eq!(err.error_code(), E0401_REGION_ESCAPE);
    match &err {
        MemoryError::RegionEscape { region, location, .. } => {
            assert_eq!(region, "r");
            assert_eq!(location, "heap_constructor_storage");
        }
        other => panic!("Unexpected error: {:?}", other),
    }
}

#[test]
fn test_indirect_escape_via_identity_call_soundness_gap() {
    // Challenge: Escaping region allocation via an identity helper function
    // fn id(x: Point) -> Point { x }
    // fn leak() -> Point {
    //   reg r {
    //     let p = alloc_reg(r, Point, [1, 2]);
    //     id(p) // Returns p, which escapes reg r!
    //   }
    // }
    let id_func = WireFunc::new(
        "id_point",
        vec!["Point".into()],
        "Point",
        vec![],
        WireExpr::Var(0),
    );

    let leak_func = WireFunc::new(
        "leak",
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
                Box::new(WireExpr::Call("id_point".into(), vec![WireExpr::Var(0)])),
            )),
        ),
    );

    let module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Point".into(),
            fields: vec![("x".into(), "i64".into()), ("y".into(), "i64".into())],
        },
        WireDecl::Func(id_func),
        WireDecl::Func(leak_func),
    ]);

    let res = check_region_escape(&module);
    println!("DEBUG test_indirect_escape_via_identity_call_soundness_gap: res = {:?}", res);
    assert!(
        res.is_err(),
        "CRITICAL SOUNDNESS GAP: Escaping region allocation via helper call id(p) was allowed! Res: {:?}",
        res
    );
}

// ============================================================================
// 3. SCALAR EXTRACTION IMMUNITY
// ============================================================================

#[test]
fn test_scalar_extraction_standard_field_passes() {
    // Standard field "val" extracted from region-allocated node
    let func = WireFunc::new(
        "get_val",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::RegionAlloc(
                    "r".into(),
                    "Node".into(),
                    vec![WireExpr::ConstI64(99)],
                )),
                Box::new(WireExpr::FieldAccess(
                    Box::new(WireExpr::Var(0)),
                    "val".into(),
                )),
            )),
        ),
    );

    let module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Node".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(func),
    ]);

    let res = check_region_escape(&module);
    assert!(res.is_ok(), "Scalar extraction of 'val' must pass: {:?}", res);
}

#[test]
fn test_scalar_extraction_custom_field_name_defect() {
    // Domain-specific scalar field "balance: i64" (NOT in hardcoded string list)
    let func = WireFunc::new(
        "get_balance",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::RegionAlloc(
                    "r".into(),
                    "Account".into(),
                    vec![WireExpr::ConstI64(5000)],
                )),
                Box::new(WireExpr::FieldAccess(
                    Box::new(WireExpr::Var(0)),
                    "balance".into(),
                )),
            )),
        ),
    );

    let module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Account".into(),
            fields: vec![("balance".into(), "i64".into())],
        },
        WireDecl::Func(func),
    ]);

    let res = check_region_escape(&module);
    println!("DEBUG test_scalar_extraction_custom_field_name_defect: res = {:?}", res);
    assert!(
        res.is_ok(),
        "DEFECT: Scalar immunity failed on valid primitive scalar field 'balance: i64'! Res: {:?}",
        res
    );
}

#[test]
fn test_scalar_extraction_nested_custom_field_defect() {
    // Extracting nested field: outer.inner.weight (where weight: i64 is primitive scalar)
    let func = WireFunc::new(
        "get_weight",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::RegionAlloc(
                    "r".into(),
                    "Inner".into(),
                    vec![WireExpr::ConstI64(75)],
                )),
                Box::new(WireExpr::Let(
                    Box::new(WireExpr::RegionAlloc(
                        "r".into(),
                        "Outer".into(),
                        vec![WireExpr::Var(0)],
                    )),
                    Box::new(WireExpr::FieldAccess(
                        Box::new(WireExpr::FieldAccess(
                            Box::new(WireExpr::Var(0)),
                            "inner".into(),
                        )),
                        "weight".into(),
                    )),
                )),
            )),
        ),
    );

    let module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Inner".into(),
            fields: vec![("weight".into(), "i64".into())],
        },
        WireDecl::TypeDef {
            name: "Outer".into(),
            fields: vec![("inner".into(), "Inner".into())],
        },
        WireDecl::Func(func),
    ]);

    let res = check_region_escape(&module);
    println!("DEBUG test_scalar_extraction_nested_custom_field_defect: res = {:?}", res);
    assert!(
        res.is_ok(),
        "DEFECT: Nested scalar extraction outer.inner.weight failed! Res: {:?}",
        res
    );
}

// ============================================================================
// 4. BORROW INFERENCE COMPLEX TOPOLOGIES
// ============================================================================

#[test]
fn test_borrow_3_node_cycle_all_readonly_converges() {
    // Deep 3-node cycle: f1(t) -> f2(t) -> f3(t) -> f1(t)
    // All read-only: should all infer [true]
    let f1 = WireFunc::new(
        "f1",
        vec!["Tree".into()],
        "i64",
        vec![],
        WireExpr::Call("f2".into(), vec![WireExpr::Var(0)]),
    );
    let f2 = WireFunc::new(
        "f2",
        vec!["Tree".into()],
        "i64",
        vec![],
        WireExpr::Call("f3".into(), vec![WireExpr::Var(0)]),
    );
    let f3 = WireFunc::new(
        "f3",
        vec!["Tree".into()],
        "i64",
        vec![],
        WireExpr::Call("f1".into(), vec![WireExpr::Var(0)]),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(f1),
        WireDecl::Func(f2),
        WireDecl::Func(f3),
    ]);

    let summary = infer_borrow_parameters(&mut module).expect("Inference failed");
    assert_eq!(summary.per_function_borrows["f1"], vec![true]);
    assert_eq!(summary.per_function_borrows["f2"], vec![true]);
    assert_eq!(summary.per_function_borrows["f3"], vec![true]);
}

#[test]
fn test_borrow_3_node_cycle_one_consumer_demotes_all() {
    // 3-node cycle: f1(t) -> f2(t) -> f3(t)
    // f3 conditionally returns t: Gamma(cond, t, f1(t))
    // Because f3 returns t in one branch, f3 must be owned, which cascades to demote f2 and f1!
    let f1 = WireFunc::new(
        "f1",
        vec!["Tree".into()],
        "Tree",
        vec![],
        WireExpr::Call("f2".into(), vec![WireExpr::Var(0)]),
    );
    let f2 = WireFunc::new(
        "f2",
        vec!["Tree".into()],
        "Tree",
        vec![],
        WireExpr::Call("f3".into(), vec![WireExpr::Var(0)]),
    );
    let f3 = WireFunc::new(
        "f3",
        vec!["Tree".into()],
        "Tree",
        vec![],
        WireExpr::Gamma(
            Box::new(WireExpr::ConstBool(true)),
            Box::new(WireExpr::Var(0)), // returns t!
            Box::new(WireExpr::Call("f1".into(), vec![WireExpr::Var(0)])),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(f1),
        WireDecl::Func(f2),
        WireDecl::Func(f3),
    ]);

    let summary = infer_borrow_parameters(&mut module).expect("Inference failed");
    assert_eq!(
        summary.per_function_borrows["f3"],
        vec![false],
        "f3 returns t -> owned"
    );
    assert_eq!(
        summary.per_function_borrows["f2"],
        vec![false],
        "f2 calls f3 with t -> demoted to owned"
    );
    assert_eq!(
        summary.per_function_borrows["f1"],
        vec![false],
        "f1 calls f2 with t -> demoted to owned"
    );
}

#[test]
fn test_borrow_conditional_store_in_gamma_demotes() {
    // fn cond_store(b: bool, t: Tree) -> Container
    // Params: 0 is b (bool), 1 is t (Tree)
    // De Bruijn: Var(0) is t (Tree), Var(1) is b (bool)
    // Gamma(cond = Var(1), then = ctor_Container(Var(0)), else = ctor_Empty)
    // One branch stores t into constructor -> t must be owned!
    let func = WireFunc::new(
        "cond_store",
        vec!["bool".into(), "Tree".into()],
        "Container",
        vec![],
        WireExpr::Gamma(
            Box::new(WireExpr::Var(1)), // b (bool)
            Box::new(WireExpr::DialectOp {
                dialect: "core".into(),
                op: "ctor_Container".into(),
                args: vec![WireExpr::Var(0)], // t (Tree)
                attrs: vec![],
            }),
            Box::new(WireExpr::DialectOp {
                dialect: "core".into(),
                op: "ctor_Empty".into(),
                args: vec![],
                attrs: vec![],
            }),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::TypeDef {
            name: "Container".into(),
            fields: vec![("tree".into(), "Tree".into())],
        },
        WireDecl::Func(func),
    ]);

    let summary = infer_borrow_parameters(&mut module).expect("Inference failed");
    assert_eq!(
        summary.per_function_borrows["cond_store"],
        vec![true, false],
        "Tree parameter (index 1) must be owned because stored in one Gamma branch; bool parameter (index 0) is borrowed"
    );
}

#[test]
fn test_borrow_conditional_both_readonly_in_gamma_infers_borrow() {
    // fn cond_read(b: bool, t: Tree) -> i64
    // Params: 0 is b (bool), 1 is t (Tree)
    // De Bruijn: Var(0) is t (Tree), Var(1) is b (bool)
    // Gamma(cond = Var(1), then = t.val, else = t.len)
    // Both branches read-only scalar accesses -> t must be borrowed!
    let func = WireFunc::new(
        "cond_read",
        vec!["bool".into(), "Tree".into()],
        "i64",
        vec![],
        WireExpr::Gamma(
            Box::new(WireExpr::Var(1)), // b (bool)
            Box::new(WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "val".into())),
            Box::new(WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "len".into())),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("val".into(), "i64".into()), ("len".into(), "i64".into())],
        },
        WireDecl::Func(func),
    ]);

    let summary = infer_borrow_parameters(&mut module).expect("Inference failed");
    assert_eq!(
        summary.per_function_borrows["cond_read"],
        vec![true, true],
        "Both branches read-only -> Tree parameter must be @borrow"
    );
}

#[test]
fn test_borrow_passing_to_foreign_function_demotes() {
    // fn call_foreign(t: Tree) -> i64 { foreign_fn(t) }
    // foreign_fn is not defined in module -> conservatively owned!
    let func = WireFunc::new(
        "call_foreign",
        vec!["Tree".into()],
        "i64",
        vec![],
        WireExpr::Call("foreign_fn".into(), vec![WireExpr::Var(0)]),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(func),
    ]);

    let summary = infer_borrow_parameters(&mut module).expect("Inference failed");
    assert_eq!(
        summary.per_function_borrows["call_foreign"],
        vec![false],
        "Passing to foreign callee must conservatively demote to owned"
    );
}

#[test]
fn test_borrow_custom_scalar_field_defect() {
    // fn get_balance(acc: Account) -> i64 { acc.balance }
    // Domain scalar field 'balance: i64' (not in hardcoded 13 names)
    // Since it's a read-only scalar extraction, acc SHOULD be @borrow (true)!
    let func = WireFunc::new(
        "get_balance",
        vec!["Account".into()],
        "i64",
        vec![],
        WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "balance".into()),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Account".into(),
            fields: vec![("balance".into(), "i64".into())],
        },
        WireDecl::Func(func),
    ]);

    let summary = infer_borrow_parameters(&mut module).expect("Inference failed");
    println!("DEBUG test_borrow_custom_scalar_field_defect: borrows = {:?}", summary.per_function_borrows["get_balance"]);
    assert_eq!(
        summary.per_function_borrows["get_balance"],
        vec![true],
        "DEFECT: Reading scalar field 'balance: i64' should infer @borrow, but inferred owned!"
    );
}

// ============================================================================
// 5. CYCLIC CALL GRAPH TERMINATION & FIXED-POINT SCALING
// ============================================================================

#[test]
fn test_borrow_clique_4_cyclic_termination() {
    // 4-node complete directed graph (each calls all other 3)
    // All read-only: must terminate quickly and infer all true
    let mut decls = vec![WireDecl::TypeDef {
        name: "Tree".into(),
        fields: vec![("val".into(), "i64".into())],
    }];

    for i in 0..4 {
        let calls: Vec<WireExpr> = (0..4)
            .filter(|&j| j != i)
            .map(|j| WireExpr::Call(format!("node_{j}"), vec![WireExpr::Var(0)]))
            .collect();
        let body = WireExpr::Block(calls);
        decls.push(WireDecl::Func(WireFunc::new(
            format!("node_{i}"),
            vec!["Tree".into()],
            "unit",
            vec![],
            body,
        )));
    }

    let mut module = make_test_module(decls);
    let summary = infer_borrow_parameters(&mut module).expect("Inference failed on clique");
    for i in 0..4 {
        assert_eq!(summary.per_function_borrows[&format!("node_{i}")], vec![true]);
    }
}

#[test]
fn test_borrow_figure_8_cyclic_termination_with_mixed_consumption() {
    // Figure-8 call graph:
    // Loop 1: a <-> b <-> c
    // Loop 2: c <-> d <-> e
    // Where e consumes parameter (stores into heap constructor)
    let a = WireFunc::new("a", vec!["Tree".into()], "unit", vec![], WireExpr::Call("b".into(), vec![WireExpr::Var(0)]));
    let b = WireFunc::new("b", vec!["Tree".into()], "unit", vec![], WireExpr::Call("c".into(), vec![WireExpr::Var(0)]));
    let c = WireFunc::new("c", vec!["Tree".into()], "unit", vec![], WireExpr::Block(vec![
        WireExpr::Call("a".into(), vec![WireExpr::Var(0)]),
        WireExpr::Call("d".into(), vec![WireExpr::Var(0)]),
    ]));
    let d = WireFunc::new("d", vec!["Tree".into()], "unit", vec![], WireExpr::Call("e".into(), vec![WireExpr::Var(0)]));
    let e = WireFunc::new("e", vec!["Tree".into()], "unit", vec![], WireExpr::Block(vec![
        WireExpr::DialectOp {
            dialect: "core".into(),
            op: "ctor_Box".into(),
            args: vec![WireExpr::Var(0)],
            attrs: vec![],
        },
        WireExpr::Call("c".into(), vec![WireExpr::Var(0)]),
    ]));

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(a),
        WireDecl::Func(b),
        WireDecl::Func(c),
        WireDecl::Func(d),
        WireDecl::Func(e),
    ]);

    let summary = infer_borrow_parameters(&mut module).expect("Inference failed on figure 8");
    // Since e consumes the parameter, through the figure-8 cycle all functions a, b, c, d, e must demote to false
    assert_eq!(summary.per_function_borrows["a"], vec![false]);
    assert_eq!(summary.per_function_borrows["b"], vec![false]);
    assert_eq!(summary.per_function_borrows["c"], vec![false]);
    assert_eq!(summary.per_function_borrows["d"], vec![false]);
    assert_eq!(summary.per_function_borrows["e"], vec![false]);
}
