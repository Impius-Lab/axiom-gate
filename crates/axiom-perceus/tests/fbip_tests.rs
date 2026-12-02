#![forbid(unsafe_code)]
#![allow(clippy::uninlined_format_args)]

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_perceus::fbip::insert_perceus_dup_drop_and_reuse;

fn make_test_module(decls: Vec<WireDecl>) -> WireModule {
    WireModule {
        hash: [0u8; 32],
        decls,
    }
}

#[test]
fn test_multi_use_owned_variable_inserts_dup() {
    // let x = ctor_Tree([10]) in
    // Block([Call("use1", [x]), Call("use2", [x]), Call("use3", [x])])
    // 3 uses of owned heap variable x -> exactly 2 Dup operations inserted!
    let func = WireFunc::new(
        "multi_use",
        vec![],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::DialectOp {
                dialect: "core".into(),
                op: "ctor_Tree".into(),
                args: vec![WireExpr::ConstI64(10)],
                attrs: vec![],
            }),
            Box::new(WireExpr::Block(vec![
                WireExpr::Call("use1".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("use2".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("use3".into(), vec![WireExpr::Var(0)]),
            ])),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(func),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module).expect("Pass 3 failed");
    assert_eq!(stats.dups_inserted, 2, "Expected exactly 2 dups for 3 uses of owned variable");
}

#[test]
fn test_scalar_multi_use_elides_dup() {
    // let x = 42 (scalar) in Block([use1(x), use2(x), use3(x)])
    // Scalars have 0 RC overhead: 0 Dups inserted!
    let func = WireFunc::new(
        "scalar_multi_use",
        vec![],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::ConstI64(42)),
            Box::new(WireExpr::Block(vec![
                WireExpr::Call("use1".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("use2".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("use3".into(), vec![WireExpr::Var(0)]),
            ])),
        ),
    );

    let mut module = make_test_module(vec![WireDecl::Func(func)]);
    let stats = insert_perceus_dup_drop_and_reuse(&mut module).expect("Pass 3 failed");
    assert_eq!(stats.dups_inserted, 0, "Scalars must not have dups inserted");
}

#[test]
fn test_dead_on_arrival_let_binding_inserts_drop() {
    // let x = ctor_Tree([10]) in 42
    // x is an owned heap cell and is never used in body -> Drop(0) inserted
    let func = WireFunc::new(
        "dead_binding",
        vec![],
        "i64",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::DialectOp {
                dialect: "core".into(),
                op: "ctor_Tree".into(),
                args: vec![WireExpr::ConstI64(10)],
                attrs: vec![],
            }),
            Box::new(WireExpr::ConstI64(42)),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(func),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module).expect("Pass 3 failed");
    assert!(stats.drops_inserted >= 1, "Expected Drop inserted for dead binding");
}

#[test]
fn test_gamma_branch_balancing_inserts_compensating_drop() {
    // fn branch_balance(cond: bool, t: Tree) -> i64 {
    //   if cond then t.val else 0
    // }
    // Parameter t is used in then_arm, but unused in else_arm!
    // Symmetrical branch balancing must insert compensating Drop(t) in else_arm.
    let func = WireFunc::new(
        "branch_balance",
        vec!["bool".into(), "Tree".into()],
        "i64",
        vec![],
        WireExpr::Gamma(
            Box::new(WireExpr::Var(1)), // cond
            Box::new(WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "val".into())),
            Box::new(WireExpr::ConstI64(0)),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(func),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module).expect("Pass 3 failed");
    assert!(
        stats.compensating_drops_inserted >= 1,
        "Expected compensating drop in else branch"
    );
}

#[test]
fn test_constructor_reuse_pairing() {
    // Block([
    //   Drop(0),
    //   ctor_Tree([42])
    // ])
    // Matching deallocation and constructor allocation -> rewrites to DropReuse -> Reuse
    let func = WireFunc::new(
        "reuse_pair",
        vec!["Tree".into()],
        "Tree",
        vec![],
        WireExpr::Block(vec![
            WireExpr::Drop(0),
            WireExpr::DialectOp {
                dialect: "core".into(),
                op: "ctor_Tree".into(),
                args: vec![WireExpr::ConstI64(42)],
                attrs: vec![],
            },
        ]),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(func),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module).expect("Pass 3 failed");
    assert_eq!(stats.reuse_pairs_formed, 1, "Expected 1 reuse pair formed");

    if let WireDecl::Func(f) = &module.decls[1] {
        if let WireExpr::Block(stmts) = &f.body {
            assert!(
                stmts.iter().any(|s| matches!(s, WireExpr::DropReuse(_))),
                "Expected DropReuse in body: {:?}",
                stmts
            );
            assert!(
                stmts.iter().any(|s| matches!(s, WireExpr::Reuse(_, _, _))),
                "Expected Reuse in body: {:?}",
                stmts
            );
        } else {
            panic!("Expected block body");
        }
    }
}

#[test]
fn test_rev_tcb_008_field_access_heap_type_triggers_dup_on_multi_use() {
    // REV-TCB-008: Verify that FieldAccess returning a compound heap type (Tree)
    // is correctly classified as VarKind::OwnedHeap, triggering Dup on multiple uses.
    let func = WireFunc::new(
        "read_child_twice",
        vec!["Node".into()],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::FieldAccess(
                Box::new(WireExpr::Var(0)),
                "child".into(),
            )),
            Box::new(WireExpr::Block(vec![
                WireExpr::Call("consume1".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("consume2".into(), vec![WireExpr::Var(0)]),
            ])),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Node".into(),
            fields: vec![
                ("val".into(), "i64".into()),
                ("child".into(), "Node".into()),
            ],
        },
        WireDecl::Func(func),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module).expect("Pass 3 failed");
    // SWM-009: 1 Dup on projected heap handle `node.child` + 1 Dup on multi-use of `child` = 2
    assert_eq!(
        stats.dups_inserted, 2,
        "Field access of heap-typed field 'child' must trigger projection Dup + multi-use Dup"
    );
}

#[test]
fn test_rev_tcb_008_field_access_heap_type_triggers_drop_on_scope_exit() {
    // REV-TCB-008: Verify that FieldAccess returning a compound heap type (Node)
    // inserts a Drop at scope exit when bound and never consumed.
    let func = WireFunc::new(
        "read_child_dead",
        vec!["Node".into()],
        "i64",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::FieldAccess(
                Box::new(WireExpr::Var(0)),
                "child".into(),
            )),
            Box::new(WireExpr::ConstI64(42)),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Node".into(),
            fields: vec![
                ("val".into(), "i64".into()),
                ("child".into(), "Node".into()),
            ],
        },
        WireDecl::Func(func),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module).expect("Pass 3 failed");
    assert!(
        stats.drops_inserted >= 1,
        "Unconsumed heap value from field access must trigger Drop"
    );
}

#[test]
fn test_rev_tcb_008_call_result_heap_type_triggers_dup_and_drop() {
    // REV-TCB-008: Verify that Call returning a compound heap type (Tree)
    // looks up return type in signatures and correctly triggers Dup.
    let producer_func = WireFunc::new(
        "make_tree",
        vec![],
        "Tree",
        vec![],
        WireExpr::DialectOp {
            dialect: "core".into(),
            op: "ctor_Tree".into(),
            args: vec![WireExpr::ConstI64(99)],
            attrs: vec![],
        },
    );

    let consumer_func = WireFunc::new(
        "use_tree_twice",
        vec![],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::Call("make_tree".into(), vec![])),
            Box::new(WireExpr::Block(vec![
                WireExpr::Call("sink1".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("sink2".into(), vec![WireExpr::Var(0)]),
            ])),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(producer_func),
        WireDecl::Func(consumer_func),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module).expect("Pass 3 failed");
    assert_eq!(
        stats.dups_inserted, 1,
        "Call returning heap type 'Tree' must trigger Dup on multi-use"
    );
}

#[test]
fn test_rev_tcb_008_gamma_heap_type_inference_triggers_dup() {
    // REV-TCB-008: Verify that Gamma conditional returning heap type
    // correctly triggers Dup when its result is bound and multi-used.
    let func = WireFunc::new(
        "gamma_tree",
        vec!["bool".into()],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::Gamma(
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::DialectOp {
                    dialect: "core".into(),
                    op: "ctor_Tree".into(),
                    args: vec![WireExpr::ConstI64(1)],
                    attrs: vec![],
                }),
                Box::new(WireExpr::DialectOp {
                    dialect: "core".into(),
                    op: "ctor_Tree".into(),
                    args: vec![WireExpr::ConstI64(2)],
                    attrs: vec![],
                }),
            )),
            Box::new(WireExpr::Block(vec![
                WireExpr::Call("sink1".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("sink2".into(), vec![WireExpr::Var(0)]),
            ])),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(func),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module).expect("Pass 3 failed");
    assert_eq!(
        stats.dups_inserted, 1,
        "Gamma producing heap type 'Tree' must trigger Dup on multi-use"
    );
}

#[test]
fn test_rev_tcb_008_scalar_field_access_remains_scalar_immunity() {
    // REV-TCB-008: Verify scalar immunity: FieldAccess of a scalar field (i64)
    // is correctly classified as VarKind::Scalar and elides Dup!
    let func = WireFunc::new(
        "read_scalar_field_twice",
        vec!["Node".into()],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::FieldAccess(
                Box::new(WireExpr::Var(0)),
                "val".into(),
            )),
            Box::new(WireExpr::Block(vec![
                WireExpr::Call("sink1".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("sink2".into(), vec![WireExpr::Var(0)]),
            ])),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Node".into(),
            fields: vec![
                ("val".into(), "i64".into()),
                ("child".into(), "Node".into()),
            ],
        },
        WireDecl::Func(func),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module).expect("Pass 3 failed");
    assert_eq!(
        stats.dups_inserted, 0,
        "Scalar field access must NOT insert Dup (Scalar Immunity)"
    );
}
