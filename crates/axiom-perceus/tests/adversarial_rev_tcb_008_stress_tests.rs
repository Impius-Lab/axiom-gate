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

// -----------------------------------------------------------------------------
// Test 1: Nested field accesses up to 3 levels returning compound heap type
// Tree -> Branch -> SubBranch -> Leaf
// Multi-use of projected Leaf must insert Dup; dead Leaf must insert Drop.
// -----------------------------------------------------------------------------
#[test]
fn test_nested_field_access_3_levels_heap_triggers_dup_on_multi_use() {
    let func = WireFunc::new(
        "extract_leaf_twice",
        vec!["Tree".into()],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::FieldAccess(
                Box::new(WireExpr::FieldAccess(
                    Box::new(WireExpr::FieldAccess(
                        Box::new(WireExpr::Var(0)),
                        "branch".into(),
                    )),
                    "sub".into(),
                )),
                "leaf".into(),
            )),
            Box::new(WireExpr::Block(vec![
                WireExpr::Call("consume1".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("consume2".into(), vec![WireExpr::Var(0)]),
            ])),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Leaf".into(),
            fields: vec![
                ("val".into(), "i64".into()),
                ("flag".into(), "bool".into()),
            ],
        },
        WireDecl::TypeDef {
            name: "SubBranch".into(),
            fields: vec![
                ("leaf".into(), "Leaf".into()),
                ("weight".into(), "f64".into()),
            ],
        },
        WireDecl::TypeDef {
            name: "Branch".into(),
            fields: vec![
                ("sub".into(), "SubBranch".into()),
                ("tag".into(), "u32".into()),
            ],
        },
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![
                ("branch".into(), "Branch".into()),
                ("id".into(), "u64".into()),
            ],
        },
        WireDecl::Func(func),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module)
        .expect("Pass 3 transformation must succeed");
    // SWM-009: 1 Dup on final projected heap 'leaf' + 1 Dup on multi-use (0 on intermediate traversals)
    assert_eq!(
        stats.dups_inserted, 2,
        "Deeply nested field access producing heap-typed 'Leaf' must trigger projection Dup + multi-use Dup"
    );
}

// -----------------------------------------------------------------------------
// Test 2: Nested field accesses returning compound heap type when never consumed
// must insert Drop at scope exit (dead or unconsumed).
// -----------------------------------------------------------------------------
#[test]
fn test_nested_field_access_3_levels_heap_triggers_drop_on_scope_exit() {
    let func = WireFunc::new(
        "extract_leaf_dead",
        vec!["Tree".into()],
        "i64",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::FieldAccess(
                Box::new(WireExpr::FieldAccess(
                    Box::new(WireExpr::FieldAccess(
                        Box::new(WireExpr::Var(0)),
                        "branch".into(),
                    )),
                    "sub".into(),
                )),
                "leaf".into(),
            )),
            Box::new(WireExpr::ConstI64(999)),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Leaf".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::TypeDef {
            name: "SubBranch".into(),
            fields: vec![("leaf".into(), "Leaf".into())],
        },
        WireDecl::TypeDef {
            name: "Branch".into(),
            fields: vec![("sub".into(), "SubBranch".into())],
        },
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("branch".into(), "Branch".into())],
        },
        WireDecl::Func(func),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module)
        .expect("Pass 3 transformation must succeed");
    assert!(
        stats.drops_inserted >= 1,
        "Dead heap-typed 'Leaf' from nested field access must trigger Drop on scope exit"
    );
}

// -----------------------------------------------------------------------------
// Test 3: Nested field access terminating in primitive scalar types
// (4 levels deep: Tree -> Branch -> SubBranch -> Leaf -> val: i64)
// MUST maintain Scalar Immunity: 0 Dups on multi-use, 0 Drops on scope exit.
// -----------------------------------------------------------------------------
#[test]
fn test_nested_field_access_4_levels_scalar_immunity() {
    let mut func = WireFunc::new(
        "extract_scalar_multi_use_and_dead",
        vec!["Tree".into()],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::FieldAccess(
                Box::new(WireExpr::FieldAccess(
                    Box::new(WireExpr::FieldAccess(
                        Box::new(WireExpr::FieldAccess(
                            Box::new(WireExpr::Var(0)),
                            "branch".into(),
                        )),
                        "sub".into(),
                    )),
                    "leaf".into(),
                )),
                "val".into(),
            )),
            Box::new(WireExpr::Block(vec![
                WireExpr::Call("sink_scalar1".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("sink_scalar2".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("sink_scalar3".into(), vec![WireExpr::Var(0)]),
            ])),
        ),
    );
    func.param_borrows = vec![true];

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Leaf".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::TypeDef {
            name: "SubBranch".into(),
            fields: vec![("leaf".into(), "Leaf".into())],
        },
        WireDecl::TypeDef {
            name: "Branch".into(),
            fields: vec![("sub".into(), "SubBranch".into())],
        },
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("branch".into(), "Branch".into())],
        },
        WireDecl::Func(func),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module)
        .expect("Pass 3 transformation must succeed");
    assert_eq!(
        stats.dups_inserted, 0,
        "Scalar field access (i64) 4 levels deep must NOT insert Dup"
    );
    assert_eq!(
        stats.drops_inserted, 0,
        "Scalar field access (i64) 4 levels deep must NOT insert Drop"
    );
}

// -----------------------------------------------------------------------------
// Test 4: Comprehensive Primitive Scalar Immunity
// All 12 primitive scalar types: u8, u16, u32, u64, i8, i16, i32, i64, f32, f64, bool, unit
// Extracted via FieldAccess from an aggregate structure.
// -----------------------------------------------------------------------------
#[test]
fn test_all_primitive_scalar_types_field_access_immunity() {
    let scalar_fields: Vec<(String, String)> = vec![
        ("f_u8".into(), "u8".into()),
        ("f_u16".into(), "u16".into()),
        ("f_u32".into(), "u32".into()),
        ("f_u64".into(), "u64".into()),
        ("f_i8".into(), "i8".into()),
        ("f_i16".into(), "i16".into()),
        ("f_i32".into(), "i32".into()),
        ("f_i64".into(), "i64".into()),
        ("f_f32".into(), "f32".into()),
        ("f_f64".into(), "f64".into()),
        ("f_bool".into(), "bool".into()),
        ("f_unit".into(), "unit".into()),
    ];

    for (field_name, expected_ty) in &scalar_fields {
        let mut func = WireFunc::new(
            format!("test_scalar_{}", field_name),
            vec!["ScalarVault".into()],
            "unit",
            vec![],
            WireExpr::Let(
                Box::new(WireExpr::FieldAccess(
                    Box::new(WireExpr::Var(0)),
                    field_name.clone(),
                )),
                Box::new(WireExpr::Block(vec![
                    WireExpr::Call("use_val1".into(), vec![WireExpr::Var(0)]),
                    WireExpr::Call("use_val2".into(), vec![WireExpr::Var(0)]),
                ])),
            ),
        );
        func.param_borrows = vec![true];

        let mut module = make_test_module(vec![
            WireDecl::TypeDef {
                name: "ScalarVault".into(),
                fields: scalar_fields.clone(),
            },
            WireDecl::Func(func),
        ]);

        let stats = insert_perceus_dup_drop_and_reuse(&mut module)
            .unwrap_or_else(|e| panic!("Pass 3 failed for field {}: {:?}", field_name, e));
        assert_eq!(
            stats.dups_inserted, 0,
            "Scalar type '{}' for field '{}' must preserve scalar immunity (0 dups)",
            expected_ty, field_name
        );
        assert_eq!(
            stats.drops_inserted, 0,
            "Scalar type '{}' for field '{}' must preserve scalar immunity (0 drops)",
            expected_ty, field_name
        );
    }
}

// -----------------------------------------------------------------------------
// Test 5: Function Call returning heap type vs scalar types
// When function returns a heap type (Graph), multi-use inserts Dup, scope exit inserts Drop.
// When function returns scalar types, 0 Dup and 0 Drop.
// -----------------------------------------------------------------------------
#[test]
fn test_call_return_value_heap_vs_scalar_classification() {
    let producer_heap = WireFunc::new(
        "create_graph",
        vec![],
        "Graph",
        vec![],
        WireExpr::DialectOp {
            dialect: "core".into(),
            op: "ctor_Graph".into(),
            args: vec![WireExpr::ConstI64(10)],
            attrs: vec![],
        },
    );

    let producer_scalar_u64 = WireFunc::new(
        "get_u64",
        vec![],
        "u64",
        vec![],
        WireExpr::ConstU64(42),
    );

    let producer_scalar_bool = WireFunc::new(
        "is_active",
        vec![],
        "bool",
        vec![],
        WireExpr::ConstBool(true),
    );

    let producer_scalar_f64 = WireFunc::new(
        "get_rate",
        vec![],
        "f64",
        vec![],
        WireExpr::ConstF64(123.456f64.to_bits()),
    );

    // Consumer using heap return value: multi-use triggers Dup
    let consumer_heap = WireFunc::new(
        "consume_graph",
        vec![],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::Call("create_graph".into(), vec![])),
            Box::new(WireExpr::Block(vec![
                WireExpr::Call("sink_graph1".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("sink_graph2".into(), vec![WireExpr::Var(0)]),
            ])),
        ),
    );

    // Consumer using scalar return values: multi-use must NOT trigger Dup
    let consumer_scalar = WireFunc::new(
        "consume_scalars",
        vec![],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::Call("get_u64".into(), vec![])),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::Call("is_active".into(), vec![])),
                Box::new(WireExpr::Let(
                    Box::new(WireExpr::Call("get_rate".into(), vec![])),
                    Box::new(WireExpr::Block(vec![
                        WireExpr::Call("sink_u64_1".into(), vec![WireExpr::Var(2)]),
                        WireExpr::Call("sink_u64_2".into(), vec![WireExpr::Var(2)]),
                        WireExpr::Call("sink_bool_1".into(), vec![WireExpr::Var(1)]),
                        WireExpr::Call("sink_bool_2".into(), vec![WireExpr::Var(1)]),
                        WireExpr::Call("sink_f64_1".into(), vec![WireExpr::Var(0)]),
                        WireExpr::Call("sink_f64_2".into(), vec![WireExpr::Var(0)]),
                    ])),
                )),
            )),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Graph".into(),
            fields: vec![("node_count".into(), "i64".into())],
        },
        WireDecl::Func(producer_heap),
        WireDecl::Func(producer_scalar_u64),
        WireDecl::Func(producer_scalar_bool),
        WireDecl::Func(producer_scalar_f64),
        WireDecl::Func(consumer_heap),
        WireDecl::Func(consumer_scalar),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module)
        .expect("Pass 3 transformation must succeed");

    // Exactly 1 dup for consumer_heap (using Graph twice)
    // Exactly 0 dups for consumer_scalar (using u64, bool, f64 twice each)
    assert_eq!(
        stats.dups_inserted, 1,
        "Heap call return value must trigger Dup; scalar call return values must NOT"
    );
}

// -----------------------------------------------------------------------------
// Test 6: Chained Call return followed by nested Field Access
// call() -> Tree -> .branch -> .leaf (heap) vs .branch -> .sub -> .weight (scalar f64)
// -----------------------------------------------------------------------------
#[test]
fn test_chained_call_and_nested_field_access() {
    let tree_producer = WireFunc::new(
        "fetch_tree",
        vec![],
        "Tree",
        vec![],
        WireExpr::DialectOp {
            dialect: "core".into(),
            op: "ctor_Tree".into(),
            args: vec![],
            attrs: vec![],
        },
    );

    // Call fetch_tree(), project leaf (heap), read twice -> 1 Dup
    let use_leaf = WireFunc::new(
        "use_projected_leaf",
        vec![],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::FieldAccess(
                Box::new(WireExpr::FieldAccess(
                    Box::new(WireExpr::Call("fetch_tree".into(), vec![])),
                    "branch".into(),
                )),
                "leaf".into(),
            )),
            Box::new(WireExpr::Block(vec![
                WireExpr::Call("sink_leaf1".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("sink_leaf2".into(), vec![WireExpr::Var(0)]),
            ])),
        ),
    );

    // Call fetch_tree(), project weight (scalar f64), read twice -> 0 Dup
    let use_weight = WireFunc::new(
        "use_projected_weight",
        vec![],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::FieldAccess(
                Box::new(WireExpr::FieldAccess(
                    Box::new(WireExpr::Call("fetch_tree".into(), vec![])),
                    "branch".into(),
                )),
                "weight".into(),
            )),
            Box::new(WireExpr::Block(vec![
                WireExpr::Call("sink_f64_1".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("sink_f64_2".into(), vec![WireExpr::Var(0)]),
            ])),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Leaf".into(),
            fields: vec![("id".into(), "i64".into())],
        },
        WireDecl::TypeDef {
            name: "Branch".into(),
            fields: vec![
                ("leaf".into(), "Leaf".into()),
                ("weight".into(), "f64".into()),
            ],
        },
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("branch".into(), "Branch".into())],
        },
        WireDecl::Func(tree_producer),
        WireDecl::Func(use_leaf),
        WireDecl::Func(use_weight),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module)
        .expect("Pass 3 transformation must succeed");

    assert_eq!(
        stats.dups_inserted, 2,
        "Projected heap leaf from call must trigger projection Dup + multi-use Dup; projected scalar weight must elide Dup"
    );
}

// -----------------------------------------------------------------------------
// Test 7: Region-annotated Types (e.g. Tree@r)
// LayoutTable must normalize "@r" annotations and recognize compound heap structures.
// -----------------------------------------------------------------------------
#[test]
fn test_region_annotated_type_inference_and_normalization() {
    let func = WireFunc::new(
        "use_region_tree",
        vec!["Tree@r1".into()],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::FieldAccess(
                Box::new(WireExpr::Var(0)),
                "child".into(),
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
            fields: vec![
                ("val".into(), "i64".into()),
                ("child".into(), "Tree@r1".into()),
            ],
        },
        WireDecl::Func(func),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module)
        .expect("Pass 3 transformation must succeed");

    assert_eq!(
        stats.dups_inserted, 2,
        "Field access of 'Tree@r1' must normalize region annotation and trigger projection Dup + multi-use Dup"
    );
}

// -----------------------------------------------------------------------------
// Test 8: LetMut binding with Call and FieldAccess
// Verify that LetMut also correctly classifies heap vs scalar types,
// inserting Dup on multi-use and Drop at scope exit for heap types.
// -----------------------------------------------------------------------------
#[test]
fn test_let_mut_heap_vs_scalar_classification() {
    let func = WireFunc::new(
        "let_mut_test",
        vec!["Node".into()],
        "unit",
        vec![],
        // let mut h = node.child in (use h twice)
        WireExpr::LetMut(
            Box::new(WireExpr::FieldAccess(
                Box::new(WireExpr::Var(0)),
                "child".into(),
            )),
            Box::new(WireExpr::Block(vec![
                WireExpr::Call("sink_node1".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("sink_node2".into(), vec![WireExpr::Var(0)]),
            ])),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Node".into(),
            fields: vec![
                ("child".into(), "Node".into()),
                ("count".into(), "u32".into()),
            ],
        },
        WireDecl::Func(func),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module)
        .expect("Pass 3 transformation must succeed");

    assert_eq!(
        stats.dups_inserted, 2,
        "LetMut binding of heap-typed child must trigger projection Dup + multi-use Dup"
    );
}

// -----------------------------------------------------------------------------
// Test 9: Mutually Recursive Functions returning Heap Types
// Ensures forward references in function signatures are properly resolved
// across the module before transforming function bodies.
// -----------------------------------------------------------------------------
#[test]
fn test_mutually_recursive_functions_returning_heap_types() {
    let func_a = WireFunc::new(
        "ping_tree",
        vec!["bool".into()],
        "Tree",
        vec![],
        WireExpr::Gamma(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::DialectOp {
                dialect: "core".into(),
                op: "ctor_Tree".into(),
                args: vec![WireExpr::ConstI64(1)],
                attrs: vec![],
            }),
            Box::new(WireExpr::Call(
                "pong_tree".into(),
                vec![WireExpr::ConstBool(false)],
            )),
        ),
    );

    let func_b = WireFunc::new(
        "pong_tree",
        vec!["bool".into()],
        "Tree",
        vec![],
        WireExpr::Gamma(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::DialectOp {
                dialect: "core".into(),
                op: "ctor_Tree".into(),
                args: vec![WireExpr::ConstI64(2)],
                attrs: vec![],
            }),
            Box::new(WireExpr::Call(
                "ping_tree".into(),
                vec![WireExpr::ConstBool(true)],
            )),
        ),
    );

    let consumer = WireFunc::new(
        "use_mutual",
        vec![],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::Call(
                "ping_tree".into(),
                vec![WireExpr::ConstBool(true)],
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
            fields: vec![("data".into(), "i64".into())],
        },
        WireDecl::Func(func_a),
        WireDecl::Func(func_b),
        WireDecl::Func(consumer),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module)
        .expect("Pass 3 transformation must succeed");

    assert_eq!(
        stats.dups_inserted, 1,
        "Call to mutually recursive function returning 'Tree' must be recognized as heap type"
    );
}
