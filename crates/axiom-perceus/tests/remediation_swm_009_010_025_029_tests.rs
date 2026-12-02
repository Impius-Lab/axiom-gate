#![forbid(unsafe_code)]

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_perceus::borrow::infer_borrow_parameters;
use axiom_perceus::error::{
    MemoryError, E0401_REGION_ESCAPE, E0402_EXCLUSIVITY_VIOLATION, E0404_BORROW_VIOLATION,
};
use axiom_perceus::exclusivity::check_mvs_exclusivity;
use axiom_perceus::fbip::{insert_perceus_dup_drop_and_reuse, LayoutTable};
use axiom_perceus::pipeline::run_memory_passes;
use axiom_perceus::region_escape::check_region_escape;

fn make_module(decls: Vec<WireDecl>) -> WireModule {
    WireModule {
        hash: [0xAB; 32],
        decls,
    }
}

#[test]
fn test_swm_009_consuming_heap_field_projection_inserts_dup_while_borrowed_elides() {
    // 1. Consuming let projection: `let tmp = parent.child in 0` -> 1 projection Dup!
    let mut f_consuming = WireFunc::new(
        "proj_let",
        vec!["Box".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Let(
            Box::new(WireExpr::FieldAccess(
                Box::new(WireExpr::Var(0)),
                "child".into(),
            )),
            Box::new(WireExpr::ConstI64(0)),
        ),
    );
    f_consuming.param_borrows = vec![true];

    // 2. Non-consuming borrowed projection: `parent.child.val` -> 0 Dups!
    let mut f_non_consuming = WireFunc::new(
        "proj_read_scalar",
        vec!["Box".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::FieldAccess(
            Box::new(WireExpr::FieldAccess(
                Box::new(WireExpr::Var(0)),
                "child".into(),
            )),
            "val".into(),
        ),
    );
    f_non_consuming.param_borrows = vec![true];

    let mut m1 = make_module(vec![
        WireDecl::TypeDef {
            name: "Leaf".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::TypeDef {
            name: "Box".into(),
            fields: vec![("child".into(), "Leaf".into())],
        },
        WireDecl::Func(f_consuming),
    ]);
    let stats1 = insert_perceus_dup_drop_and_reuse(&mut m1).unwrap();
    assert_eq!(stats1.dups_inserted, 1, "Consuming heap FieldAccess must emit 1 Dup");
    assert_eq!(stats1.drops_inserted, 1, "Dead projected binding `tmp` must emit 1 Drop");

    let mut m2 = make_module(vec![
        WireDecl::TypeDef {
            name: "Leaf".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::TypeDef {
            name: "Box".into(),
            fields: vec![("child".into(), "Leaf".into())],
        },
        WireDecl::Func(f_non_consuming),
    ]);
    let stats2 = insert_perceus_dup_drop_and_reuse(&mut m2).unwrap();
    assert_eq!(stats2.dups_inserted, 0, "Non-consuming chained projection must emit 0 Dups");
    assert_eq!(stats2.drops_inserted, 0, "Borrowed read-only projection must emit 0 Drops");
}

#[test]
fn test_swm_010_drop_disqualifies_borrow_and_explicit_borrow_violation_returns_e0404() {
    // 1. `fn sink(x: Node) -> unit { drop(x) }` must infer owned (`false`), NEVER `@borrow`
    let sink = WireFunc::new(
        "sink",
        vec!["Node".into()],
        "unit",
        vec![],
        WireExpr::Drop(0),
    );
    let caller = WireFunc::new(
        "caller",
        vec!["Node".into()],
        "i64",
        vec![],
        WireExpr::Block(vec![
            WireExpr::Call("sink".into(), vec![WireExpr::Var(0)]),
            WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "val".into()),
        ]),
    );
    let mut mod_drop = make_module(vec![
        WireDecl::TypeDef {
            name: "Node".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(sink),
        WireDecl::Func(caller),
    ]);
    let summary = infer_borrow_parameters(&mut mod_drop).unwrap();
    assert_eq!(summary.per_function_borrows["sink"], vec![false]);
    assert_eq!(summary.per_function_borrows["caller"], vec![false]);

    // 2. Explicit `@borrow` (`param_borrows = [true]`) on escaping return must fail with E0404
    let mut bad_ret = WireFunc::new(
        "bad_ret",
        vec!["Node".into()],
        "Node",
        vec![],
        WireExpr::Var(0),
    );
    bad_ret.param_borrows = vec![true];
    let mut mod_bad_ret = make_module(vec![
        WireDecl::TypeDef {
            name: "Node".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(bad_ret),
    ]);
    let err = infer_borrow_parameters(&mut mod_bad_ret).unwrap_err();
    assert_eq!(err.error_code(), E0404_BORROW_VIOLATION);
    assert!(matches!(err, MemoryError::BorrowViolation { param_index: 0, .. }));

    // 3. Explicit `@borrow` (`param_borrows = [true]`) on explicit Drop must also fail with E0404
    let mut bad_drop = WireFunc::new(
        "bad_drop",
        vec!["Node".into()],
        "unit",
        vec![],
        WireExpr::Drop(0),
    );
    bad_drop.param_borrows = vec![true];
    let mut mod_bad_drop = make_module(vec![
        WireDecl::TypeDef {
            name: "Node".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(bad_drop),
    ]);
    let err_drop = infer_borrow_parameters(&mut mod_bad_drop).unwrap_err();
    assert_eq!(err_drop.error_code(), E0404_BORROW_VIOLATION);
}

#[test]
fn test_swm_025_and_swm_027_region_alloc_not_reused_and_layout_field_count_checked() {
    let module = make_module(vec![
        WireDecl::TypeDef {
            name: "Triple16".into(),
            fields: vec![
                ("a".into(), "u64".into()),
                ("b".into(), "u32".into()),
                ("c".into(), "u32".into()),
            ],
        },
        WireDecl::TypeDef {
            name: "Pair16".into(),
            fields: vec![("x".into(), "u64".into()), ("y".into(), "u64".into())],
        },
    ]);
    let table = LayoutTable::from_module(&module);
    assert!(
        !table.are_layout_compatible("Triple16", "Pair16"),
        "16-byte 3-field struct must NOT be layout-compatible with 16-byte 2-field struct"
    );

    // Pre-annotated `[Drop(0), ctor_Pair16(Var(0).x, 1)]` must NOT pair because `0 in free_vars(args)`
    let self_read_fn = WireFunc::new(
        "self_read",
        vec!["Pair16".into()],
        "Pair16",
        vec![],
        WireExpr::Block(vec![
            WireExpr::Drop(0),
            WireExpr::DialectOp {
                dialect: "core".into(),
                op: "ctor_Pair16".into(),
                args: vec![
                    WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "x".into()),
                    WireExpr::ConstU64(1),
                ],
                attrs: vec![],
            },
        ]),
    );
    let mut mod_self = make_module(vec![
        WireDecl::TypeDef {
            name: "Pair16".into(),
            fields: vec![("x".into(), "u64".into()), ("y".into(), "u64".into())],
        },
        WireDecl::Func(self_read_fn),
    ]);
    let stats = insert_perceus_dup_drop_and_reuse(&mut mod_self).unwrap();
    assert_eq!(stats.reuse_pairs_formed, 0, "Self-reading constructor args must never form DropReuse pair");

    // SWM-025: `[Drop(0), RegionAlloc("r", ...)]` inside `reg r` must never promote RegionAlloc to Reuse
    let reg_fn = WireFunc::new(
        "no_region_promote",
        vec!["Pair16".into()],
        "i64",
        vec![],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::Block(vec![
                    WireExpr::Drop(0),
                    WireExpr::RegionAlloc(
                        "r".into(),
                        "Pair16".into(),
                        vec![WireExpr::ConstU64(1), WireExpr::ConstU64(2)],
                    ),
                ])),
                Box::new(WireExpr::ConstI64(7)),
            )),
        ),
    );
    let mut mod_reg = make_module(vec![
        WireDecl::TypeDef {
            name: "Pair16".into(),
            fields: vec![("x".into(), "u64".into()), ("y".into(), "u64".into())],
        },
        WireDecl::Func(reg_fn),
    ]);
    let reg_stats = insert_perceus_dup_drop_and_reuse(&mut mod_reg).unwrap();
    assert_eq!(reg_stats.reuse_pairs_formed, 0);
}

#[test]
fn test_swm_026_and_swm_028_zero_spurious_dups_and_leak_free_drops() {
    // SWM-026: `let p = Pair { a: 10, b: 32 }; p.a + p.b` -> 0 Dups, 1 scope-exit Drop!
    let sum_pair = WireFunc::new(
        "sum_pair",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::Let(
            Box::new(WireExpr::DialectOp {
                dialect: "core".into(),
                op: "ctor_Pair".into(),
                args: vec![WireExpr::ConstI64(10), WireExpr::ConstI64(32)],
                attrs: vec![],
            }),
            Box::new(WireExpr::Add(
                Box::new(WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "a".into())),
                Box::new(WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "b".into())),
            )),
        ),
    );
    let mut m_pair = make_module(vec![
        WireDecl::TypeDef {
            name: "Pair".into(),
            fields: vec![("a".into(), "i64".into()), ("b".into(), "i64".into())],
        },
        WireDecl::Func(sum_pair),
    ]);
    let summary = run_memory_passes(&mut m_pair).unwrap();
    assert_eq!(summary.dups_inserted, 0, "SWM-026: Two FieldAccess reads must insert 0 Dups");
    assert_eq!(summary.drops_inserted, 1, "SWM-026: Scope exit must insert 1 Drop");

    // SWM-028 (1, 2, 3, 4):
    // 1. `AssignMut` overwrite drops old heap value (`LetMut(Box(10), AssignMut(0, Box(20), Var(0).val))` -> 0 Dups, 2 Drops!)
    let mut_fn = WireFunc::new(
        "mut_overwrite",
        vec![],
        "i64",
        vec![],
        WireExpr::LetMut(
            Box::new(WireExpr::Call("Box".into(), vec![WireExpr::ConstI64(10)])),
            Box::new(WireExpr::AssignMut(
                0,
                Box::new(WireExpr::Call("Box".into(), vec![WireExpr::ConstI64(20)])),
                Box::new(WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "val".into())),
            )),
        ),
    );
    // 2. Asymmetric `Gamma` (`if c then x else Box(x.val + 1)`) inserts 1 compensating Drop in `else` branch after reading `x.val`
    let asym_gamma_fn = WireFunc::new(
        "asym_gamma",
        vec!["bool".into(), "Box".into()],
        "Box",
        vec![],
        WireExpr::Gamma(
            Box::new(WireExpr::Var(1)),
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::Call(
                "Box".into(),
                vec![WireExpr::Add(
                    Box::new(WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "val".into())),
                    Box::new(WireExpr::ConstI64(1)),
                )],
            )),
        ),
    );
    // 3. Owned read-only parameter (`param_borrows = [false]` directly to Pass 3) inserts 1 exit Drop
    let mut owned_ro = WireFunc::new(
        "owned_ro",
        vec!["Box".into()],
        "i64",
        vec![],
        WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "val".into()),
    );
    owned_ro.param_borrows = vec![false];

    let mut m_swm028 = make_module(vec![
        WireDecl::TypeDef {
            name: "Box".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(mut_fn),
        WireDecl::Func(asym_gamma_fn),
        WireDecl::Func(owned_ro),
    ]);
    let stats_028 = insert_perceus_dup_drop_and_reuse(&mut m_swm028).unwrap();
    assert_eq!(stats_028.dups_inserted, 0);
    // 2 drops in `mut_overwrite` (1 before overwrite + 1 at LetMut exit) + 1 in `asym_gamma` else + 1 in `owned_ro` = 4!
    assert_eq!(stats_028.drops_inserted, 4);

    // 4. `Call("Pair", [1, 2])` heap constructor multi-use triggers Dup
    let call_ctor = WireFunc::new(
        "call_ctor_multi",
        vec![],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::Call(
                "Pair".into(),
                vec![WireExpr::ConstI64(1), WireExpr::ConstI64(2)],
            )),
            Box::new(WireExpr::Block(vec![
                WireExpr::Call("consume_ext1".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("consume_ext2".into(), vec![WireExpr::Var(0)]),
            ])),
        ),
    );
    let mut m_ctor = make_module(vec![
        WireDecl::TypeDef {
            name: "Pair".into(),
            fields: vec![("a".into(), "i64".into()), ("b".into(), "i64".into())],
        },
        WireDecl::Func(call_ctor),
    ]);
    let ctor_stats = insert_perceus_dup_drop_and_reuse(&mut m_ctor).unwrap();
    assert_eq!(ctor_stats.dups_inserted, 1, "Call('Pair', ..) constructor must be typed as OwnedHeap");
}

#[test]
fn test_swm_029_caller_region_param_heap_escape_exact_ret_tag_and_intra_arg_exclusivity() {
    // 1. Caller-scoped region parameter (`scope_id == 0`) stored into heap constructor -> E0401
    let launder = WireFunc::new(
        "launder",
        vec!["Item @ r".into()],
        "HeapBox",
        vec![],
        WireExpr::DialectOp {
            dialect: "core".into(),
            op: "ctor_HeapBox".into(),
            args: vec![WireExpr::Var(0)],
            attrs: vec![],
        },
    );
    let m_launder = make_module(vec![
        WireDecl::TypeDef {
            name: "Item".into(),
            fields: vec![("v".into(), "i64".into())],
        },
        WireDecl::TypeDef {
            name: "HeapBox".into(),
            fields: vec![("item".into(), "Item".into())],
        },
        WireDecl::Func(launder),
    ]);
    let err1 = check_region_escape(&m_launder).unwrap_err();
    assert_eq!(err1.error_code(), E0401_REGION_ESCAPE);

    // 2. Prefix spoof: `x: Item @ r` returned as `Item @ r_outer` -> E0401!
    let spoof = WireFunc::new(
        "prefix_spoof",
        vec!["Item @ r".into()],
        "Item @ r_outer",
        vec![],
        WireExpr::Var(0),
    );
    let m_spoof = make_module(vec![WireDecl::Func(spoof)]);
    let err2 = check_region_escape(&m_spoof).unwrap_err();
    assert_eq!(err2.error_code(), E0401_REGION_ESCAPE);

    // Exact match `Item @ r` -> Ok!
    let exact = WireFunc::new(
        "exact_ok",
        vec!["Item @ r".into()],
        "Item @ r",
        vec![],
        WireExpr::Var(0),
    );
    let m_exact = make_module(vec![WireDecl::Func(exact)]);
    assert!(check_region_escape(&m_exact).is_ok());

    // 3. Intra-argument `AssignMut` in `ExclusivityChecker`: `foo(x, { x = 2; x })` -> E0402!
    let foo = WireFunc::new(
        "foo",
        vec!["i64".into(), "i64".into()],
        "i64",
        vec![],
        WireExpr::Add(Box::new(WireExpr::Var(1)), Box::new(WireExpr::Var(0))),
    );
    let caller = WireFunc::new(
        "bad_caller",
        vec![],
        "i64",
        vec![],
        WireExpr::LetMut(
            Box::new(WireExpr::ConstI64(1)),
            Box::new(WireExpr::Call(
                "foo".into(),
                vec![
                    WireExpr::Var(0),
                    WireExpr::AssignMut(
                        0,
                        Box::new(WireExpr::ConstI64(2)),
                        Box::new(WireExpr::Var(0)),
                    ),
                ],
            )),
        ),
    );
    let m_excl = make_module(vec![WireDecl::Func(foo), WireDecl::Func(caller)]);
    let err3 = check_mvs_exclusivity(&m_excl).unwrap_err();
    assert_eq!(err3.error_code(), E0402_EXCLUSIVITY_VIOLATION);
}
