#![forbid(unsafe_code)]
#![allow(clippy::uninlined_format_args)]

//! Milestone P2-M3a Adversarial Challenge Test Suite (Challenger 2)
//! Stress-testing:
//! 1. Complex Perceus liveness & nested Gamma branch balancing (FEAT-P2-14)
//! 2. Constructor reuse layout compatibility & region affinity safety (FEAT-P2-15)
//! 3. MVS Law of Exclusivity multi-level projections & mutability detection (FEAT-P2-16)
//! 4. Nested block mutation checks (E0403)
//! 5. End-to-end multi-pass pipeline integration (FEAT-P2-17)

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_perceus::error::{
    MemoryError, E0402_EXCLUSIVITY_VIOLATION, E0403_IMMUTABLE_MUTATION,
};
use axiom_perceus::exclusivity::check_mvs_exclusivity;
use axiom_perceus::fbip::insert_perceus_dup_drop_and_reuse;
use axiom_perceus::pipeline::run_memory_passes;

fn make_test_module(decls: Vec<WireDecl>) -> WireModule {
    WireModule {
        hash: [0xCC; 32],
        decls,
    }
}

// =========================================================================
// 1. Complex Perceus Liveness & Nested Gamma Branch Balancing
// =========================================================================

#[test]
fn test_nested_gamma_liveness_multi_use_and_zero_use() {
    // Variable x (owned Tree) used in nested Gamma:
    // Outer Gamma:
    //   then_arm:
    //     Inner Gamma:
    //       then_arm: uses x 3 times (requires 2 dups)
    //       else_arm: uses x 0 times (requires compensating drop)
    //   else_arm:
    //     uses x 0 times (requires compensating drop)
    //
    // de Bruijn at function root:
    // param 0: cond1 -> Var(2)
    // param 1: cond2 -> Var(1)
    // param 2: t     -> Var(0)
    let inner_gamma = WireExpr::Gamma(
        Box::new(WireExpr::Var(1)), // cond2
        Box::new(WireExpr::Block(vec![
            WireExpr::Call("use_tree".into(), vec![WireExpr::Var(0)]),
            WireExpr::Call("use_tree".into(), vec![WireExpr::Var(0)]),
            WireExpr::Call("use_tree".into(), vec![WireExpr::Var(0)]),
        ])),
        Box::new(WireExpr::ConstUnit),
    );

    let outer_gamma = WireExpr::Gamma(
        Box::new(WireExpr::Var(2)), // cond1
        Box::new(inner_gamma),
        Box::new(WireExpr::ConstUnit),
    );

    let func = WireFunc::new(
        "nested_gamma_test",
        vec!["bool".into(), "bool".into(), "Tree".into()],
        "unit",
        vec![],
        outer_gamma,
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(func),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module)
        .expect("FBIP pass must succeed on nested Gamma");

    // In inner then_arm: 3 uses -> 2 dups
    assert_eq!(stats.dups_inserted, 2, "Expected 2 dups for 3 uses in inner then_arm");
    // In inner else_arm: 1 compensating drop for t
    // In outer else_arm: 1 compensating drop for t
    assert_eq!(
        stats.compensating_drops_inserted, 2,
        "Expected 2 compensating drops across nested else arms"
    );
    assert_eq!(
        stats.drops_inserted, 2,
        "Total drops inserted should match compensating drops"
    );
}

#[test]
fn test_cross_arm_variable_asymmetry_balancing() {
    // Two variables t1 and t2:
    // fn cross_branch(cond: bool, t1: Tree, t2: Tree) -> unit {
    //   if cond then
    //     Block([use(t1), use(t1)]) // t1 used twice, t2 unused
    //   else
    //     Block([use(t2), use(t2)]) // t1 unused, t2 used twice
    // }
    //
    // params: cond (Var(2)), t1 (Var(1)), t2 (Var(0))
    // Symmetrical branch balancing must:
    // - Insert 1 dup for t1 in then_arm
    // - Insert 1 dup for t2 in else_arm
    // - Insert 1 compensating drop for t2 in then_arm
    // - Insert 1 compensating drop for t1 in else_arm
    let func = WireFunc::new(
        "cross_branch",
        vec!["bool".into(), "Tree".into(), "Tree".into()],
        "unit",
        vec![],
        WireExpr::Gamma(
            Box::new(WireExpr::Var(2)), // cond
            Box::new(WireExpr::Block(vec![
                WireExpr::Call("use_tree".into(), vec![WireExpr::Var(1)]),
                WireExpr::Call("use_tree".into(), vec![WireExpr::Var(1)]),
            ])),
            Box::new(WireExpr::Block(vec![
                WireExpr::Call("use_tree".into(), vec![WireExpr::Var(0)]),
                WireExpr::Call("use_tree".into(), vec![WireExpr::Var(0)]),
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

    let stats = insert_perceus_dup_drop_and_reuse(&mut module)
        .expect("FBIP pass must succeed on cross-branch asymmetry");

    assert_eq!(stats.dups_inserted, 2, "Expected 1 dup for t1 and 1 dup for t2");
    assert_eq!(
        stats.compensating_drops_inserted, 2,
        "Expected 1 compensating drop for t2 in then_arm and 1 for t1 in else_arm"
    );
}

// =========================================================================
// 2. MVS Law of Exclusivity: Multi-Level Projections & Mutability
// =========================================================================

#[test]
fn test_mvs_multi_level_orthogonal_projections_allowed() {
    // Deep multi-level projection paths:
    // x.a.b.c vs x.a.b.d (diverge at 4th level)
    // Both mutable, should be recognized as orthogonal!
    let kernel = WireFunc::new(
        "kernel4",
        vec!["mut Node".into(), "mut Node".into()],
        "unit",
        vec![],
        WireExpr::ConstUnit,
    );

    let caller = WireFunc::new(
        "caller4",
        vec!["mut Root".into()],
        "unit",
        vec![],
        WireExpr::Call(
            "kernel4".into(),
            vec![
                WireExpr::FieldAccess(
                    Box::new(WireExpr::FieldAccess(
                        Box::new(WireExpr::FieldAccess(
                            Box::new(WireExpr::FieldAccess(
                                Box::new(WireExpr::Var(0)),
                                "a".into(),
                            )),
                            "b".into(),
                        )),
                        "c".into(),
                    )),
                    "target1".into(),
                ),
                WireExpr::FieldAccess(
                    Box::new(WireExpr::FieldAccess(
                        Box::new(WireExpr::FieldAccess(
                            Box::new(WireExpr::FieldAccess(
                                Box::new(WireExpr::Var(0)),
                                "a".into(),
                            )),
                            "b".into(),
                        )),
                        "d".into(),
                    )),
                    "target2".into(),
                ),
            ],
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(kernel), WireDecl::Func(caller)]);
    let summary = check_mvs_exclusivity(&module)
        .expect("Deep orthogonal projection paths must be permitted");
    assert_eq!(summary.call_sites_verified, 1);
    assert_eq!(summary.disjoint_projections_allowed, 1);
}

#[test]
fn test_mvs_multi_level_prefix_overlap_rejected() {
    // Multi-level projection overlap:
    // x.a.b vs x.a.b.c (x.a.b is a prefix of x.a.b.c)
    // Under mutation, this MUST be rejected with E0402
    let kernel = WireFunc::new(
        "kernel_overlap",
        vec!["mut Node".into(), "mut Node".into()],
        "unit",
        vec![],
        WireExpr::ConstUnit,
    );

    let caller = WireFunc::new(
        "caller_overlap",
        vec!["mut Root".into()],
        "unit",
        vec![],
        WireExpr::Call(
            "kernel_overlap".into(),
            vec![
                WireExpr::FieldAccess(
                    Box::new(WireExpr::FieldAccess(
                        Box::new(WireExpr::Var(0)),
                        "a".into(),
                    )),
                    "b".into(),
                ),
                WireExpr::FieldAccess(
                    Box::new(WireExpr::FieldAccess(
                        Box::new(WireExpr::FieldAccess(
                            Box::new(WireExpr::Var(0)),
                            "a".into(),
                        )),
                        "b".into(),
                    )),
                    "c".into(),
                ),
            ],
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(kernel), WireDecl::Func(caller)]);
    let err = check_mvs_exclusivity(&module).expect_err("Prefix overlap must be rejected");

    assert_eq!(err.error_code(), E0402_EXCLUSIVITY_VIOLATION);
    match err {
        MemoryError::ExclusivityViolation { path1, path2, .. } => {
            assert_eq!(path1, "v_0.a.b");
            assert_eq!(path2, "v_0.a.b.c");
        }
        other => panic!("Expected ExclusivityViolation, got: {:?}", other),
    }
}

#[test]
fn test_mvs_multiple_concurrent_mutable_arguments() {
    // 3 concurrent arguments:
    // kernel(mut A, mut B, mut C)
    // caller passes: (x.a, x.b, x.a)
    // Pair (0, 1): x.a vs x.b -> disjoint
    // Pair (0, 2): x.a vs x.a -> OVERLAP!
    let kernel = WireFunc::new(
        "kernel3",
        vec!["mut Node".into(), "mut Node".into(), "mut Node".into()],
        "unit",
        vec![],
        WireExpr::ConstUnit,
    );

    let caller = WireFunc::new(
        "caller3",
        vec!["mut Root".into()],
        "unit",
        vec![],
        WireExpr::Call(
            "kernel3".into(),
            vec![
                WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "a".into()),
                WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "b".into()),
                WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "a".into()),
            ],
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(kernel), WireDecl::Func(caller)]);
    let err = check_mvs_exclusivity(&module).expect_err("3-arg call with duplicate must be rejected");
    assert_eq!(err.error_code(), E0402_EXCLUSIVITY_VIOLATION);
}

// =========================================================================
// 3. Mutation of Immutable Bindings in Nested Scopes (E0403)
// =========================================================================

#[test]
fn test_immutable_mutation_in_nested_scopes() {
    // let x = 10 (immutable, level 0) in
    // let mut y = 20 (mutable, level 1) in
    // let z = 30 (immutable, level 2) in
    // AssignMut to x (de Bruijn index 2 from inner scope)
    // Must be rejected with E0403!
    let func = WireFunc::new(
        "nested_immut_assign",
        vec![],
        "unit",
        vec![],
        WireExpr::Let(
            Box::new(WireExpr::ConstI64(10)), // x (immutable)
            Box::new(WireExpr::LetMut(
                Box::new(WireExpr::ConstI64(20)), // y (mutable)
                Box::new(WireExpr::Let(
                    Box::new(WireExpr::ConstI64(30)), // z (immutable)
                    Box::new(WireExpr::AssignMut(
                        2, // target x!
                        Box::new(WireExpr::ConstI64(99)),
                        Box::new(WireExpr::ConstUnit),
                    )),
                )),
            )),
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(func)]);
    let err = check_mvs_exclusivity(&module).expect_err("Assigning to outer immutable x must fail");
    assert_eq!(err.error_code(), E0403_IMMUTABLE_MUTATION);
}

#[test]
fn test_mutable_mutation_in_nested_scopes_succeeds() {
    // let mut x = 10 (mutable, level 0) in
    // let y = 20 (immutable, level 1) in
    // let z = 30 (immutable, level 2) in
    // AssignMut to x (de Bruijn index 2 from inner scope)
    // Allowed because x was declared with let mut!
    let func = WireFunc::new(
        "nested_mut_assign",
        vec![],
        "unit",
        vec![],
        WireExpr::LetMut(
            Box::new(WireExpr::ConstI64(10)), // x (mutable)
            Box::new(WireExpr::Let(
                Box::new(WireExpr::ConstI64(20)), // y (immutable)
                Box::new(WireExpr::Let(
                    Box::new(WireExpr::ConstI64(30)), // z (immutable)
                    Box::new(WireExpr::AssignMut(
                        2, // target x!
                        Box::new(WireExpr::ConstI64(99)),
                        Box::new(WireExpr::ConstUnit),
                    )),
                )),
            )),
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(func)]);
    let summary = check_mvs_exclusivity(&module).expect("Assigning to outer mutable x must succeed");
    assert_eq!(summary.assign_muts_verified, 1);
}

// =========================================================================
// 4. End-to-End Pipeline Consistency on Complex Multi-Function Modules
// =========================================================================

#[test]
fn test_end_to_end_pipeline_complex_mutually_recursive_module() {
    // Complex module with:
    // 1. TypeDef Tree = { val: i64, left: u64, right: u64 }
    // 2. TypeDef Leaf = { tag: u64 }
    // 3. Mutually recursive ping / pong functions
    // 4. Region scoped allocation with scalar extraction
    // 5. LetMut and AssignMut
    let ping_fn = WireFunc::new(
        "ping",
        vec!["Tree".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Gamma(
            Box::new(WireExpr::Le(
                Box::new(WireExpr::Var(0)), // i64 n
                Box::new(WireExpr::ConstI64(0)),
            )),
            Box::new(WireExpr::FieldAccess(Box::new(WireExpr::Var(1)), "val".into())),
            Box::new(WireExpr::Call(
                "pong".into(),
                vec![
                    WireExpr::Var(1), // t
                    WireExpr::Sub(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(1))),
                ],
            )),
        ),
    );

    let pong_fn = WireFunc::new(
        "pong",
        vec!["Tree".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Gamma(
            Box::new(WireExpr::Le(
                Box::new(WireExpr::Var(0)), // i64 n
                Box::new(WireExpr::ConstI64(0)),
            )),
            Box::new(WireExpr::FieldAccess(Box::new(WireExpr::Var(1)), "val".into())),
            Box::new(WireExpr::Call(
                "ping".into(),
                vec![
                    WireExpr::Var(1), // t
                    WireExpr::Sub(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(1))),
                ],
            )),
        ),
    );

    let worker_fn = WireFunc::new(
        "do_work",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::RegionScope(
            "scratch".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::RegionAlloc(
                    "scratch".into(),
                    "Tree".into(),
                    vec![
                        WireExpr::ConstI64(42),
                        WireExpr::ConstU64(0),
                        WireExpr::ConstU64(0),
                    ],
                )),
                Box::new(WireExpr::LetMut(
                    Box::new(WireExpr::ConstI64(0)),
                    Box::new(WireExpr::AssignMut(
                        0,
                        Box::new(WireExpr::FieldAccess(Box::new(WireExpr::Var(1)), "val".into())),
                        Box::new(WireExpr::Var(0)),
                    )),
                )),
            )),
        ),
    );

    let mut module = WireModule {
        hash: [0xBB; 32],
        decls: vec![
            WireDecl::TypeDef {
                name: "Tree".into(),
                fields: vec![
                    ("val".into(), "i64".into()),
                    ("left".into(), "u64".into()),
                    ("right".into(), "u64".into()),
                ],
            },
            WireDecl::TypeDef {
                name: "Leaf".into(),
                fields: vec![("tag".into(), "u64".into())],
            },
            WireDecl::Func(ping_fn),
            WireDecl::Func(pong_fn),
            WireDecl::Func(worker_fn),
        ],
    };

    let summary = run_memory_passes(&mut module)
        .expect("Full memory compilation pipeline must succeed on complex module");

    assert_eq!(summary.regions_checked, 1);
    // ping and pong both read t and n without escaping -> both infer borrow on both params (total 4)!
    assert_eq!(summary.borrows_inferred, 4);
    assert_eq!(summary.assign_muts_verified, 1);
}

// =========================================================================
// 5. Adversarial Probes: Constructor Reuse Safety & Soundness
// =========================================================================

#[test]
fn test_adversarial_constructor_reuse_size_mismatch_soundness() {
    // Adversarial Scenario:
    // Drop(0) drops 'Small' (size = 1 byte: { x: u8 })
    // Immediately followed by alloc of 'Large' (size = 32 bytes: 4x u64)
    //
    // Soundness Requirement:
    // A 1-byte allocation CANNOT be reused for a 32-byte constructor!
    // Attempting in-place reuse would result in buffer overflow / heap corruption.
    // Therefore, either:
    // 1. It must NOT be paired into DropReuse/Reuse (reuse_pairs_formed == 0), OR
    // 2. It must be rejected with MemoryError::InvalidReuse (E0405).
    let func = WireFunc::new(
        "size_mismatch_reuse",
        vec!["Small".into()],
        "Large",
        vec![],
        WireExpr::Block(vec![
            WireExpr::Drop(0),
            WireExpr::DialectOp {
                dialect: "core".into(),
                op: "ctor_Large".into(),
                args: vec![
                    WireExpr::ConstU64(1),
                    WireExpr::ConstU64(2),
                    WireExpr::ConstU64(3),
                    WireExpr::ConstU64(4),
                ],
                attrs: vec![],
            },
        ]),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Small".into(),
            fields: vec![("x".into(), "u8".into())],
        },
        WireDecl::TypeDef {
            name: "Large".into(),
            fields: vec![
                ("a".into(), "u64".into()),
                ("b".into(), "u64".into()),
                ("c".into(), "u64".into()),
                ("d".into(), "u64".into()),
            ],
        },
        WireDecl::Func(func),
    ]);

    let res = insert_perceus_dup_drop_and_reuse(&mut module);
    match res {
        Ok(stats) => {
            // If it succeeds, it MUST NOT have paired incompatible constructors!
            assert_eq!(
                stats.reuse_pairs_formed, 0,
                "SOUNDNESS VULNERABILITY: FbipPass erroneously paired 1-byte Small with 32-byte Large into a reuse pair! This causes heap buffer overflow at runtime."
            );
        }
        Err(err) => {
            // Or it explicitly rejects with E0405 InvalidReuse
            assert_eq!(err.error_code(), "E0405_INVALID_REUSE");
        }
    }
}

#[test]
fn test_adversarial_constructor_reuse_different_regions() {
    // Adversarial Scenario:
    // Drop(0) drops a heap/outer cell, followed by RegionAlloc("local_reg", "Tree", ...)
    // If paired into Reuse(0, "Tree", ...), the region constraint is stripped,
    // and the allocation escapes or corrupts arena invariants.
    let func = WireFunc::new(
        "region_reuse_mismatch",
        vec!["Tree".into()],
        "Tree",
        vec![],
        WireExpr::Block(vec![
            WireExpr::Drop(0),
            WireExpr::RegionAlloc(
                "local_reg".into(),
                "Tree".into(),
                vec![WireExpr::ConstI64(42)],
            ),
        ]),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(func),
    ]);

    let res = insert_perceus_dup_drop_and_reuse(&mut module);
    if let Ok(stats) = res {
        assert_eq!(
            stats.reuse_pairs_formed, 0,
            "SOUNDNESS VULNERABILITY: RegionAlloc in 'local_reg' was paired with Drop of outer cell, stripping region boundary!"
        );
    }
}

#[test]
fn test_adversarial_reuse_specialization_inside_region_scope() {
    // Valid reuse inside a RegionScope:
    // reg r {
    //   Block([
    //     Drop(0),
    //     ctor_Tree([42])
    //   ])
    // }
    // Because specialize_reuse matches only Block, Let, Gamma,
    // any Drop + Alloc pair inside RegionScope or LetMut or Ret is completely ignored!
    let func = WireFunc::new(
        "scope_reuse",
        vec!["Tree".into()],
        "unit",
        vec![],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Block(vec![
                WireExpr::Drop(0),
                WireExpr::DialectOp {
                    dialect: "core".into(),
                    op: "ctor_Tree".into(),
                    args: vec![WireExpr::ConstI64(42)],
                    attrs: vec![],
                },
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

    let stats = insert_perceus_dup_drop_and_reuse(&mut module)
        .expect("FBIP pass must succeed");

    assert_eq!(
        stats.reuse_pairs_formed, 1,
        "AST TRAVERSAL BUG: specialize_reuse failed to visit RegionScope body, missing constructor reuse!"
    );
}

// =========================================================================
// 6. Adversarial Probes: Parameter Mutability Substring False Positive
// =========================================================================

#[test]
fn test_adversarial_substring_mut_false_positive_rejection() {
    // Type name contains "mut" as a substring: "ImmutableTree" or "Permutation"
    // In exclusivity.rs:
    //   let is_mut = p_ty.starts_with("mut ") || p_ty.contains("mut");
    // "ImmutableTree".contains("mut") is true!
    // Therefore, exclusivity treats inspect(a: ImmutableTree, b: ImmutableTree)
    // as taking two mutable parameters!
    // When caller passes (x, x) (two simultaneous READS of immutable tree x),
    // it falsely triggers E0402_EXCLUSIVITY_VIOLATION!
    let inspect = WireFunc::new(
        "inspect_immut",
        vec!["ImmutableTree".into(), "ImmutableTree".into()],
        "unit",
        vec![],
        WireExpr::ConstUnit,
    );

    let caller = WireFunc::new(
        "caller_immut",
        vec!["ImmutableTree".into()],
        "unit",
        vec![],
        WireExpr::Call(
            "inspect_immut".into(),
            vec![WireExpr::Var(0), WireExpr::Var(0)],
        ),
    );

    let module = make_test_module(vec![
        WireDecl::Func(inspect),
        WireDecl::Func(caller),
    ]);

    let res = check_mvs_exclusivity(&module);
    assert!(
        res.is_ok(),
        "PRECISION VULNERABILITY: Type 'ImmutableTree' falsely classified as mutable due to substring matching .contains(\"mut\"), causing simultaneous reads to be rejected with E0402: {:?}",
        res.err()
    );
}
