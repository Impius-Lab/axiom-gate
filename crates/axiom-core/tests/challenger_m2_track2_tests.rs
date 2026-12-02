#![forbid(unsafe_code)]

//! Milestone 2 Track 2 Challenger Empirical Tests: Alpha Equivalence & 3-Way Merge
//!
//! Objectives:
//! 1. Stress test `encode_decl_canonical` in `crates/axiom-core/src/cnf/alpha.rs`:
//!    - Nested lambdas capturing outer parameters
//!    - Deeply nested let-chains (depths 50, 100, 250, 500)
//!    - Mutual recursion blocks permutation invariance
//!    - Extreme/malformed inputs: empty names, long strings, unicode, zero params
//! 2. 3-Way merge conflict edge cases:
//!    - Concurrent deletions (both sides delete same key) -> clean merge
//!    - Concurrent additions of different digests -> ConcurrentAdditionMismatch with correct digests
//!    - Delete vs Modify -> DeleteModifyConflict with left_digest == None
//!    - Modify vs Delete -> ModifyDeleteConflict with right_digest == None
//!    - Concurrent identical addition -> clean merge
//!    - Deeply nested delete vs modify

use axiom_core::cnf::alpha::encode_decl_canonical;
use axiom_core::cnf::compute_decl_hash;
use axiom_core::ir::nodes::{BinaryOp, Expr, Literal};
use axiom_core::ir::regions::{Declaration, LambdaNode};
use axiom_core::ir::types::{Param, PrimitiveType, Type};
use axiom_core::merge::conflict::{ConflictReason, MergeConflict};
use axiom_core::merge::three_way::merge_merkle_nodes;
use axiom_core::merkle::MerkleStore;
use std::collections::BTreeMap;

#[test]
fn test_alpha_equivalence_nested_lambdas_closure_capture_defect() {
    // Function 1: fn f(x: u64) = \y: u64. x + y
    // Outer param: "x", Inner param: "y", Body: x + y
    let f1 = Declaration::Func(LambdaNode {
        name: Some("curried_add".into()),
        params: vec![Param {
            name: "x".into(),
            ty: Type::Primitive(PrimitiveType::U64),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Lambda(LambdaNode {
            name: None,
            params: vec![Param {
                name: "y".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            }],
            ret_type: Type::Primitive(PrimitiveType::U64),
            effects: vec![],
            preconditions: vec![],
            postconditions: vec![],
            body: Box::new(Expr::Binary {
                op: BinaryOp::Add,
                lhs: Box::new(Expr::Var("x".into())),
                rhs: Box::new(Expr::Var("y".into())),
            }),
        })),
    });

    // Function 2: fn f(a: u64) = \b: u64. a + b
    // Semantically identical, but outer param renamed "x" -> "a", inner param renamed "y" -> "b"
    let f2 = Declaration::Func(LambdaNode {
        name: Some("curried_add".into()),
        params: vec![Param {
            name: "a".into(),
            ty: Type::Primitive(PrimitiveType::U64),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Lambda(LambdaNode {
            name: None,
            params: vec![Param {
                name: "b".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            }],
            ret_type: Type::Primitive(PrimitiveType::U64),
            effects: vec![],
            preconditions: vec![],
            postconditions: vec![],
            body: Box::new(Expr::Binary {
                op: BinaryOp::Add,
                lhs: Box::new(Expr::Var("a".into())),
                rhs: Box::new(Expr::Var("b".into())),
            }),
        })),
    });

    let mut buf1 = Vec::new();
    encode_decl_canonical(&f1, &mut buf1);

    let mut buf2 = Vec::new();
    encode_decl_canonical(&f2, &mut buf2);

    let hash1 = compute_decl_hash(&f1);
    let hash2 = compute_decl_hash(&f2);

    assert_eq!(
        buf1, buf2,
        "Canonical bytes must be identical for alpha-equivalent nested lambdas capturing outer params"
    );
    assert_eq!(
        hash1, hash2,
        "BLAKE3 declaration hashes must be identical for alpha-equivalent nested lambdas"
    );
}

#[test]
fn test_alpha_deeply_nested_let_chains_determinism() {
    // Generate a chain of 250 nested let expressions
    // let x0 = 1; let x1 = x0 + 1; ... let x249 = x248 + 1; x249
    fn build_let_chain(depth: usize, var_prefix: &str) -> Declaration {
        let mut body = Expr::Var(format!("{var_prefix}{}", depth - 1));
        for i in (0..depth).rev() {
            let val = if i == 0 {
                Expr::Const(Literal::U64(1))
            } else {
                Expr::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(Expr::Var(format!("{var_prefix}{}", i - 1))),
                    rhs: Box::new(Expr::Const(Literal::U64(1))),
                }
            };
            body = Expr::Let {
                name: format!("{var_prefix}{i}"),
                val: Box::new(val),
                body: Box::new(body),
            };
        }

        Declaration::Func(LambdaNode {
            name: Some("deep_chain".into()),
            params: vec![],
            ret_type: Type::Primitive(PrimitiveType::U64),
            effects: vec![],
            preconditions: vec![],
            postconditions: vec![],
            body: Box::new(body),
        })
    }

    let f_x = build_let_chain(250, "x");
    let f_y = build_let_chain(250, "var_renamed_");

    let hash_x = compute_decl_hash(&f_x);
    let hash_y = compute_decl_hash(&f_y);

    assert_eq!(
        hash_x, hash_y,
        "250-depth nested let chains with different variable names must yield identical hash"
    );
}

#[test]
fn test_mutual_recursion_block_canonical_sorting() {
    let f1 = Declaration::Func(LambdaNode {
        name: Some("ping".into()),
        params: vec![],
        ret_type: Type::Primitive(PrimitiveType::Unit),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Call {
            func: Box::new(Expr::Var("pong".into())),
            args: vec![],
        }),
    });

    let f2 = Declaration::Func(LambdaNode {
        name: Some("pong".into()),
        params: vec![],
        ret_type: Type::Primitive(PrimitiveType::Unit),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Call {
            func: Box::new(Expr::Var("ping".into())),
            args: vec![],
        }),
    });

    // Block 1: [f1, f2]
    let block1 = Declaration::MutualBlock {
        declarations: vec![f1.clone(), f2.clone()],
    };

    // Block 2: [f2, f1] (reversed order)
    let block2 = Declaration::MutualBlock {
        declarations: vec![f2, f1],
    };

    let hash1 = compute_decl_hash(&block1);
    let hash2 = compute_decl_hash(&block2);

    assert_eq!(
        hash1, hash2,
        "Mutual recursion blocks with permuted declaration order must yield identical hash"
    );
}

#[test]
fn test_3way_merge_concurrent_deletions_both_delete_same_key() {
    let mut store = MerkleStore::new();

    let child_a = store.insert("func", "fn_a", BTreeMap::new()).unwrap();
    let child_b = store.insert("func", "fn_b", BTreeMap::new()).unwrap();

    // Base has both child_a and child_b
    let mut base_children = BTreeMap::new();
    base_children.insert("a".into(), child_a);
    base_children.insert("b".into(), child_b);
    let base = store.insert("module", "root", base_children).unwrap();

    // Left deletes "a", keeps "b"
    let mut left_children = BTreeMap::new();
    left_children.insert("b".into(), child_b);
    let left = store.insert("module", "root", left_children).unwrap();

    // Right ALSO deletes "a", keeps "b"
    let mut right_children = BTreeMap::new();
    right_children.insert("b".into(), child_b);
    let right = store.insert("module", "root", right_children).unwrap();

    // Merge: both deleted "a" concurrently!
    let merged_digest = merge_merkle_nodes(&mut store, base, left, right, &[]).unwrap();
    let merged_node = store.get(&merged_digest).unwrap();

    // "a" must be deleted, "b" must survive
    assert!(!merged_node.children.contains_key("a"));
    assert_eq!(merged_node.children.get("b"), Some(&child_b));
}

#[test]
fn test_3way_merge_concurrent_deletions_both_delete_all_keys() {
    let mut store = MerkleStore::new();

    let child_a = store.insert("func", "fn_a", BTreeMap::new()).unwrap();
    let mut base_children = BTreeMap::new();
    base_children.insert("a".into(), child_a);
    let base = store.insert("module", "root", base_children).unwrap();

    // Both delete all children
    let left = store.insert("module", "root", BTreeMap::new()).unwrap();
    let right = store.insert("module", "root", BTreeMap::new()).unwrap();

    let merged_digest = merge_merkle_nodes(&mut store, base, left, right, &[]).unwrap();
    let merged_node = store.get(&merged_digest).unwrap();
    assert!(merged_node.children.is_empty());
}

#[test]
fn test_3way_merge_concurrent_additions_different_digests() {
    let mut store = MerkleStore::new();

    let base = store.insert("module", "root", BTreeMap::new()).unwrap();

    let left_fn = store.insert("func", "impl_v1", BTreeMap::new()).unwrap();
    let mut left_children = BTreeMap::new();
    left_children.insert("new_service".into(), left_fn);
    let left = store.insert("module", "root", left_children).unwrap();

    let right_fn = store.insert("func", "impl_v2_disparate", BTreeMap::new()).unwrap();
    let mut right_children = BTreeMap::new();
    right_children.insert("new_service".into(), right_fn);
    let right = store.insert("module", "root", right_children).unwrap();

    let res = merge_merkle_nodes(&mut store, base, left, right, &["proj".into()]);
    match res {
        Err(MergeConflict {
            path,
            reason,
            base_digest,
            left_digest,
            right_digest,
            message,
        }) => {
            assert_eq!(reason, ConflictReason::ConcurrentAdditionMismatch);
            assert_eq!(path, vec!["proj".to_string(), "new_service".to_string()]);
            assert_eq!(base_digest, None);
            assert_eq!(left_digest, Some(left_fn));
            assert_eq!(right_digest, Some(right_fn));
            assert!(message.contains("new_service"));
        }
        Ok(_) => panic!("Expected ConcurrentAdditionMismatch conflict"),
    }
}

#[test]
fn test_3way_merge_delete_vs_modify_conflict_options() {
    let mut store = MerkleStore::new();

    let base_item = store.insert("func", "original_v0", BTreeMap::new()).unwrap();
    let mut base_children = BTreeMap::new();
    base_children.insert("worker".into(), base_item);
    let base = store.insert("module", "root", base_children).unwrap();

    // Left deletes "worker"
    let left = store.insert("module", "root", BTreeMap::new()).unwrap();

    // Right modifies "worker" to "modified_v1"
    let right_mod = store.insert("func", "modified_v1", BTreeMap::new()).unwrap();
    let mut right_children = BTreeMap::new();
    right_children.insert("worker".into(), right_mod);
    let right = store.insert("module", "root", right_children).unwrap();

    // DeleteModify: Left deleted, Right modified
    let err_del_mod = merge_merkle_nodes(&mut store, base, left, right, &[]).unwrap_err();
    assert_eq!(err_del_mod.reason, ConflictReason::DeleteModifyConflict);
    assert_eq!(err_del_mod.base_digest, Some(base_item));
    assert_eq!(
        err_del_mod.left_digest, None,
        "REV-COR-006: left_digest must be None when left deleted the item"
    );
    assert_eq!(err_del_mod.right_digest, Some(right_mod));

    // ModifyDelete: Left modified, Right deleted
    let err_mod_del = merge_merkle_nodes(&mut store, base, right, left, &[]).unwrap_err();
    assert_eq!(err_mod_del.reason, ConflictReason::ModifyDeleteConflict);
    assert_eq!(err_mod_del.base_digest, Some(base_item));
    assert_eq!(err_mod_del.left_digest, Some(right_mod));
    assert_eq!(
        err_mod_del.right_digest, None,
        "REV-COR-006: right_digest must be None when right deleted the item"
    );
}

#[test]
fn test_alpha_equivalence_nested_lambdas_independent_params() {
    // When nested lambda does NOT capture outer params, alpha normalization works
    let f1 = Declaration::Func(LambdaNode {
        name: Some("const_add".into()),
        params: vec![Param {
            name: "x".into(),
            ty: Type::Primitive(PrimitiveType::U64),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Lambda(LambdaNode {
            name: None,
            params: vec![Param {
                name: "y".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            }],
            ret_type: Type::Primitive(PrimitiveType::U64),
            effects: vec![],
            preconditions: vec![],
            postconditions: vec![],
            body: Box::new(Expr::Binary {
                op: BinaryOp::Add,
                lhs: Box::new(Expr::Var("y".into())),
                rhs: Box::new(Expr::Const(Literal::U64(1))),
            }),
        })),
    });

    let f2 = Declaration::Func(LambdaNode {
        name: Some("const_add".into()),
        params: vec![Param {
            name: "unused_a".into(),
            ty: Type::Primitive(PrimitiveType::U64),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Lambda(LambdaNode {
            name: None,
            params: vec![Param {
                name: "unused_b".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            }],
            ret_type: Type::Primitive(PrimitiveType::U64),
            effects: vec![],
            preconditions: vec![],
            postconditions: vec![],
            body: Box::new(Expr::Binary {
                op: BinaryOp::Add,
                lhs: Box::new(Expr::Var("unused_b".into())),
                rhs: Box::new(Expr::Const(Literal::U64(1))),
            }),
        })),
    });

    let hash1 = compute_decl_hash(&f1);
    let hash2 = compute_decl_hash(&f2);
    assert_eq!(
        hash1, hash2,
        "Independent nested lambdas must yield identical hash when parameters are renamed"
    );
}

#[test]
fn test_alpha_equivalence_let_mut_and_assign_mut() {
    // fn f(x: u64) = { let mut acc = x; acc = acc + 1; acc }
    let f1 = Declaration::Func(LambdaNode {
        name: Some("incr_mut".into()),
        params: vec![Param {
            name: "x".into(),
            ty: Type::Primitive(PrimitiveType::U64),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::LetMut {
            name: "acc".into(),
            val: Box::new(Expr::Var("x".into())),
            body: Box::new(Expr::AssignMut {
                target: "acc".into(),
                val: Box::new(Expr::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(Expr::Var("acc".into())),
                    rhs: Box::new(Expr::Const(Literal::U64(1))),
                }),
                body: Box::new(Expr::Var("acc".into())),
            }),
        }),
    });

    // fn f(arg: u64) = { let mut state = arg; state = state + 1; state }
    let f2 = Declaration::Func(LambdaNode {
        name: Some("incr_mut".into()),
        params: vec![Param {
            name: "arg".into(),
            ty: Type::Primitive(PrimitiveType::U64),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::LetMut {
            name: "state".into(),
            val: Box::new(Expr::Var("arg".into())),
            body: Box::new(Expr::AssignMut {
                target: "state".into(),
                val: Box::new(Expr::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(Expr::Var("state".into())),
                    rhs: Box::new(Expr::Const(Literal::U64(1))),
                }),
                body: Box::new(Expr::Var("state".into())),
            }),
        }),
    });

    let hash1 = compute_decl_hash(&f1);
    let hash2 = compute_decl_hash(&f2);
    assert_eq!(
        hash1, hash2,
        "LetMut and AssignMut with renamed variables must produce identical hashes"
    );
}

#[test]
fn test_alpha_deeply_nested_let_chains_1000_depth() {
    // Test recursion depth scalability up to 1,000 let levels
    let depth = 1000;
    let mut body = Expr::Var(format!("v{}", depth - 1));
    for i in (0..depth).rev() {
        let val = if i == 0 {
            Expr::Const(Literal::U64(42))
        } else {
            Expr::Var(format!("v{}", i - 1))
        };
        body = Expr::Let {
            name: format!("v{i}"),
            val: Box::new(val),
            body: Box::new(body),
        };
    }

    let f = Declaration::Func(LambdaNode {
        name: Some("deep_1000".into()),
        params: vec![],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(body),
    });

    let hash = compute_decl_hash(&f);
    assert_ne!(hash, [0u8; 32], "Hash must be non-zero");
}

#[test]
fn test_alpha_gamma_branch_lexical_isolation() {
    // Gamma (if-then-else) where then-branch and else-branch introduce let bindings
    // The scope in else-branch must not see bindings from then-branch
    use axiom_core::ir::regions::GammaNode;

    let f1 = Declaration::Func(LambdaNode {
        name: Some("branch_scoped".into()),
        params: vec![Param {
            name: "cond".into(),
            ty: Type::Primitive(PrimitiveType::Bool),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Gamma(GammaNode {
            condition: Box::new(Expr::Var("cond".into())),
            then_branch: Box::new(Expr::Let {
                name: "t_var".into(),
                val: Box::new(Expr::Const(Literal::U64(10))),
                body: Box::new(Expr::Var("t_var".into())),
            }),
            else_branch: Box::new(Expr::Let {
                name: "e_var".into(),
                val: Box::new(Expr::Const(Literal::U64(20))),
                body: Box::new(Expr::Var("e_var".into())),
            }),
        })),
    });

    let f2 = Declaration::Func(LambdaNode {
        name: Some("branch_scoped".into()),
        params: vec![Param {
            name: "c".into(),
            ty: Type::Primitive(PrimitiveType::Bool),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Gamma(GammaNode {
            condition: Box::new(Expr::Var("c".into())),
            then_branch: Box::new(Expr::Let {
                name: "a".into(),
                val: Box::new(Expr::Const(Literal::U64(10))),
                body: Box::new(Expr::Var("a".into())),
            }),
            else_branch: Box::new(Expr::Let {
                name: "b".into(),
                val: Box::new(Expr::Const(Literal::U64(20))),
                body: Box::new(Expr::Var("b".into())),
            }),
        })),
    });

    let hash1 = compute_decl_hash(&f1);
    let hash2 = compute_decl_hash(&f2);
    assert_eq!(
        hash1, hash2,
        "Gamma branches with isolated let bindings must preserve alpha equivalence"
    );
}

#[test]
fn test_3way_merge_concurrent_identical_additions() {
    let mut store = MerkleStore::new();

    let base = store.insert("module", "root", BTreeMap::new()).unwrap();

    let shared_fn = store.insert("func", "identical_impl", BTreeMap::new()).unwrap();
    let mut left_children = BTreeMap::new();
    left_children.insert("helper".into(), shared_fn);
    let left = store.insert("module", "root", left_children).unwrap();

    let mut right_children = BTreeMap::new();
    right_children.insert("helper".into(), shared_fn);
    let right = store.insert("module", "root", right_children).unwrap();

    // Both added identical key -> identical digest: clean merge
    let merged_digest = merge_merkle_nodes(&mut store, base, left, right, &[]).unwrap();
    let merged_node = store.get(&merged_digest).unwrap();
    assert_eq!(merged_node.children.get("helper"), Some(&shared_fn));
}

#[test]
fn test_3way_merge_delete_and_unmodified_is_clean_deletion() {
    let mut store = MerkleStore::new();

    let child = store.insert("func", "legacy_f", BTreeMap::new()).unwrap();
    let mut base_children = BTreeMap::new();
    base_children.insert("target".into(), child);
    let base = store.insert("module", "root", base_children).unwrap();

    // Left deletes "target"
    let left = store.insert("module", "root", BTreeMap::new()).unwrap();

    // Right left "target" completely unmodified
    let mut right_children = BTreeMap::new();
    right_children.insert("target".into(), child);
    let right = store.insert("module", "root", right_children).unwrap();

    let merged_digest = merge_merkle_nodes(&mut store, base, left, right, &[]).unwrap();
    let merged_node = store.get(&merged_digest).unwrap();
    assert!(
        !merged_node.children.contains_key("target"),
        "Unmodified right and deleted left must produce clean deletion"
    );
}

#[test]
fn test_3way_merge_deeply_nested_delete_vs_modify() {
    let mut store = MerkleStore::new();

    // Sub-tree: root -> pkg -> file
    let leaf_v0 = store.insert("func", "f_v0", BTreeMap::new()).unwrap();
    let mut pkg_b = BTreeMap::new();
    pkg_b.insert("file".into(), leaf_v0);
    let pkg_base = store.insert("pkg", "p1", pkg_b).unwrap();
    let mut root_b = BTreeMap::new();
    root_b.insert("pkg".into(), pkg_base);
    let base = store.insert("root", "app", root_b).unwrap();

    // Left deletes "file" inside "pkg"
    let pkg_left = store.insert("pkg", "p1", BTreeMap::new()).unwrap();
    let mut root_l = BTreeMap::new();
    root_l.insert("pkg".into(), pkg_left);
    let left = store.insert("root", "app", root_l).unwrap();

    // Right modifies "file" inside "pkg"
    let leaf_v1 = store.insert("func", "f_v1_modified", BTreeMap::new()).unwrap();
    let mut pkg_r = BTreeMap::new();
    pkg_r.insert("file".into(), leaf_v1);
    let pkg_right = store.insert("pkg", "p1", pkg_r).unwrap();
    let mut root_r = BTreeMap::new();
    root_r.insert("pkg".into(), pkg_right);
    let right = store.insert("root", "app", root_r).unwrap();

    let err = merge_merkle_nodes(&mut store, base, left, right, &["app".into()]).unwrap_err();
    assert_eq!(err.reason, ConflictReason::DeleteModifyConflict);
    assert_eq!(err.path, vec!["app".to_string(), "pkg".to_string(), "file".to_string()]);
    assert_eq!(err.base_digest, Some(leaf_v0));
    assert_eq!(err.left_digest, None);
    assert_eq!(err.right_digest, Some(leaf_v1));
}

#[test]
fn test_alpha_extreme_inputs_and_unicode() {
    // 1. Unicode parameter and variable names
    let f_unicode_1 = Declaration::Func(LambdaNode {
        name: Some("λ_функция".into()),
        params: vec![Param {
            name: "переменная_α".into(),
            ty: Type::Primitive(PrimitiveType::U64),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Let {
            name: "локальная_β".into(),
            val: Box::new(Expr::Var("переменная_α".into())),
            body: Box::new(Expr::Var("локальная_β".into())),
        }),
    });

    let f_unicode_2 = Declaration::Func(LambdaNode {
        name: Some("λ_функция".into()),
        params: vec![Param {
            name: "arg_unicode_x".into(),
            ty: Type::Primitive(PrimitiveType::U64),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Let {
            name: "local_unicode_y".into(),
            val: Box::new(Expr::Var("arg_unicode_x".into())),
            body: Box::new(Expr::Var("local_unicode_y".into())),
        }),
    });

    let hash_u1 = compute_decl_hash(&f_unicode_1);
    let hash_u2 = compute_decl_hash(&f_unicode_2);
    assert_eq!(
        hash_u1, hash_u2,
        "Unicode parameters and variables must be properly alpha-normalized"
    );

    // 2. Extreme Record type with 100 fields
    let mut fields = Vec::new();
    for i in 0..100 {
        fields.push((format!("field_{i}"), Type::Primitive(PrimitiveType::I64)));
    }
    let typedef = Declaration::TypeDef {
        name: "MassiveRecord".into(),
        ty: Type::Record(fields),
    };
    let hash_type = compute_decl_hash(&typedef);
    assert_ne!(hash_type, [0u8; 32]);

    // 3. Huge string literal (64KB)
    let huge_str = "A".repeat(65536);
    let f_huge = Declaration::Func(LambdaNode {
        name: Some("huge_str_fn".into()),
        params: vec![],
        ret_type: Type::Primitive(PrimitiveType::Unit),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Const(Literal::String(huge_str))),
    });
    let hash_huge = compute_decl_hash(&f_huge);
    assert_ne!(hash_huge, [0u8; 32]);
}


