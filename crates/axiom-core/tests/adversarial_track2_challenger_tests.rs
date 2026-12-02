#![forbid(unsafe_code)]

//! Adversarial Track 2 Challenger Test Suite: REV-COR-006 & REV-COR-009
//!
//! Validates:
//! 1. REV-COR-006: 3-way Merkle merge delete-modify and modify-delete conflict semantics,
//!    ensuring `left_digest == None` on delete-left, `right_digest == None` on delete-right,
//!    and child hashes on non-deleted sides are accurate child digests (not root digests).
//! 2. REV-COR-009: Declaration BLAKE3 hashing alpha-equivalence invariance, ensuring
//!    renamed parameters and let variables produce identical 256-bit digests while
//!    non-alpha-equivalent variations produce distinct digests.

use axiom_core::cnf::top_sort::compute_decl_hash;
use axiom_core::ir::nodes::{BinaryOp, Expr, Literal};
use axiom_core::ir::regions::{Declaration, LambdaNode};
use axiom_core::ir::types::{Param, PrimitiveType, Type};
use axiom_core::merge::conflict::{ConflictReason, MergeConflict};
use axiom_core::merge::three_way::merge_merkle_nodes;
use axiom_core::merkle::MerkleStore;
use std::collections::BTreeMap;

// ============================================================================
// PART 1: REV-COR-006 3-Way Merkle Delete-Modify / Modify-Delete Conflict Tests
// ============================================================================

#[test]
fn test_rev_cor_006_single_level_delete_left_modify_right() {
    let mut store = MerkleStore::new();

    let d_base_target = store.insert("func", "body_v0", BTreeMap::new()).unwrap();
    let d_stable = store.insert("func", "stable_fn", BTreeMap::new()).unwrap();

    let mut base_children = BTreeMap::new();
    base_children.insert("target".into(), d_base_target);
    base_children.insert("stable".into(), d_stable);
    let base_root = store.insert("module", "mod_root", base_children).unwrap();

    // Left deletes "target", keeps "stable"
    let mut left_children = BTreeMap::new();
    left_children.insert("stable".into(), d_stable);
    let left_root = store.insert("module", "mod_root", left_children).unwrap();

    // Right modifies "target" to "body_v1_right", keeps "stable"
    let d_right_target = store.insert("func", "body_v1_right", BTreeMap::new()).unwrap();
    let mut right_children = BTreeMap::new();
    right_children.insert("target".into(), d_right_target);
    right_children.insert("stable".into(), d_stable);
    let right_root = store.insert("module", "mod_root", right_children).unwrap();

    let res = merge_merkle_nodes(&mut store, base_root, left_root, right_root, &[]);
    assert!(res.is_err(), "Must conflict on DeleteModify");

    let conflict: MergeConflict = res.unwrap_err();
    assert_eq!(conflict.reason, ConflictReason::DeleteModifyConflict);
    assert_eq!(conflict.path, vec!["target".to_string()]);
    assert_eq!(conflict.base_digest, Some(d_base_target));
    assert_eq!(
        conflict.left_digest, None,
        "Left deleted the key, so left_digest MUST be None"
    );
    assert_eq!(
        conflict.right_digest,
        Some(d_right_target),
        "Right modified the key, so right_digest MUST be the modified child digest"
    );
    assert_ne!(
        conflict.right_digest,
        Some(right_root),
        "right_digest MUST NOT be the composite parent root digest"
    );
}

#[test]
fn test_rev_cor_006_single_level_modify_left_delete_right() {
    let mut store = MerkleStore::new();

    let d_base_target = store.insert("func", "body_v0", BTreeMap::new()).unwrap();
    let d_stable = store.insert("func", "stable_fn", BTreeMap::new()).unwrap();

    let mut base_children = BTreeMap::new();
    base_children.insert("target".into(), d_base_target);
    base_children.insert("stable".into(), d_stable);
    let base_root = store.insert("module", "mod_root", base_children).unwrap();

    // Left modifies "target" to "body_v1_left", keeps "stable"
    let d_left_target = store.insert("func", "body_v1_left", BTreeMap::new()).unwrap();
    let mut left_children = BTreeMap::new();
    left_children.insert("target".into(), d_left_target);
    left_children.insert("stable".into(), d_stable);
    let left_root = store.insert("module", "mod_root", left_children).unwrap();

    // Right deletes "target", keeps "stable"
    let mut right_children = BTreeMap::new();
    right_children.insert("stable".into(), d_stable);
    let right_root = store.insert("module", "mod_root", right_children).unwrap();

    let res = merge_merkle_nodes(&mut store, base_root, left_root, right_root, &[]);
    assert!(res.is_err(), "Must conflict on ModifyDelete");

    let conflict: MergeConflict = res.unwrap_err();
    assert_eq!(conflict.reason, ConflictReason::ModifyDeleteConflict);
    assert_eq!(conflict.path, vec!["target".to_string()]);
    assert_eq!(conflict.base_digest, Some(d_base_target));
    assert_eq!(
        conflict.left_digest,
        Some(d_left_target),
        "Left modified the key, so left_digest MUST be the modified child digest"
    );
    assert_ne!(
        conflict.left_digest,
        Some(left_root),
        "left_digest MUST NOT be the composite parent root digest"
    );
    assert_eq!(
        conflict.right_digest, None,
        "Right deleted the key, so right_digest MUST be None"
    );
}

#[test]
fn test_rev_cor_006_hierarchical_deep_delete_modify_and_modify_delete() {
    let mut store = MerkleStore::new();

    // Tree hierarchy: Root -> "pkg" -> "sub" -> "leaf"
    let d_leaf_base = store.insert("func", "calc_v0", BTreeMap::new()).unwrap();
    let mut sub_base_children = BTreeMap::new();
    sub_base_children.insert("leaf".into(), d_leaf_base);
    let d_sub_base = store.insert("dir", "sub", sub_base_children).unwrap();

    let mut pkg_base_children = BTreeMap::new();
    pkg_base_children.insert("sub".into(), d_sub_base);
    let d_pkg_base = store.insert("dir", "pkg", pkg_base_children).unwrap();

    let mut root_base_children = BTreeMap::new();
    root_base_children.insert("pkg".into(), d_pkg_base);
    let root_base = store.insert("root", "project", root_base_children).unwrap();

    // 1. Deep Delete on Left, Deep Modify on Right
    let d_leaf_right = store.insert("func", "calc_vRight", BTreeMap::new()).unwrap();
    let mut sub_right_children = BTreeMap::new();
    sub_right_children.insert("leaf".into(), d_leaf_right);
    let d_sub_right = store.insert("dir", "sub", sub_right_children).unwrap();

    let mut pkg_right_children = BTreeMap::new();
    pkg_right_children.insert("sub".into(), d_sub_right);
    let d_pkg_right = store.insert("dir", "pkg", pkg_right_children).unwrap();

    let mut root_right_children = BTreeMap::new();
    root_right_children.insert("pkg".into(), d_pkg_right);
    let root_right = store.insert("root", "project", root_right_children).unwrap();

    // Left deletes "leaf" inside "sub"
    let sub_left_children = BTreeMap::new(); // empty!
    let d_sub_left = store.insert("dir", "sub", sub_left_children).unwrap();

    let mut pkg_left_children = BTreeMap::new();
    pkg_left_children.insert("sub".into(), d_sub_left);
    let d_pkg_left = store.insert("dir", "pkg", pkg_left_children).unwrap();

    let mut root_left_children = BTreeMap::new();
    root_left_children.insert("pkg".into(), d_pkg_left);
    let root_left = store.insert("root", "project", root_left_children).unwrap();

    // Deep Delete-Modify conflict
    let err_dm = merge_merkle_nodes(&mut store, root_base, root_left, root_right, &[]).unwrap_err();
    assert_eq!(err_dm.reason, ConflictReason::DeleteModifyConflict);
    assert_eq!(err_dm.path, vec!["pkg".to_string(), "sub".to_string(), "leaf".to_string()]);
    assert_eq!(err_dm.base_digest, Some(d_leaf_base));
    assert_eq!(err_dm.left_digest, None);
    assert_eq!(err_dm.right_digest, Some(d_leaf_right));

    // Deep Modify-Delete conflict (invert left and right)
    let err_md = merge_merkle_nodes(&mut store, root_base, root_right, root_left, &[]).unwrap_err();
    assert_eq!(err_md.reason, ConflictReason::ModifyDeleteConflict);
    assert_eq!(err_md.path, vec!["pkg".to_string(), "sub".to_string(), "leaf".to_string()]);
    assert_eq!(err_md.base_digest, Some(d_leaf_base));
    assert_eq!(err_md.left_digest, Some(d_leaf_right));
    assert_eq!(err_md.right_digest, None);
}

#[test]
fn test_rev_cor_006_clean_deletions_do_not_produce_false_conflicts() {
    let mut store = MerkleStore::new();

    let d_a = store.insert("func", "a", BTreeMap::new()).unwrap();
    let d_b = store.insert("func", "b", BTreeMap::new()).unwrap();
    let d_c = store.insert("func", "c", BTreeMap::new()).unwrap();

    let mut base_children = BTreeMap::new();
    base_children.insert("a".into(), d_a);
    base_children.insert("b".into(), d_b);
    base_children.insert("c".into(), d_c);
    let base_root = store.insert("mod", "root", base_children).unwrap();

    // Left deletes "a", Right does not touch "a"
    let mut left_children = BTreeMap::new();
    left_children.insert("b".into(), d_b);
    left_children.insert("c".into(), d_c);
    let left_root = store.insert("mod", "root", left_children).unwrap();

    // Right deletes "b", Left does not touch "b"
    let mut right_children = BTreeMap::new();
    right_children.insert("a".into(), d_a);
    right_children.insert("c".into(), d_c);
    let right_root = store.insert("mod", "root", right_children).unwrap();

    // Both cleanly delete their respective disjoint keys
    let merged_root = merge_merkle_nodes(&mut store, base_root, left_root, right_root, &[]).unwrap();
    let merged_node = store.get(&merged_root).unwrap();

    // "a" deleted by left, "b" deleted by right, "c" untouched by both
    assert_eq!(merged_node.children.get("a"), None);
    assert_eq!(merged_node.children.get("b"), None);
    assert_eq!(merged_node.children.get("c"), Some(&d_c));

    // Both delete "c" concurrently: must cleanly resolve to deleted
    let mut left_del_c = BTreeMap::new();
    left_del_c.insert("a".into(), d_a);
    let left_del_c_root = store.insert("mod", "root", left_del_c).unwrap();

    let mut right_del_c = BTreeMap::new();
    right_del_c.insert("a".into(), d_a);
    let right_del_c_root = store.insert("mod", "root", right_del_c).unwrap();

    let merged_both_del =
        merge_merkle_nodes(&mut store, base_root, left_del_c_root, right_del_c_root, &[]).unwrap();
    let merged_both_del_node = store.get(&merged_both_del).unwrap();
    assert_eq!(merged_both_del_node.children.get("a"), Some(&d_a));
    assert_eq!(merged_both_del_node.children.get("b"), None);
    assert_eq!(merged_both_del_node.children.get("c"), None);
}

// ============================================================================
// PART 2: REV-COR-009 Declaration BLAKE3 Hash Alpha-Equivalence Tests
// ============================================================================

#[test]
fn test_rev_cor_009_parameter_alpha_equivalence() {
    let decl1 = Declaration::Func(LambdaNode {
        name: Some("add_fn".into()),
        params: vec![
            Param {
                name: "first_arg".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
            Param {
                name: "second_arg".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
        ],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Binary {
            op: BinaryOp::Add,
            lhs: Box::new(Expr::Var("first_arg".into())),
            rhs: Box::new(Expr::Var("second_arg".into())),
        }),
    });

    let decl2 = Declaration::Func(LambdaNode {
        name: Some("add_fn".into()),
        params: vec![
            Param {
                name: "x".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
            Param {
                name: "y".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
        ],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Binary {
            op: BinaryOp::Add,
            lhs: Box::new(Expr::Var("x".into())),
            rhs: Box::new(Expr::Var("y".into())),
        }),
    });

    assert_eq!(
        compute_decl_hash(&decl1),
        compute_decl_hash(&decl2),
        "Functions differing only in parameter names must have identical BLAKE3 digests"
    );
}

#[test]
fn test_rev_cor_009_nested_let_and_let_mut_alpha_equivalence() {
    let decl1 = Declaration::Func(LambdaNode {
        name: Some("compute".into()),
        params: vec![Param {
            name: "param_in".into(),
            ty: Type::Primitive(PrimitiveType::U64),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Let {
            name: "step_one".into(),
            val: Box::new(Expr::Binary {
                op: BinaryOp::Add,
                lhs: Box::new(Expr::Var("param_in".into())),
                rhs: Box::new(Expr::Const(Literal::U64(1))),
            }),
            body: Box::new(Expr::LetMut {
                name: "mutable_acc".into(),
                val: Box::new(Expr::Binary {
                    op: BinaryOp::Mul,
                    lhs: Box::new(Expr::Var("step_one".into())),
                    rhs: Box::new(Expr::Const(Literal::U64(2))),
                }),
                body: Box::new(Expr::AssignMut {
                    target: "mutable_acc".into(),
                    val: Box::new(Expr::Binary {
                        op: BinaryOp::Add,
                        lhs: Box::new(Expr::Var("mutable_acc".into())),
                        rhs: Box::new(Expr::Const(Literal::U64(5))),
                    }),
                    body: Box::new(Expr::Var("mutable_acc".into())),
                }),
            }),
        }),
    });

    let decl2 = Declaration::Func(LambdaNode {
        name: Some("compute".into()),
        params: vec![Param {
            name: "input_val".into(),
            ty: Type::Primitive(PrimitiveType::U64),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Let {
            name: "tmp".into(),
            val: Box::new(Expr::Binary {
                op: BinaryOp::Add,
                lhs: Box::new(Expr::Var("input_val".into())),
                rhs: Box::new(Expr::Const(Literal::U64(1))),
            }),
            body: Box::new(Expr::LetMut {
                name: "m".into(),
                val: Box::new(Expr::Binary {
                    op: BinaryOp::Mul,
                    lhs: Box::new(Expr::Var("tmp".into())),
                    rhs: Box::new(Expr::Const(Literal::U64(2))),
                }),
                body: Box::new(Expr::AssignMut {
                    target: "m".into(),
                    val: Box::new(Expr::Binary {
                        op: BinaryOp::Add,
                        lhs: Box::new(Expr::Var("m".into())),
                        rhs: Box::new(Expr::Const(Literal::U64(5))),
                    }),
                    body: Box::new(Expr::Var("m".into())),
                }),
            }),
        }),
    });

    assert_eq!(
        compute_decl_hash(&decl1),
        compute_decl_hash(&decl2),
        "Functions differing in Let and LetMut variable names must have identical BLAKE3 digests"
    );
}

#[test]
fn test_rev_cor_009_contracts_alpha_equivalence() {
    let decl1 = Declaration::Func(LambdaNode {
        name: Some("contracted_fn".into()),
        params: vec![Param {
            name: "n".into(),
            ty: Type::Primitive(PrimitiveType::U64),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec!["pure".into()],
        preconditions: vec![Expr::Binary {
            op: BinaryOp::Gt,
            lhs: Box::new(Expr::Var("n".into())),
            rhs: Box::new(Expr::Const(Literal::U64(0))),
        }],
        postconditions: vec![Expr::Binary {
            op: BinaryOp::Gt,
            lhs: Box::new(Expr::Var("ret".into())),
            rhs: Box::new(Expr::Var("n".into())),
        }],
        body: Box::new(Expr::Binary {
            op: BinaryOp::Add,
            lhs: Box::new(Expr::Var("n".into())),
            rhs: Box::new(Expr::Const(Literal::U64(1))),
        }),
    });

    let decl2 = Declaration::Func(LambdaNode {
        name: Some("contracted_fn".into()),
        params: vec![Param {
            name: "param_val".into(),
            ty: Type::Primitive(PrimitiveType::U64),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec!["pure".into()],
        preconditions: vec![Expr::Binary {
            op: BinaryOp::Gt,
            lhs: Box::new(Expr::Var("param_val".into())),
            rhs: Box::new(Expr::Const(Literal::U64(0))),
        }],
        postconditions: vec![Expr::Binary {
            op: BinaryOp::Gt,
            lhs: Box::new(Expr::Var("ret".into())),
            rhs: Box::new(Expr::Var("param_val".into())),
        }],
        body: Box::new(Expr::Binary {
            op: BinaryOp::Add,
            lhs: Box::new(Expr::Var("param_val".into())),
            rhs: Box::new(Expr::Const(Literal::U64(1))),
        }),
    });

    assert_eq!(
        compute_decl_hash(&decl1),
        compute_decl_hash(&decl2),
        "Contracts referencing renamed parameters must have identical BLAKE3 digests"
    );
}

#[test]
fn test_rev_cor_009_non_alpha_equivalent_declarations_have_distinct_hashes() {
    let base = Declaration::Func(LambdaNode {
        name: Some("f".into()),
        params: vec![
            Param {
                name: "x".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
            Param {
                name: "y".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
        ],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Binary {
            op: BinaryOp::Sub,
            lhs: Box::new(Expr::Var("x".into())),
            rhs: Box::new(Expr::Var("y".into())),
        }),
    });

    let base_hash = compute_decl_hash(&base);

    // 1. Swapped de Bruijn arguments (y - x instead of x - y)
    let swapped_args = Declaration::Func(LambdaNode {
        name: Some("f".into()),
        params: vec![
            Param {
                name: "x".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
            Param {
                name: "y".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
        ],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Binary {
            op: BinaryOp::Sub,
            lhs: Box::new(Expr::Var("y".into())),
            rhs: Box::new(Expr::Var("x".into())),
        }),
    });
    assert_ne!(
        base_hash,
        compute_decl_hash(&swapped_args),
        "Swapping variable references changes de Bruijn index and must yield distinct hash"
    );

    // 2. Different operator (+ instead of -)
    let diff_op = Declaration::Func(LambdaNode {
        name: Some("f".into()),
        params: vec![
            Param {
                name: "x".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
            Param {
                name: "y".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
        ],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Binary {
            op: BinaryOp::Add,
            lhs: Box::new(Expr::Var("x".into())),
            rhs: Box::new(Expr::Var("y".into())),
        }),
    });
    assert_ne!(base_hash, compute_decl_hash(&diff_op));

    // 3. Different function name
    let diff_name = Declaration::Func(LambdaNode {
        name: Some("g".into()),
        params: vec![
            Param {
                name: "x".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
            Param {
                name: "y".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
        ],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Binary {
            op: BinaryOp::Sub,
            lhs: Box::new(Expr::Var("x".into())),
            rhs: Box::new(Expr::Var("y".into())),
        }),
    });
    assert_ne!(base_hash, compute_decl_hash(&diff_name));

    // 4. Different parameter type (U32 instead of U64)
    let diff_type = Declaration::Func(LambdaNode {
        name: Some("f".into()),
        params: vec![
            Param {
                name: "x".into(),
                ty: Type::Primitive(PrimitiveType::U32),
                is_borrow: false,
            },
            Param {
                name: "y".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
        ],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Binary {
            op: BinaryOp::Sub,
            lhs: Box::new(Expr::Var("x".into())),
            rhs: Box::new(Expr::Var("y".into())),
        }),
    });
    assert_ne!(base_hash, compute_decl_hash(&diff_type));

    // 5. Different borrow status
    let diff_borrow = Declaration::Func(LambdaNode {
        name: Some("f".into()),
        params: vec![
            Param {
                name: "x".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: true,
            },
            Param {
                name: "y".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
        ],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Binary {
            op: BinaryOp::Sub,
            lhs: Box::new(Expr::Var("x".into())),
            rhs: Box::new(Expr::Var("y".into())),
        }),
    });
    assert_ne!(base_hash, compute_decl_hash(&diff_borrow));

    // 6. Free variable reference (external callee)
    let free_var_a = Declaration::Func(LambdaNode {
        name: Some("f".into()),
        params: vec![],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Var("external_symbol_A".into())),
    });
    let free_var_b = Declaration::Func(LambdaNode {
        name: Some("f".into()),
        params: vec![],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Var("external_symbol_B".into())),
    });
    assert_ne!(
        compute_decl_hash(&free_var_a),
        compute_decl_hash(&free_var_b),
        "Free variable references must not be erased as bound variables"
    );
}
