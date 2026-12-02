#![forbid(unsafe_code)]

use axiom_core::cnf::{canonical_topological_sort, compute_decl_hash, validate_declaration_order};
use axiom_core::error::CoreError;
use axiom_core::ir::memory::MemoryOp;
use axiom_core::ir::nodes::{BinaryOp, Expr, Literal};
use axiom_core::ir::regions::{Declaration, LambdaNode};
use axiom_core::ir::types::{Param, PrimitiveType, Type};
use axiom_core::merge::{merge_merkle_nodes, ConflictReason};
use axiom_core::merkle::{compute_commutative_digest, compute_digest, Digest, MerkleNode, MerkleStore};
use axiom_core::rosetta::build_rosetta_03_perceus_tree_fusion;
use std::collections::BTreeMap;

#[test]
fn test_swm_022_binary_commutative_3way_merge_preserves_canonical_digest() {
    let mut store = MerkleStore::new();

    let a = store.insert("var", "a_init", BTreeMap::new()).unwrap();
    let b = store.insert("var", "b_init", BTreeMap::new()).unwrap();
    let base = store.insert_commutative("add", a, b).unwrap();

    // Left edits `a -> a_new`, Right edits `b -> b_new` (choose several payloads so digest order flips too)
    let a_new = store.insert("var", "zzz_a_updated_999", BTreeMap::new()).unwrap();
    let b_new = store.insert("var", "aaa_b_updated_000", BTreeMap::new()).unwrap();

    let left = store.insert_commutative("add", a_new, b).unwrap();
    let right = store.insert_commutative("add", a, b_new).unwrap();

    let merged_lr = merge_merkle_nodes(&mut store, base, left, right, &[])
        .expect("Disjoint edits on binary commutative node must merge cleanly");
    let merged_rl = merge_merkle_nodes(&mut store, base, right, left, &[])
        .expect("Reverse binary commutative merge must succeed");

    let expected = compute_commutative_digest("add", a_new, b_new);
    assert_eq!(merged_lr, expected, "Merged digest must equal canonical commutative digest");
    assert_eq!(merged_lr, merged_rl, "Binary commutative merge must be symmetric");

    let merged_node = store.get(&merged_lr).unwrap();
    assert_eq!(merged_node.attrs, "commutative");
    let (min_d, max_d) = if a_new <= b_new { (a_new, b_new) } else { (b_new, a_new) };
    assert_eq!(merged_node.children.get("0"), Some(&min_d));
    assert_eq!(merged_node.children.get("1"), Some(&max_d));
}

#[test]
fn test_swm_022_base_tag_mismatch_and_commutative_attr_mismatch_rejected() {
    let mut store = MerkleStore::new();

    let c1 = store.insert("lit", "1", BTreeMap::new()).unwrap();
    let c2 = store.insert("lit", "2", BTreeMap::new()).unwrap();
    let c3 = store.insert("lit", "3", BTreeMap::new()).unwrap();

    let mut base_ch = BTreeMap::new();
    base_ch.insert("0".into(), c1);
    let base = store.insert("sub", "std", base_ch).unwrap();

    let mut left_ch = BTreeMap::new();
    left_ch.insert("0".into(), c2);
    let left = store.insert("mul", "std", left_ch).unwrap();

    let mut right_ch = BTreeMap::new();
    right_ch.insert("0".into(), c3);
    let right = store.insert("mul", "std", right_ch).unwrap();

    let err = merge_merkle_nodes(&mut store, base, left, right, &[]).unwrap_err();
    assert_eq!(err.reason, ConflictReason::TagMismatch);

    // Binary commutative vs standard attribute mismatch
    let comm_base = store.insert_commutative("add", c1, c2).unwrap();
    let comm_left = store.insert_commutative("add", c1, c3).unwrap();
    let plain_right = store.insert("add", "plain", BTreeMap::new()).unwrap();
    let attr_err = merge_merkle_nodes(&mut store, comm_base, comm_left, plain_right, &[]).unwrap_err();
    assert_eq!(attr_err.reason, ConflictReason::AtomicOverwrite);
}

#[test]
fn test_swm_022_top_down_insert_and_merge_enforce_256_depth_cap() {
    // Precompute valid content-addressed digests for a 300-deep chain, then insert TOP-DOWN (root -> leaf)
    let depth = 300usize;
    let mut specs: Vec<(String, String, BTreeMap<String, Digest>, Digest)> = Vec::with_capacity(depth + 1);

    let leaf_children = BTreeMap::new();
    let leaf_digest = compute_digest("leaf", "0", &leaf_children);
    specs.push(("leaf".into(), "0".into(), leaf_children, leaf_digest));

    for i in 1..=depth {
        let prev_d = specs[i - 1].3;
        let mut ch = BTreeMap::new();
        ch.insert("next".into(), prev_d);
        let attrs = format!("{i}");
        let d = compute_digest("chain", &attrs, &ch);
        specs.push(("chain".into(), attrs, ch, d));
    }

    // Insert from root (index 300) down to leaf (index 0)
    let mut top_down_store = MerkleStore::new();
    let mut hit_limit = false;
    for (tag, attrs, ch, _) in specs.iter().rev() {
        match top_down_store.insert(tag.clone(), attrs.clone(), ch.clone()) {
            Ok(_) => {}
            Err(CoreError::RecursionLimitExceeded(_)) => {
                hit_limit = true;
                break;
            }
            Err(other) => panic!("Unexpected error during top-down insert: {other:?}"),
        }
    }
    assert!(
        hit_limit,
        "Top-down MerkleStore::insert of 300-deep chain must trigger RecursionLimitExceeded at depth > 256"
    );

    // Even if store.nodes is populated directly bypassing insert(), merge_merkle_nodes must cap recursion at 256
    let mut raw_store = MerkleStore::new();
    let build_raw_chain = |store: &mut MerkleStore, branch_label: &str| -> Digest {
        let leaf_tag = format!("leaf_{branch_label}");
        let mut prev = compute_digest(&leaf_tag, "0", &BTreeMap::new());
        store.nodes.insert(
            prev,
            MerkleNode {
                tag: leaf_tag,
                attrs: "0".into(),
                children: BTreeMap::new(),
                digest: prev,
            },
        );
        for i in 1..=300 {
            let mut ch = BTreeMap::new();
            ch.insert("c".into(), prev);
            let attrs = format!("{i}");
            let d = compute_digest("node", &attrs, &ch);
            store.nodes.insert(
                d,
                MerkleNode {
                    tag: "node".into(),
                    attrs,
                    children: ch,
                    digest: d,
                },
            );
            prev = d;
        }
        prev
    };

    let r_base = build_raw_chain(&mut raw_store, "base");
    let r_left = build_raw_chain(&mut raw_store, "left");
    let r_right = build_raw_chain(&mut raw_store, "right");

    let merge_res = merge_merkle_nodes(&mut raw_store, r_base, r_left, r_right, &[]);
    assert!(
        merge_res.is_err(),
        "merge_merkle_nodes must reject chains deeper than 256 without overflowing the call stack"
    );
}

#[test]
fn test_swm_023_parameter_and_let_shadowing_not_flagged_as_forward_reference() {
    // `helper` has parameter `val` and local `let later = ...`, followed by `fn val()` and `fn later()`
    let helper = Declaration::Func(LambdaNode {
        name: Some("helper".into()),
        params: vec![Param {
            name: "val".into(),
            ty: Type::Primitive(PrimitiveType::U64),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec!["pure".into()],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Let {
            name: "later".into(),
            val: Box::new(Expr::Binary {
                op: BinaryOp::Add,
                lhs: Box::new(Expr::Var("val".into())),
                rhs: Box::new(Expr::Const(Literal::U64(1))),
            }),
            body: Box::new(Expr::Var("later".into())),
        }),
    });

    let val_fn = Declaration::Func(LambdaNode {
        name: Some("val".into()),
        params: vec![],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec!["pure".into()],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Call {
            func: Box::new(Expr::Var("helper".into())),
            args: vec![Expr::Const(Literal::U64(10))],
        }),
    });

    let later_fn = Declaration::Func(LambdaNode {
        name: Some("later".into()),
        params: vec![],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec!["pure".into()],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Call {
            func: Box::new(Expr::Var("val".into())),
            args: vec![],
        }),
    });

    let decls = vec![helper, val_fn, later_fn];
    validate_declaration_order(&decls)
        .expect("Shadowed parameter `val` and local `let later` must not trigger IllegalForwardReference");
    let sorted = canonical_topological_sort(&decls).expect("Topological sort must succeed");
    assert_eq!(sorted.len(), 3);

    // RecordConstruct referencing a later TypeDef MUST still be caught as IllegalForwardReference
    let bad_ctor_fn = Declaration::Func(LambdaNode {
        name: Some("make_pt".into()),
        params: vec![],
        ret_type: Type::Primitive(PrimitiveType::Unit),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::RecordConstruct {
            ctor: "FuturePoint".into(),
            fields: vec![],
        }),
    });
    let future_typedef = Declaration::TypeDef {
        name: "FuturePoint".into(),
        ty: Type::Record(vec![]),
    };
    assert!(matches!(
        validate_declaration_order(&[bad_ctor_fn, future_typedef]),
        Err(CoreError::IllegalForwardReference { symbol, .. }) if symbol == "FuturePoint"
    ));
}

#[test]
fn test_swm_023_nested_lambda_alpha_equivalence_captures_outer_env() {
    let make_outer = |outer_p1: &str, outer_p2: &str, inner_p: &str, captured: &str| {
        Declaration::Func(LambdaNode {
            name: Some("hof".into()),
            params: vec![
                Param {
                    name: outer_p1.into(),
                    ty: Type::Primitive(PrimitiveType::U64),
                    is_borrow: false,
                },
                Param {
                    name: outer_p2.into(),
                    ty: Type::Primitive(PrimitiveType::U64),
                    is_borrow: false,
                },
            ],
            ret_type: Type::Primitive(PrimitiveType::U64),
            effects: vec!["pure".into()],
            preconditions: vec![],
            postconditions: vec![],
            body: Box::new(Expr::Lambda(LambdaNode {
                name: None,
                params: vec![Param {
                    name: inner_p.into(),
                    ty: Type::Primitive(PrimitiveType::U64),
                    is_borrow: false,
                }],
                ret_type: Type::Primitive(PrimitiveType::U64),
                effects: vec!["pure".into()],
                preconditions: vec![],
                postconditions: vec![],
                body: Box::new(Expr::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(Expr::Var(captured.into())),
                    rhs: Box::new(Expr::Var(inner_p.into())),
                }),
            })),
        })
    };

    // f1 and f2 capture the FIRST outer parameter under alpha-renamed identifiers
    let f1 = make_outer("x", "y", "k", "x");
    let f2 = make_outer("alpha", "beta", "m", "alpha");
    // f3 captures the SECOND outer parameter (semantically distinct!)
    let f3 = make_outer("alpha", "beta", "m", "beta");

    assert_eq!(
        compute_decl_hash(&f1),
        compute_decl_hash(&f2),
        "Alpha-equivalent nested closures capturing outer binders must produce identical BLAKE3 hashes"
    );
    assert_ne!(
        compute_decl_hash(&f1),
        compute_decl_hash(&f3),
        "Nested closures capturing distinct outer parameters must produce distinct BLAKE3 hashes"
    );
}

#[test]
fn test_swm_027_rosetta_03_projects_fields_before_drop_reuse() {
    let omega = build_rosetta_03_perceus_tree_fusion();
    let Declaration::Func(fuse_fn) = &omega.declarations[1] else {
        panic!("Expected fuse_node Func declaration");
    };

    // Walk nested Let bindings to reach the inner Block([DropReuse("t"), Reuse { args, .. }])
    let mut curr = fuse_fn.body.as_ref();
    let mut let_count = 0;
    while let Expr::Let { body, .. } = curr {
        let_count += 1;
        curr = body.as_ref();
    }
    assert_eq!(let_count, 3, "Rosetta 03 must bind all 3 fields before DropReuse('t')");

    let Expr::Block(stmts) = curr else {
        panic!("Expected inner Block, got {curr:?}");
    };
    assert!(matches!(&stmts[0], Expr::Memory(MemoryOp::DropReuse(n)) if n == "t"));
    let Expr::Memory(MemoryOp::Reuse { args, .. }) = &stmts[1] else {
        panic!("Expected Reuse after DropReuse");
    };
    for arg in args {
        assert!(
            matches!(arg, Expr::Var(v) if v != "t"),
            "Reuse args must not access freed `t` after DropReuse: got {arg:?}"
        );
    }
}
