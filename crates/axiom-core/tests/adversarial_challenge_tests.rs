#![forbid(unsafe_code)]

use axiom_core::cnf::top_sort::{
    canonical_topological_sort, compute_decl_hash, validate_declaration_order,
};
use axiom_core::error::CoreError;
use axiom_core::ir::nodes::{BinaryOp, Expr, Literal};
use axiom_core::ir::regions::{Declaration, LambdaNode};
use axiom_core::ir::types::{Param, PrimitiveType, Type};
use axiom_core::merge::conflict::{ConflictReason, MergeConflict};
use axiom_core::merge::three_way::merge_merkle_nodes;
use axiom_core::merkle::MerkleStore;
use std::collections::BTreeMap;

// ============================================================================
// Helper builders for declarations
// ============================================================================

fn make_func(name: &str, body_var: &str) -> Declaration {
    Declaration::Func(LambdaNode {
        name: Some(name.into()),
        params: vec![],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Var(body_var.into())),
    })
}

fn make_func_calling(name: &str, callee: &str) -> Declaration {
    Declaration::Func(LambdaNode {
        name: Some(name.into()),
        params: vec![],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Call {
            func: Box::new(Expr::Var(callee.into())),
            args: vec![],
        }),
    })
}

fn make_func_with_param_type(name: &str, type_name: &str) -> Declaration {
    Declaration::Func(LambdaNode {
        name: Some(name.into()),
        params: vec![Param {
            name: "arg".into(),
            ty: Type::Var(type_name.into()),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::Unit),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Var("unit".into())),
    })
}

fn make_typedef(name: &str) -> Declaration {
    Declaration::TypeDef {
        name: name.into(),
        ty: Type::Primitive(PrimitiveType::U64),
    }
}

// ============================================================================
// 1. 3-WAY MERKLE MERGE: 0.00% False Conflicts Guarantee on Disjoint Edits
// ============================================================================

#[test]
fn test_3way_merge_deep_hierarchical_disjoint_edits() {
    let mut store = MerkleStore::new();

    // Create a 3-level tree:
    // Root -> [subA, subB]
    // subA -> [fA1, fA2]
    // subB -> [fB1, fB2]
    let fa1_base = store.insert("func", "fa1_v0", BTreeMap::new()).unwrap();
    let fa2_base = store.insert("func", "fa2_v0", BTreeMap::new()).unwrap();
    let mut sub_a_base_children = BTreeMap::new();
    sub_a_base_children.insert("fa1".into(), fa1_base);
    sub_a_base_children.insert("fa2".into(), fa2_base);
    let sub_a_base = store.insert("dir", "subA", sub_a_base_children).unwrap();

    let fb1_base = store.insert("func", "fb1_v0", BTreeMap::new()).unwrap();
    let fb2_base = store.insert("func", "fb2_v0", BTreeMap::new()).unwrap();
    let mut sub_b_base_children = BTreeMap::new();
    sub_b_base_children.insert("fb1".into(), fb1_base);
    sub_b_base_children.insert("fb2".into(), fb2_base);
    let sub_b_base = store.insert("dir", "subB", sub_b_base_children).unwrap();

    let mut root_base_children = BTreeMap::new();
    root_base_children.insert("subA".into(), sub_a_base);
    root_base_children.insert("subB".into(), sub_b_base);
    let root_base = store.insert("root", "proj", root_base_children).unwrap();

    // Left agent: edits fa1, adds fa3, leaves subB completely unchanged
    let fa1_left = store.insert("func", "fa1_vLeft", BTreeMap::new()).unwrap();
    let fa3_left = store.insert("func", "fa3_vLeft", BTreeMap::new()).unwrap();
    let mut sub_a_left_children = BTreeMap::new();
    sub_a_left_children.insert("fa1".into(), fa1_left);
    sub_a_left_children.insert("fa2".into(), fa2_base);
    sub_a_left_children.insert("fa3".into(), fa3_left);
    let sub_a_left = store.insert("dir", "subA", sub_a_left_children).unwrap();

    let mut root_left_children = BTreeMap::new();
    root_left_children.insert("subA".into(), sub_a_left);
    root_left_children.insert("subB".into(), sub_b_base); // unchanged
    let root_left = store.insert("root", "proj", root_left_children).unwrap();

    // Right agent: leaves subA untouched, edits fb2, deletes fb1
    let fb2_right = store.insert("func", "fb2_vRight", BTreeMap::new()).unwrap();
    let mut sub_b_right_children = BTreeMap::new();
    // fb1 deleted!
    sub_b_right_children.insert("fb2".into(), fb2_right);
    let sub_b_right = store.insert("dir", "subB", sub_b_right_children).unwrap();

    let mut root_right_children = BTreeMap::new();
    root_right_children.insert("subA".into(), sub_a_base); // unchanged
    root_right_children.insert("subB".into(), sub_b_right);
    let root_right = store.insert("root", "proj", root_right_children).unwrap();

    // Perform 3-way Merkle merge
    let merged_root = merge_merkle_nodes(&mut store, root_base, root_left, root_right, &[]).unwrap();
    let merged_node = store.get(&merged_root).unwrap();

    // Verify subA
    let merged_sub_a_digest = merged_node.children.get("subA").unwrap();
    let merged_sub_a = store.get(merged_sub_a_digest).unwrap();
    assert_eq!(merged_sub_a.children.get("fa1"), Some(&fa1_left));
    assert_eq!(merged_sub_a.children.get("fa2"), Some(&fa2_base));
    assert_eq!(merged_sub_a.children.get("fa3"), Some(&fa3_left));

    // Verify subB
    let merged_sub_b_digest = merged_node.children.get("subB").unwrap();
    let merged_sub_b = store.get(merged_sub_b_digest).unwrap();
    assert_eq!(merged_sub_b.children.get("fb1"), None); // deleted cleanly
    assert_eq!(merged_sub_b.children.get("fb2"), Some(&fb2_right));
}

#[test]
fn test_3way_merge_monte_carlo_disjoint_edits_stress() {
    let mut store = MerkleStore::new();
    let trials = 100;
    let mut false_conflicts = 0;

    for trial in 0..trials {
        // Base module with 10 functions
        let mut base_children = BTreeMap::new();
        for i in 0..10 {
            let fn_d = store
                .insert("func", format!("body_{i}_base"), BTreeMap::new())
                .unwrap();
            base_children.insert(format!("fn_{i}"), fn_d);
        }
        let base_mod = store
            .insert("module", format!("mod_{trial}"), base_children.clone())
            .unwrap();

        // Left edits fn_0..fn_3
        let mut left_children = base_children.clone();
        for i in 0..4 {
            let fn_d = store
                .insert("func", format!("body_{i}_left"), BTreeMap::new())
                .unwrap();
            left_children.insert(format!("fn_{i}"), fn_d);
        }
        let left_mod = store
            .insert("module", format!("mod_{trial}"), left_children)
            .unwrap();

        // Right edits fn_6..fn_9
        let mut right_children = base_children.clone();
        for i in 6..10 {
            let fn_d = store
                .insert("func", format!("body_{i}_right"), BTreeMap::new())
                .unwrap();
            right_children.insert(format!("fn_{i}"), fn_d);
        }
        let right_mod = store
            .insert("module", format!("mod_{trial}"), right_children)
            .unwrap();

        // 3-way merge
        match merge_merkle_nodes(&mut store, base_mod, left_mod, right_mod, &[]) {
            Ok(merged) => {
                let node = store.get(&merged).unwrap();
                assert_eq!(node.children.len(), 10);
            }
            Err(_) => {
                false_conflicts += 1;
            }
        }
    }

    let false_conflict_rate = (false_conflicts as f64) / (trials as f64) * 100.0;
    println!(
        "[MERKLE STRESS AUDIT] Trials={trials}, False Conflicts={false_conflicts}, Rate={false_conflict_rate:.2}%"
    );
    assert_eq!(
        false_conflict_rate, 0.0,
        "False conflict rate on disjoint edits MUST be strictly 0.00%!"
    );
}

#[test]
fn test_3way_merge_concurrent_identical_edits_and_deletions() {
    let mut store = MerkleStore::new();

    let fn_a = store.insert("func", "a_v0", BTreeMap::new()).unwrap();
    let fn_b = store.insert("func", "b_v0", BTreeMap::new()).unwrap();
    let mut base_children = BTreeMap::new();
    base_children.insert("a".into(), fn_a);
    base_children.insert("b".into(), fn_b);
    let base_mod = store.insert("module", "root", base_children).unwrap();

    // Both Left and Right make identical modification to "a"
    let fn_a_v1 = store.insert("func", "a_v1_identical", BTreeMap::new()).unwrap();

    // Both Left and Right delete "b"
    let mut a1_children = BTreeMap::new();
    a1_children.insert("a".into(), fn_a_v1);
    let left_mod = store.insert("module", "root", a1_children).unwrap();

    let mut a2_children = BTreeMap::new();
    a2_children.insert("a".into(), fn_a_v1);
    let right_mod = store.insert("module", "root", a2_children).unwrap();

    let merged = merge_merkle_nodes(&mut store, base_mod, left_mod, right_mod, &[]).unwrap();
    let node = store.get(&merged).unwrap();
    assert_eq!(node.children.get("a"), Some(&fn_a_v1));
    assert_eq!(node.children.get("b"), None);
}

// ============================================================================
// 2. CONFLICT DETECTION: Deterministic Structured MergeConflict Errors
// ============================================================================

#[test]
fn test_conflict_atomic_overwrite_leaf_node() {
    let mut store = MerkleStore::new();

    let base = store.insert("func", "original_body", BTreeMap::new()).unwrap();
    let left = store.insert("func", "left_mutation", BTreeMap::new()).unwrap();
    let right = store.insert("func", "right_mutation", BTreeMap::new()).unwrap();

    let mut b_map = BTreeMap::new();
    b_map.insert("target_fn".into(), base);
    let base_mod = store.insert("module", "root", b_map).unwrap();

    let mut l_map = BTreeMap::new();
    l_map.insert("target_fn".into(), left);
    let left_mod = store.insert("module", "root", l_map).unwrap();

    let mut r_map = BTreeMap::new();
    r_map.insert("target_fn".into(), right);
    let right_mod = store.insert("module", "root", r_map).unwrap();

    let err: MergeConflict =
        merge_merkle_nodes(&mut store, base_mod, left_mod, right_mod, &[]).unwrap_err();

    assert_eq!(err.reason, ConflictReason::AtomicOverwrite);
    assert_eq!(err.path, vec!["target_fn".to_string()]);
    assert_eq!(err.base_digest, Some(base));
    assert_eq!(err.left_digest, Some(left));
    assert_eq!(err.right_digest, Some(right));
}

#[test]
fn test_conflict_concurrent_addition_mismatch() {
    let mut store = MerkleStore::new();

    // Base has no child "helper"
    let base_mod = store.insert("module", "root", BTreeMap::new()).unwrap();

    let left_helper = store.insert("func", "helper_by_left", BTreeMap::new()).unwrap();
    let mut l_map = BTreeMap::new();
    l_map.insert("helper".into(), left_helper);
    let left_mod = store.insert("module", "root", l_map).unwrap();

    let right_helper = store.insert("func", "helper_by_right", BTreeMap::new()).unwrap();
    let mut r_map = BTreeMap::new();
    r_map.insert("helper".into(), right_helper);
    let right_mod = store.insert("module", "root", r_map).unwrap();

    let err = merge_merkle_nodes(&mut store, base_mod, left_mod, right_mod, &[]).unwrap_err();

    assert_eq!(err.reason, ConflictReason::ConcurrentAdditionMismatch);
    assert_eq!(err.path, vec!["helper".to_string()]);
    assert_eq!(err.base_digest, None);
    assert_eq!(err.left_digest, Some(left_helper));
    assert_eq!(err.right_digest, Some(right_helper));
}

#[test]
fn test_conflict_delete_modify_and_modify_delete() {
    let mut store = MerkleStore::new();

    let base_item = store.insert("func", "v0", BTreeMap::new()).unwrap();
    let mut b_map = BTreeMap::new();
    b_map.insert("shared_fn".into(), base_item);
    let base_mod = store.insert("module", "root", b_map).unwrap();

    // Scenario A: Left deletes, Right modifies -> DeleteModifyConflict
    let right_modified = store.insert("func", "v_modified", BTreeMap::new()).unwrap();
    let left_deleted_mod = store.insert("module", "root", BTreeMap::new()).unwrap();

    let mut r_map = BTreeMap::new();
    r_map.insert("shared_fn".into(), right_modified);
    let right_mod = store.insert("module", "root", r_map).unwrap();

    let err_del_mod =
        merge_merkle_nodes(&mut store, base_mod, left_deleted_mod, right_mod, &[]).unwrap_err();
    assert_eq!(err_del_mod.reason, ConflictReason::DeleteModifyConflict);
    assert_eq!(err_del_mod.path, vec!["shared_fn".to_string()]);
    assert_eq!(err_del_mod.base_digest, Some(base_item));
    assert_eq!(err_del_mod.left_digest, None);
    assert_eq!(err_del_mod.right_digest, Some(right_modified));

    // Scenario B: Left modifies, Right deletes -> ModifyDeleteConflict
    let left_modified = store.insert("func", "v_left_mod", BTreeMap::new()).unwrap();
    let mut l_map = BTreeMap::new();
    l_map.insert("shared_fn".into(), left_modified);
    let left_mod = store.insert("module", "root", l_map).unwrap();

    let right_deleted_mod = store.insert("module", "root", BTreeMap::new()).unwrap();

    let err_mod_del =
        merge_merkle_nodes(&mut store, base_mod, left_mod, right_deleted_mod, &[]).unwrap_err();
    assert_eq!(err_mod_del.reason, ConflictReason::ModifyDeleteConflict);
    assert_eq!(err_mod_del.path, vec!["shared_fn".to_string()]);
    assert_eq!(err_mod_del.base_digest, Some(base_item));
    assert_eq!(err_mod_del.left_digest, Some(left_modified));
    assert_eq!(err_mod_del.right_digest, None);
}

#[test]
fn test_conflict_tag_mismatch() {
    let mut store = MerkleStore::new();

    let base = store.insert("func", "common", BTreeMap::new()).unwrap();
    let left = store.insert("expr", "left_mutation", BTreeMap::new()).unwrap();
    let right = store.insert("type_decl", "right_mutation", BTreeMap::new()).unwrap();

    let err = merge_merkle_nodes(&mut store, base, left, right, &["node".into()]).unwrap_err();
    assert_eq!(err.reason, ConflictReason::TagMismatch);
    assert_eq!(err.path, vec!["node".to_string()]);
}

// ============================================================================
// 3. BLAKE3 CNF TOPOLOGICAL SORTER: Forward References & Mutual Cycles
// ============================================================================

#[test]
fn test_topological_sort_direct_forward_reference_rejection() {
    // caller defined at 0, callee defined at 1
    let caller = make_func_calling("caller", "callee");
    let callee = make_func("callee", "x");

    let decls = vec![caller, callee];

    let val_res = validate_declaration_order(&decls);
    assert!(val_res.is_err());
    match val_res.unwrap_err() {
        CoreError::IllegalForwardReference {
            symbol,
            defined_at,
            used_at,
        } => {
            assert_eq!(symbol, "callee");
            assert_eq!(defined_at, 1);
            assert_eq!(used_at, 0);
        }
        other => panic!("Expected IllegalForwardReference, got {other:?}"),
    }
}

#[test]
fn test_topological_sort_type_forward_reference_rejection() {
    // Function takes type 'MyData', but 'MyData' is declared after function
    let func = make_func_with_param_type("process", "MyData");
    let type_def = make_typedef("MyData");

    let decls = vec![func, type_def];

    let val_res = validate_declaration_order(&decls);
    assert!(val_res.is_err());
    match val_res.unwrap_err() {
        CoreError::IllegalForwardReference {
            symbol,
            defined_at,
            used_at,
        } => {
            assert_eq!(symbol, "MyData");
            assert_eq!(defined_at, 1);
            assert_eq!(used_at, 0);
        }
        other => panic!("Expected IllegalForwardReference for type, got {other:?}"),
    }
}

#[test]
fn test_topological_sort_mutual_recursion_2cycle_outside_mutual_block() {
    // f1 calls f2, f2 calls f1
    let f1 = make_func_calling("f1", "f2");
    let f2 = make_func_calling("f2", "f1");

    let decls = vec![f1, f2];

    let sort_res = canonical_topological_sort(&decls);
    assert!(sort_res.is_err());
    assert!(matches!(
        sort_res.unwrap_err(),
        CoreError::IllegalMutualRecursion(_)
    ));
}

#[test]
fn test_topological_sort_mutual_recursion_3cycle_outside_mutual_block() {
    // f1 -> f2 -> f3 -> f1
    let f1 = make_func_calling("f1", "f2");
    let f2 = make_func_calling("f2", "f3");
    let f3 = make_func_calling("f3", "f1");

    let decls = vec![f1, f2, f3];

    let sort_res = canonical_topological_sort(&decls);
    assert!(sort_res.is_err());
    assert!(matches!(
        sort_res.unwrap_err(),
        CoreError::IllegalMutualRecursion(_)
    ));
}

#[test]
fn test_topological_sort_self_recursion_allowed() {
    // Direct self-recursion (calling self) is valid recursion, not external forward reference
    let self_rec = make_func_calling("factorial", "factorial");
    let decls = vec![self_rec];

    assert!(validate_declaration_order(&decls).is_ok());
    assert!(canonical_topological_sort(&decls).is_ok());
}

#[test]
fn test_topological_sort_explicit_mutual_block_success() {
    let f1 = make_func_calling("f1", "f2");
    let f2 = make_func_calling("f2", "f1");

    let mutual_block = Declaration::MutualBlock {
        declarations: vec![f1, f2],
    };

    let decls = vec![mutual_block];
    assert!(validate_declaration_order(&decls).is_ok());
    assert!(canonical_topological_sort(&decls).is_ok());
}

#[test]
fn test_topological_sort_blake3_tie_breaking_50_permutations() {
    // 8 independent declarations
    let names = ["Omega", "Alpha", "Beta", "Gamma", "Delta", "Epsilon", "Zeta", "Eta"];
    let base_decls: Vec<Declaration> = names.iter().map(|n| make_typedef(n)).collect();

    // Canonical baseline sort
    let canonical_baseline = canonical_topological_sort(&base_decls).unwrap();

    // Verify ascending BLAKE3 order in baseline
    let mut prev_hash = [0u8; 32];
    for d in &canonical_baseline {
        let h = compute_decl_hash(d);
        assert!(h >= prev_hash, "Must be sorted in ascending BLAKE3 hash order");
        prev_hash = h;
    }

    // Test 50 cyclic permutations
    for shift in 1..50 {
        let mut permuted = base_decls.clone();
        permuted.rotate_left(shift % base_decls.len());

        let sorted = canonical_topological_sort(&permuted).unwrap();
        assert_eq!(
            sorted, canonical_baseline,
            "Permutation {shift} did not yield canonical normal form!"
        );
    }
}

#[test]
fn test_compute_decl_hash_alpha_equivalence() {
    let f1 = Declaration::Func(LambdaNode {
        name: Some("transform".into()),
        params: vec![Param {
            name: "param_a".into(),
            ty: Type::Primitive(PrimitiveType::U64),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Let {
            name: "local_x".into(),
            val: Box::new(Expr::Binary {
                op: BinaryOp::Add,
                lhs: Box::new(Expr::Var("param_a".into())),
                rhs: Box::new(Expr::Const(Literal::U64(10))),
            }),
            body: Box::new(Expr::Binary {
                op: BinaryOp::Mul,
                lhs: Box::new(Expr::Var("local_x".into())),
                rhs: Box::new(Expr::Const(Literal::U64(2))),
            }),
        }),
    });

    let f2 = Declaration::Func(LambdaNode {
        name: Some("transform".into()),
        params: vec![Param {
            name: "param_b".into(),
            ty: Type::Primitive(PrimitiveType::U64),
            is_borrow: false,
        }],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Let {
            name: "local_y".into(),
            val: Box::new(Expr::Binary {
                op: BinaryOp::Add,
                lhs: Box::new(Expr::Var("param_b".into())),
                rhs: Box::new(Expr::Const(Literal::U64(10))),
            }),
            body: Box::new(Expr::Binary {
                op: BinaryOp::Mul,
                lhs: Box::new(Expr::Var("local_y".into())),
                rhs: Box::new(Expr::Const(Literal::U64(2))),
            }),
        }),
    });

    assert_eq!(
        compute_decl_hash(&f1),
        compute_decl_hash(&f2),
        "Alpha-equivalent functions with different parameter and let-bound variable names must yield identical BLAKE3 hashes"
    );
}

