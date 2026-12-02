use axiom_core::merge::{merge_merkle_nodes, ConflictReason};
use axiom_core::merkle::MerkleStore;
use std::collections::BTreeMap;

#[test]
fn test_algebraic_merkle_3way_merge_disjoint_edits() {
    let mut store = MerkleStore::new();

    // Base module with fn_a and fn_b
    let fn_a_base = store.insert("func", "fn_a_body_v1", BTreeMap::new()).unwrap();
    let fn_b_base = store.insert("func", "fn_b_body_v1", BTreeMap::new()).unwrap();

    let mut base_children = BTreeMap::new();
    base_children.insert("fn_a".into(), fn_a_base);
    base_children.insert("fn_b".into(), fn_b_base);
    let base_mod = store.insert("module", "root", base_children).unwrap();

    // Agent 1 edits fn_a (leaves fn_b unchanged)
    let fn_a_v2 = store.insert("func", "fn_a_body_v2_by_agent1", BTreeMap::new()).unwrap();
    let mut a1_children = BTreeMap::new();
    a1_children.insert("fn_a".into(), fn_a_v2);
    a1_children.insert("fn_b".into(), fn_b_base);
    let a1_mod = store.insert("module", "root", a1_children).unwrap();

    // Agent 2 edits fn_b (leaves fn_a unchanged)
    let fn_b_v2 = store.insert("func", "fn_b_body_v2_by_agent2", BTreeMap::new()).unwrap();
    let mut a2_children = BTreeMap::new();
    a2_children.insert("fn_a".into(), fn_a_base);
    a2_children.insert("fn_b".into(), fn_b_v2);
    let a2_mod = store.insert("module", "root", a2_children).unwrap();

    // 3-way Merkle Merge
    let merged_mod = merge_merkle_nodes(&mut store, base_mod, a1_mod, a2_mod, &[]).unwrap();

    // Inspect merged module
    let merged_node = store.get(&merged_mod).unwrap();
    assert_eq!(merged_node.children.get("fn_a"), Some(&fn_a_v2));
    assert_eq!(merged_node.children.get("fn_b"), Some(&fn_b_v2));
}

#[test]
fn test_algebraic_merkle_3way_merge_disjoint_additions() {
    let mut store = MerkleStore::new();

    // Base module with only fn_main
    let fn_main = store.insert("func", "main", BTreeMap::new()).unwrap();
    let mut base_children = BTreeMap::new();
    base_children.insert("main".into(), fn_main);
    let base_mod = store.insert("module", "root", base_children).unwrap();

    // Agent 1 adds helper1
    let fn_h1 = store.insert("func", "helper1", BTreeMap::new()).unwrap();
    let mut a1_children = BTreeMap::new();
    a1_children.insert("main".into(), fn_main);
    a1_children.insert("helper1".into(), fn_h1);
    let a1_mod = store.insert("module", "root", a1_children).unwrap();

    // Agent 2 adds helper2
    let fn_h2 = store.insert("func", "helper2", BTreeMap::new()).unwrap();
    let mut a2_children = BTreeMap::new();
    a2_children.insert("main".into(), fn_main);
    a2_children.insert("helper2".into(), fn_h2);
    let a2_mod = store.insert("module", "root", a2_children).unwrap();

    // Merge: 0% false conflicts
    let merged_mod = merge_merkle_nodes(&mut store, base_mod, a1_mod, a2_mod, &[]).unwrap();
    let merged_node = store.get(&merged_mod).unwrap();

    assert_eq!(merged_node.children.len(), 3);
    assert_eq!(merged_node.children.get("main"), Some(&fn_main));
    assert_eq!(merged_node.children.get("helper1"), Some(&fn_h1));
    assert_eq!(merged_node.children.get("helper2"), Some(&fn_h2));
}

#[test]
fn test_algebraic_merkle_3way_merge_collision_reporting() {
    let mut store = MerkleStore::new();

    let fn_base = store.insert("func", "base_body", BTreeMap::new()).unwrap();
    let fn_a1 = store.insert("func", "agent1_body", BTreeMap::new()).unwrap();
    let fn_a2 = store.insert("func", "agent2_body", BTreeMap::new()).unwrap();

    let mut b_map = BTreeMap::new();
    b_map.insert("fn".into(), fn_base);
    let base_mod = store.insert("module", "root", b_map).unwrap();

    let mut l_map = BTreeMap::new();
    l_map.insert("fn".into(), fn_a1);
    let left_mod = store.insert("module", "root", l_map).unwrap();

    let mut r_map = BTreeMap::new();
    r_map.insert("fn".into(), fn_a2);
    let right_mod = store.insert("module", "root", r_map).unwrap();

    let conflict = merge_merkle_nodes(&mut store, base_mod, left_mod, right_mod, &[]).unwrap_err();
    assert_eq!(conflict.reason, ConflictReason::AtomicOverwrite);
    assert_eq!(conflict.path, vec!["fn".to_string()]);
}
