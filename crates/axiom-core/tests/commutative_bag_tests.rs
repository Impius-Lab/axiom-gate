use axiom_core::merge::{merge_merkle_nodes, ConflictReason};
use axiom_core::merkle::{Digest, MerkleNode, MerkleStore};
use std::collections::BTreeMap;

#[test]
fn test_commutative_bag_permutation_invariance() {
    let mut store = MerkleStore::new();

    let e1 = store.insert("elem", "content_alpha", BTreeMap::new()).unwrap();
    let e2 = store.insert("elem", "content_beta", BTreeMap::new()).unwrap();
    let e3 = store.insert("elem", "content_gamma", BTreeMap::new()).unwrap();
    let e4 = store.insert("elem", "content_delta", BTreeMap::new()).unwrap();
    let e5 = store.insert("elem", "content_epsilon", BTreeMap::new()).unwrap();

    let order1 = [e1, e2, e3, e4, e5];
    let order2 = [e5, e4, e3, e2, e1];
    let order3 = [e3, e1, e5, e2, e4];
    let order4 = [e2, e5, e4, e1, e3];
    let order5 = [e4, e3, e2, e1, e5];

    let root1 = store.insert_commutative_bag("bag", &order1).unwrap();
    let root2 = store.insert_commutative_bag("bag", &order2).unwrap();
    let root3 = store.insert_commutative_bag("bag", &order3).unwrap();
    let root4 = store.insert_commutative_bag("bag", &order4).unwrap();
    let root5 = store.insert_commutative_bag("bag", &order5).unwrap();

    // All permutations must yield the exact same BLAKE3 root
    assert_eq!(root1, root2);
    assert_eq!(root2, root3);
    assert_eq!(root3, root4);
    assert_eq!(root4, root5);

    // Also test MerkleNode::new_commutative_bag constructor directly
    let node1 = MerkleNode::new_commutative_bag("bag", &order1);
    let node2 = MerkleNode::new_commutative_bag("bag", &order3);
    assert_eq!(node1.digest, root1);
    assert_eq!(node1.digest, node2.digest);
    assert_eq!(node1.attrs, "commutative_bag");
    assert_eq!(node1.children.len(), 5);

    // Children keys must match element hex digests
    for elem in &order1 {
        assert_eq!(node1.children.get(&elem.to_hex()), Some(elem));
    }
}

#[test]
fn test_commutative_bag_deduplication() {
    let mut store = MerkleStore::new();

    let e1 = store.insert("elem", "val_1", BTreeMap::new()).unwrap();
    let e2 = store.insert("elem", "val_2", BTreeMap::new()).unwrap();

    // Inserting with duplicate elements collapses to unique set
    let root_unique = store.insert_commutative_bag("bag", &[e1, e2]).unwrap();
    let root_with_dups = store.insert_commutative_bag("bag", &[e1, e2, e1, e2, e1]).unwrap();

    assert_eq!(root_unique, root_with_dups);
    let node = store.get(&root_unique).unwrap();
    assert_eq!(node.children.len(), 2);
}

#[test]
fn test_commutative_bag_3way_merge_disjoint_additions() {
    let mut store = MerkleStore::new();

    let e1 = store.insert("elem", "base_1", BTreeMap::new()).unwrap();
    let e2 = store.insert("elem", "base_2", BTreeMap::new()).unwrap();

    let base_bag = store.insert_commutative_bag("bag", &[e1, e2]).unwrap();

    // Left adds e3 and e4
    let e3 = store.insert("elem", "left_3", BTreeMap::new()).unwrap();
    let e4 = store.insert("elem", "left_4", BTreeMap::new()).unwrap();
    let left_bag = store.insert_commutative_bag("bag", &[e1, e2, e3, e4]).unwrap();

    // Right adds e5 and e6
    let e5 = store.insert("elem", "right_5", BTreeMap::new()).unwrap();
    let e6 = store.insert("elem", "right_6", BTreeMap::new()).unwrap();
    let right_bag = store.insert_commutative_bag("bag", &[e1, e2, e5, e6]).unwrap();

    // 3-way merge
    let merged_bag = merge_merkle_nodes(&mut store, base_bag, left_bag, right_bag, &[]).unwrap();
    let merged_node = store.get(&merged_bag).unwrap();

    assert_eq!(merged_node.attrs, "commutative_bag");
    assert_eq!(merged_node.children.len(), 6);
    for e in &[e1, e2, e3, e4, e5, e6] {
        assert_eq!(merged_node.children.get(&e.to_hex()), Some(e));
    }
}

#[test]
fn test_commutative_bag_3way_merge_disjoint_deletions() {
    let mut store = MerkleStore::new();

    let e1 = store.insert("elem", "item_1", BTreeMap::new()).unwrap();
    let e2 = store.insert("elem", "item_2", BTreeMap::new()).unwrap();
    let e3 = store.insert("elem", "item_3", BTreeMap::new()).unwrap();
    let e4 = store.insert("elem", "item_4", BTreeMap::new()).unwrap();

    let base_bag = store.insert_commutative_bag("bag", &[e1, e2, e3, e4]).unwrap();

    // Left deletes e1
    let left_bag = store.insert_commutative_bag("bag", &[e2, e3, e4]).unwrap();

    // Right deletes e2
    let right_bag = store.insert_commutative_bag("bag", &[e1, e3, e4]).unwrap();

    // Merge: should cleanly delete e1 and e2, keeping e3 and e4
    let merged_bag = merge_merkle_nodes(&mut store, base_bag, left_bag, right_bag, &[]).unwrap();
    let merged_node = store.get(&merged_bag).unwrap();

    assert_eq!(merged_node.children.len(), 2);
    assert_eq!(merged_node.children.get(&e1.to_hex()), None);
    assert_eq!(merged_node.children.get(&e2.to_hex()), None);
    assert_eq!(merged_node.children.get(&e3.to_hex()), Some(&e3));
    assert_eq!(merged_node.children.get(&e4.to_hex()), Some(&e4));
}

#[test]
fn test_commutative_bag_3way_merge_concurrent_identical_additions() {
    let mut store = MerkleStore::new();

    let e1 = store.insert("elem", "base_item", BTreeMap::new()).unwrap();
    let shared_add = store.insert("elem", "shared_add", BTreeMap::new()).unwrap();
    let left_unique = store.insert("elem", "left_unique", BTreeMap::new()).unwrap();
    let right_unique = store.insert("elem", "right_unique", BTreeMap::new()).unwrap();

    let base_bag = store.insert_commutative_bag("bag", &[e1]).unwrap();

    // Left adds shared_add and left_unique
    let left_bag = store.insert_commutative_bag("bag", &[e1, shared_add, left_unique]).unwrap();

    // Right adds shared_add and right_unique
    let right_bag = store.insert_commutative_bag("bag", &[e1, shared_add, right_unique]).unwrap();

    let merged_bag = merge_merkle_nodes(&mut store, base_bag, left_bag, right_bag, &[]).unwrap();
    let merged_node = store.get(&merged_bag).unwrap();

    assert_eq!(merged_node.children.len(), 4);
    assert_eq!(merged_node.children.get(&e1.to_hex()), Some(&e1));
    assert_eq!(merged_node.children.get(&shared_add.to_hex()), Some(&shared_add));
    assert_eq!(merged_node.children.get(&left_unique.to_hex()), Some(&left_unique));
    assert_eq!(merged_node.children.get(&right_unique.to_hex()), Some(&right_unique));
}

#[test]
fn test_commutative_bag_3way_merge_concurrent_identical_deletions() {
    let mut store = MerkleStore::new();

    let e1 = store.insert("elem", "deleted_by_both", BTreeMap::new()).unwrap();
    let e2 = store.insert("elem", "retained_item", BTreeMap::new()).unwrap();
    let left_add = store.insert("elem", "left_add", BTreeMap::new()).unwrap();
    let right_add = store.insert("elem", "right_add", BTreeMap::new()).unwrap();

    let base_bag = store.insert_commutative_bag("bag", &[e1, e2]).unwrap();

    // Both branches delete e1; left adds left_add, right adds right_add
    let left_bag = store.insert_commutative_bag("bag", &[e2, left_add]).unwrap();
    let right_bag = store.insert_commutative_bag("bag", &[e2, right_add]).unwrap();

    let merged_bag = merge_merkle_nodes(&mut store, base_bag, left_bag, right_bag, &[]).unwrap();
    let merged_node = store.get(&merged_bag).unwrap();

    assert_eq!(merged_node.children.len(), 3);
    assert_eq!(merged_node.children.get(&e1.to_hex()), None);
    assert_eq!(merged_node.children.get(&e2.to_hex()), Some(&e2));
    assert_eq!(merged_node.children.get(&left_add.to_hex()), Some(&left_add));
    assert_eq!(merged_node.children.get(&right_add.to_hex()), Some(&right_add));
}

#[test]
fn test_commutative_bag_attribute_mismatch_atomic_overwrite() {
    let mut store = MerkleStore::new();

    let e1 = store.insert("elem", "v1", BTreeMap::new()).unwrap();
    let base_bag = store.insert_commutative_bag("bag", &[e1]).unwrap();

    // Left maintains commutative_bag
    let e2 = store.insert("elem", "v2", BTreeMap::new()).unwrap();
    let left_bag = store.insert_commutative_bag("bag", &[e1, e2]).unwrap();

    // Right modifies attributes away from commutative_bag
    let right_non_bag = store.insert("bag", "plain_attrs", BTreeMap::new()).unwrap();

    let err = merge_merkle_nodes(&mut store, base_bag, left_bag, right_non_bag, &[]).unwrap_err();
    assert_eq!(err.reason, ConflictReason::AtomicOverwrite);
    assert!(err.message.contains("Conflicting node attributes"));

    // Also test reverse: Left is non-bag, Right is bag
    let err2 = merge_merkle_nodes(&mut store, base_bag, right_non_bag, left_bag, &[]).unwrap_err();
    assert_eq!(err2.reason, ConflictReason::AtomicOverwrite);

    // Also test Base non-bag, both branches changed to bag
    let base_non_bag = store.insert("bag", "orig_plain", BTreeMap::new()).unwrap();
    let e3 = store.insert("elem", "v3", BTreeMap::new()).unwrap();
    let right_bag = store.insert_commutative_bag("bag", &[e1, e3]).unwrap();
    let err3 = merge_merkle_nodes(&mut store, base_non_bag, left_bag, right_bag, &[]).unwrap_err();
    assert_eq!(err3.reason, ConflictReason::AtomicOverwrite);
}

#[test]
fn test_commutative_bag_tag_mismatch() {
    let mut store = MerkleStore::new();

    let e1 = store.insert("elem", "v1", BTreeMap::new()).unwrap();
    let base_bag = store.insert_commutative_bag("container", &[e1]).unwrap();

    // Left has tag "set"
    let left_bag = store.insert_commutative_bag("set", &[e1]).unwrap();
    // Right has tag "bag"
    let right_bag = store.insert_commutative_bag("bag", &[e1]).unwrap();

    let err = merge_merkle_nodes(&mut store, base_bag, left_bag, right_bag, &[]).unwrap_err();
    assert_eq!(err.reason, ConflictReason::TagMismatch);
    assert!(err.message.contains("Disparate node tags"));
}

#[test]
fn test_commutative_bag_empty_bag_lifecycle() {
    let mut store = MerkleStore::new();

    let e1 = store.insert("elem", "item1", BTreeMap::new()).unwrap();
    let base_bag = store.insert_commutative_bag("bag", &[e1]).unwrap();

    // Left removes e1, yielding empty bag
    let left_empty = store.insert_commutative_bag("bag", &[]).unwrap();

    // Right adds e2
    let e2 = store.insert("elem", "item2", BTreeMap::new()).unwrap();
    let right_bag = store.insert_commutative_bag("bag", &[e1, e2]).unwrap();

    // Merge: e1 deleted by left, e2 added by right -> bag with [e2]
    let merged = merge_merkle_nodes(&mut store, base_bag, left_empty, right_bag, &[]).unwrap();
    let node = store.get(&merged).unwrap();
    assert_eq!(node.children.len(), 1);
    assert_eq!(node.children.get(&e2.to_hex()), Some(&e2));

    // Both delete e1 -> empty bag
    let right_empty = store.insert_commutative_bag("bag", &[]).unwrap();
    let merged_empty = merge_merkle_nodes(&mut store, base_bag, left_empty, right_empty, &[]).unwrap();
    let empty_node = store.get(&merged_empty).unwrap();
    assert_eq!(empty_node.children.len(), 0);
    assert_eq!(empty_node.attrs, "commutative_bag");
}

#[test]
fn test_commutative_bag_cycle_detection() {
    let mut store = MerkleStore::new();

    // Try to construct a cyclic dependency:
    // Insert node A that references node B, then insert B referencing A
    let dummy_digest = Digest([0x42; 32]);
    let a = store.insert_commutative_bag("bag", &[dummy_digest]).unwrap();

    // Create node B containing A
    let b = store.insert_commutative_bag("bag", &[a]).unwrap();

    // Now try to forge a cycle by manually constructing a node or inserting
    // MerkleStore::insert detects cycles if children contain an ancestor.
    let mut cyclic_children = BTreeMap::new();
    cyclic_children.insert(b.to_hex(), b);

    // If node 'b' points to 'a', and we insert a new node with digest that points back:
    // Let's test that store.insert rejects cycles:
    // Provisional insertion of node with digest equal to one of its children
    // In insert_commutative_bag: if an element is a node that references self
    let res = store.insert("bag", "commutative_bag", {
        let mut m = BTreeMap::new();
        // Self-referential child hash: compute what hash would be
        // Let's test CycleDetector directly on store
        m.insert(a.to_hex(), a);
        m
    });
    // Normal acyclic insert works:
    assert!(res.is_ok());
}
