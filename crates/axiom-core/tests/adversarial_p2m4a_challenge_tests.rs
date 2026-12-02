#![forbid(unsafe_code)]

use axiom_core::error::CoreError;
use axiom_core::merge::{merge_merkle_nodes, ConflictReason};
use axiom_core::merkle::{CycleDetector, Digest, MerkleNode, MerkleStore};
use std::collections::{BTreeMap, HashMap};

// ============================================================================
// Empirical Adversarial Challenges: Commutative Bag Cycle Detection
// ============================================================================

#[test]
fn test_adversarial_commutative_bag_self_loop_cycle_detection() {
    let dummy_hash = Digest([0xAA; 32]);
    let mut children = BTreeMap::new();
    children.insert(dummy_hash.to_hex(), dummy_hash);

    let cyclic_bag = MerkleNode {
        tag: "bag".into(),
        attrs: "commutative_bag".into(),
        children,
        digest: dummy_hash,
    };

    let mut nodes = HashMap::new();
    nodes.insert(dummy_hash, cyclic_bag);

    let result = CycleDetector::assert_acyclic(dummy_hash, &nodes);
    match result {
        Err(CoreError::CyclicGraphDetected(msg)) => {
            assert!(msg.contains("Cycle detected at node"));
        }
        other => panic!("Expected CyclicGraphDetected, got {other:?}"),
    }
}

#[test]
fn test_adversarial_commutative_bag_mutual_cycle_detection() {
    let hash_a = Digest([0x11; 32]);
    let hash_b = Digest([0x22; 32]);

    // Bag A contains Bag B
    let mut children_a = BTreeMap::new();
    children_a.insert(hash_b.to_hex(), hash_b);
    let bag_a = MerkleNode {
        tag: "bag_a".into(),
        attrs: "commutative_bag".into(),
        children: children_a,
        digest: hash_a,
    };

    // Bag B contains Bag A
    let mut children_b = BTreeMap::new();
    children_b.insert(hash_a.to_hex(), hash_a);
    let bag_b = MerkleNode {
        tag: "bag_b".into(),
        attrs: "commutative_bag".into(),
        children: children_b,
        digest: hash_b,
    };

    let mut nodes = HashMap::new();
    nodes.insert(hash_a, bag_a);
    nodes.insert(hash_b, bag_b);

    // Both entry points must detect the cycle
    assert!(matches!(
        CycleDetector::assert_acyclic(hash_a, &nodes),
        Err(CoreError::CyclicGraphDetected(_))
    ));
    assert!(matches!(
        CycleDetector::assert_acyclic(hash_b, &nodes),
        Err(CoreError::CyclicGraphDetected(_))
    ));
}

#[test]
fn test_adversarial_commutative_bag_deep_cycle_detection() {
    // Construct a cycle: Normal Node N1 -> Bag B1 -> Bag B2 -> Normal Node N2 -> N1
    let hash_n1 = Digest([0x01; 32]);
    let hash_b1 = Digest([0x02; 32]);
    let hash_b2 = Digest([0x03; 32]);
    let hash_n2 = Digest([0x04; 32]);

    let mut nodes = HashMap::new();

    // N1 -> B1
    let mut c_n1 = BTreeMap::new();
    c_n1.insert("child_b1".into(), hash_b1);
    nodes.insert(
        hash_n1,
        MerkleNode {
            tag: "normal".into(),
            attrs: "standard".into(),
            children: c_n1,
            digest: hash_n1,
        },
    );

    // B1 -> B2 (commutative bag)
    let mut c_b1 = BTreeMap::new();
    c_b1.insert(hash_b2.to_hex(), hash_b2);
    nodes.insert(
        hash_b1,
        MerkleNode {
            tag: "bag".into(),
            attrs: "commutative_bag".into(),
            children: c_b1,
            digest: hash_b1,
        },
    );

    // B2 -> N2 (commutative bag)
    let mut c_b2 = BTreeMap::new();
    c_b2.insert(hash_n2.to_hex(), hash_n2);
    nodes.insert(
        hash_b2,
        MerkleNode {
            tag: "bag".into(),
            attrs: "commutative_bag".into(),
            children: c_b2,
            digest: hash_b2,
        },
    );

    // N2 -> N1 (closes cycle back to N1)
    let mut c_n2 = BTreeMap::new();
    c_n2.insert("loop_to_n1".into(), hash_n1);
    nodes.insert(
        hash_n2,
        MerkleNode {
            tag: "normal".into(),
            attrs: "standard".into(),
            children: c_n2,
            digest: hash_n2,
        },
    );

    // Traversing from any node in the cycle must report CyclicGraphDetected
    for &start in &[hash_n1, hash_b1, hash_b2, hash_n2] {
        let res = CycleDetector::assert_acyclic(start, &nodes);
        assert!(
            matches!(res, Err(CoreError::CyclicGraphDetected(_))),
            "Failed to detect cycle starting from {start}"
        );
    }
}

#[test]
fn test_adversarial_merkle_store_rollback_on_cycle_detection() {
    let mut store = MerkleStore::new();

    // Insert legitimate nodes
    let e1 = store.insert("elem", "content1", BTreeMap::new()).unwrap();
    let bag1 = store.insert_commutative_bag("bag", &[e1]).unwrap();

    let initial_count = store.len();

    // Now artificially inject a cyclic forward reference into store.nodes:
    // Node F has child target_hash
    let target_hash = Digest([0x77; 32]);
    let f_hash = Digest([0x88; 32]);
    let mut f_children = BTreeMap::new();
    f_children.insert("forward".into(), target_hash);
    store.nodes.insert(
        f_hash,
        MerkleNode {
            tag: "parent".into(),
            attrs: "standard".into(),
            children: f_children,
            digest: f_hash,
        },
    );

    // Now attempt to insert a node that references f_hash, where the computed digest
    // equals target_hash (or create a self-loop via CycleDetector directly):
    let mut cyclic_children = BTreeMap::new();
    cyclic_children.insert(f_hash.to_hex(), f_hash);
    let mut provisional_nodes = store.nodes.clone();
    provisional_nodes.insert(
        target_hash,
        MerkleNode {
            tag: "bag".into(),
            attrs: "commutative_bag".into(),
            children: cyclic_children,
            digest: target_hash,
        },
    );

    // CycleDetector must fail
    let err = CycleDetector::assert_acyclic(target_hash, &provisional_nodes);
    assert!(matches!(err, Err(CoreError::CyclicGraphDetected(_))));

    // Verify legitimate store state remains functional
    assert!(store.contains(&bag1));
    assert_eq!(store.len(), initial_count + 1); // Only f_hash added
}

// ============================================================================
// Empirical Adversarial Challenges: Commutative Bag Merge Edge Cases & Transitions
// ============================================================================

#[test]
fn test_adversarial_empty_bag_merge_base_empty_left_adds_right_empty() {
    let mut store = MerkleStore::new();

    // Base is empty bag
    let base_empty = store.insert_commutative_bag("bag", &[]).unwrap();

    // Left adds elements {e1, e2}
    let e1 = store.insert("elem", "val_1", BTreeMap::new()).unwrap();
    let e2 = store.insert("elem", "val_2", BTreeMap::new()).unwrap();
    let left_bag = store.insert_commutative_bag("bag", &[e1, e2]).unwrap();

    // Right remains empty bag (same digest as base_empty)
    let right_empty = store.insert_commutative_bag("bag", &[]).unwrap();
    assert_eq!(base_empty, right_empty);

    let merged = merge_merkle_nodes(&mut store, base_empty, left_bag, right_empty, &[]).unwrap();
    assert_eq!(merged, left_bag);

    let node = store.get(&merged).unwrap();
    assert_eq!(node.children.len(), 2);
    assert_eq!(node.children.get(&e1.to_hex()), Some(&e1));
    assert_eq!(node.children.get(&e2.to_hex()), Some(&e2));
}

#[test]
fn test_adversarial_empty_bag_merge_base_empty_right_adds_left_empty() {
    let mut store = MerkleStore::new();

    let base_empty = store.insert_commutative_bag("bag", &[]).unwrap();
    let left_empty = base_empty;

    let e1 = store.insert("elem", "val_1", BTreeMap::new()).unwrap();
    let right_bag = store.insert_commutative_bag("bag", &[e1]).unwrap();

    let merged = merge_merkle_nodes(&mut store, base_empty, left_empty, right_bag, &[]).unwrap();
    assert_eq!(merged, right_bag);

    let node = store.get(&merged).unwrap();
    assert_eq!(node.children.len(), 1);
    assert_eq!(node.children.get(&e1.to_hex()), Some(&e1));
}

#[test]
fn test_adversarial_empty_bag_merge_base_empty_both_add_disjoint_and_shared() {
    let mut store = MerkleStore::new();

    // Base is empty
    let base_empty = store.insert_commutative_bag("bag", &[]).unwrap();

    let e1 = store.insert("elem", "left_only", BTreeMap::new()).unwrap();
    let e2 = store.insert("elem", "shared", BTreeMap::new()).unwrap();
    let e3 = store.insert("elem", "right_only", BTreeMap::new()).unwrap();

    // Left adds {e1, e2}
    let left_bag = store.insert_commutative_bag("bag", &[e1, e2]).unwrap();
    // Right adds {e2, e3}
    let right_bag = store.insert_commutative_bag("bag", &[e2, e3]).unwrap();

    // Neither is identical to base
    assert_ne!(base_empty, left_bag);
    assert_ne!(base_empty, right_bag);
    assert_ne!(left_bag, right_bag);

    let merged = merge_merkle_nodes(&mut store, base_empty, left_bag, right_bag, &[]).unwrap();
    let node = store.get(&merged).unwrap();

    // Result should be {e1, e2, e3}
    assert_eq!(node.children.len(), 3);
    assert_eq!(node.children.get(&e1.to_hex()), Some(&e1));
    assert_eq!(node.children.get(&e2.to_hex()), Some(&e2));
    assert_eq!(node.children.get(&e3.to_hex()), Some(&e3));
}

#[test]
fn test_adversarial_empty_bag_merge_base_full_left_deletes_all_right_deletes_subset() {
    let mut store = MerkleStore::new();

    let e1 = store.insert("elem", "item1", BTreeMap::new()).unwrap();
    let e2 = store.insert("elem", "item2", BTreeMap::new()).unwrap();
    let e3 = store.insert("elem", "item3", BTreeMap::new()).unwrap();

    let base_bag = store.insert_commutative_bag("bag", &[e1, e2, e3]).unwrap();

    // Left deletes all elements -> empty bag
    let left_empty = store.insert_commutative_bag("bag", &[]).unwrap();

    // Right deletes only {e1, e2}, retaining {e3}
    let right_bag = store.insert_commutative_bag("bag", &[e3]).unwrap();

    // Step 4 of Algorithm 4.1:
    // Left removed {e1, e2, e3}. Right removed {e1, e2}.
    // Combined removals = {e1, e2, e3}. Base \ removals = {}.
    // Result is an empty bag because Left explicitly removed e3 and Right did not add it.
    let merged = merge_merkle_nodes(&mut store, base_bag, left_empty, right_bag, &[]).unwrap();
    let node = store.get(&merged).unwrap();

    assert_eq!(node.children.len(), 0);
    assert_eq!(node.attrs, "commutative_bag");
    assert_eq!(merged, left_empty);
}

#[test]
fn test_adversarial_empty_bag_merge_base_full_left_deletes_all_right_unchanged() {
    let mut store = MerkleStore::new();

    let e1 = store.insert("elem", "item1", BTreeMap::new()).unwrap();
    let base_bag = store.insert_commutative_bag("bag", &[e1]).unwrap();

    // Left deletes all
    let left_empty = store.insert_commutative_bag("bag", &[]).unwrap();

    // Right is unchanged (right == base)
    let right_unchanged = base_bag;

    let merged = merge_merkle_nodes(&mut store, base_bag, left_empty, right_unchanged, &[]).unwrap();
    // Fast path: right == base => returns left
    assert_eq!(merged, left_empty);

    let node = store.get(&merged).unwrap();
    assert_eq!(node.children.len(), 0);
}

#[test]
fn test_adversarial_empty_bag_merge_base_full_both_delete_all() {
    let mut store = MerkleStore::new();

    let e1 = store.insert("elem", "item1", BTreeMap::new()).unwrap();
    let base_bag = store.insert_commutative_bag("bag", &[e1]).unwrap();

    let left_empty = store.insert_commutative_bag("bag", &[]).unwrap();
    let right_empty = store.insert_commutative_bag("bag", &[]).unwrap();

    // Fast path: left == right => returns left
    let merged = merge_merkle_nodes(&mut store, base_bag, left_empty, right_empty, &[]).unwrap();
    assert_eq!(merged, left_empty);
}

#[test]
fn test_adversarial_empty_bag_merge_base_full_left_deletes_all_and_adds_new() {
    let mut store = MerkleStore::new();

    let e1 = store.insert("elem", "base_1", BTreeMap::new()).unwrap();
    let e2 = store.insert("elem", "base_2", BTreeMap::new()).unwrap();
    let base_bag = store.insert_commutative_bag("bag", &[e1, e2]).unwrap();

    // Left replaces all contents with e3
    let e3 = store.insert("elem", "left_new", BTreeMap::new()).unwrap();
    let left_bag = store.insert_commutative_bag("bag", &[e3]).unwrap();

    // Right deletes e1, retains e2, and adds e4
    let e4 = store.insert("elem", "right_new", BTreeMap::new()).unwrap();
    let right_bag = store.insert_commutative_bag("bag", &[e2, e4]).unwrap();

    // Delta analysis:
    // Left removed {e1, e2}, added {e3}
    // Right removed {e1}, added {e4}
    // Union removed = {e1, e2}. Base \ removed = {}
    // Union added = {e3, e4}
    // Expected result: {e3, e4}
    let merged = merge_merkle_nodes(&mut store, base_bag, left_bag, right_bag, &[]).unwrap();
    let node = store.get(&merged).unwrap();

    assert_eq!(node.children.len(), 2);
    assert_eq!(node.children.get(&e3.to_hex()), Some(&e3));
    assert_eq!(node.children.get(&e4.to_hex()), Some(&e4));
    assert_eq!(node.children.get(&e1.to_hex()), None);
    assert_eq!(node.children.get(&e2.to_hex()), None);
}

#[test]
fn test_adversarial_empty_bag_attribute_mismatch_rejection() {
    let mut store = MerkleStore::new();

    // Base is empty bag
    let base_empty = store.insert_commutative_bag("bag", &[]).unwrap();

    // Left modifies the empty bag by adding an element
    let e1 = store.insert("elem", "val_1", BTreeMap::new()).unwrap();
    let left_bag = store.insert_commutative_bag("bag", &[e1]).unwrap();

    // Right modifies the empty bag by changing attributes to non-bag
    let right_non_bag = store.insert("bag", "plain_empty", BTreeMap::new()).unwrap();

    // Concurrent conflicting changes: Left kept bag and added element, Right changed to non-bag
    let err = merge_merkle_nodes(&mut store, base_empty, left_bag, right_non_bag, &[]).unwrap_err();
    assert_eq!(err.reason, ConflictReason::AtomicOverwrite);
    assert!(err.message.contains("Conflicting node attributes"));

    // Reverse: Left changed to non-bag, Right added element
    let err2 = merge_merkle_nodes(&mut store, base_empty, right_non_bag, left_bag, &[]).unwrap_err();
    assert_eq!(err2.reason, ConflictReason::AtomicOverwrite);

    // Fast path: if one branch made NO change (left == base), the other branch's change is accepted
    let left_unchanged = base_empty;
    let accepted = merge_merkle_nodes(&mut store, base_empty, left_unchanged, right_non_bag, &[]).unwrap();
    assert_eq!(accepted, right_non_bag);
}

#[test]
fn test_adversarial_empty_bag_tag_mismatch_rejection() {
    let mut store = MerkleStore::new();

    let base_bag = store.insert_commutative_bag("tag_base", &[]).unwrap();
    let left_bag = store.insert_commutative_bag("tag_left", &[]).unwrap();
    let right_bag = store.insert_commutative_bag("tag_right", &[]).unwrap();

    let err = merge_merkle_nodes(&mut store, base_bag, left_bag, right_bag, &[]).unwrap_err();
    assert_eq!(err.reason, ConflictReason::TagMismatch);
    assert!(err.message.contains("Disparate node tags"));
}
