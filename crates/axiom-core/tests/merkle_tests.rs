use axiom_core::merkle::{Digest, MerkleStore};
use std::collections::BTreeMap;

#[test]
fn test_merkle_deduplication() {
    let mut store = MerkleStore::new();

    let children: BTreeMap<String, Digest> = BTreeMap::new();
    let d1 = store.insert("const", "42", children.clone()).unwrap();
    let d2 = store.insert("const", "42", children).unwrap();

    assert_eq!(d1, d2);
    assert_eq!(store.len(), 1);
}

#[test]
fn test_commutative_canonicalization() {
    let mut store = MerkleStore::new();

    let leaf_a = store.insert("var", "a", BTreeMap::new()).unwrap();
    let leaf_b = store.insert("var", "b", BTreeMap::new()).unwrap();

    let add_ab = store.insert_commutative("add", leaf_a, leaf_b).unwrap();
    let add_ba = store.insert_commutative("add", leaf_b, leaf_a).unwrap();

    assert_eq!(
        add_ab, add_ba,
        "add(a, b) and add(b, a) MUST have identical canonical Merkle digests!"
    );
}

#[test]
fn test_cycle_detection() {
    let mut store = MerkleStore::new();

    let n1 = store.insert("node1", "val1", BTreeMap::new()).unwrap();
    let mut c2 = BTreeMap::new();
    c2.insert("child".into(), n1);
    let _n2 = store.insert("node2", "val2", c2).unwrap();

    // Directly test cycle detector when an internal cycle is introduced
    let mut cyclic_nodes = store.nodes.clone();
    let cycle_hash = Digest([0xEE; 32]);
    let mut c_map = BTreeMap::new();
    c_map.insert("loop".into(), cycle_hash);
    cyclic_nodes.insert(
        cycle_hash,
        axiom_core::merkle::MerkleNode {
            tag: "loop_node".into(),
            attrs: "test".into(),
            children: c_map,
            digest: cycle_hash,
        },
    );

    let res = axiom_core::merkle::CycleDetector::assert_acyclic(cycle_hash, &cyclic_nodes);
    assert!(
        res.is_err(),
        "CycleDetector must detect self-loop or cycle!"
    );
}

#[test]
fn test_persistent_proof_cache() {
    let mut store = MerkleStore::new();
    let node_hash = Digest([1u8; 32]);
    let proof_hash = Digest([2u8; 32]);

    assert!(store.lookup_proof(&node_hash).is_none());
    store.register_proof(node_hash, proof_hash);
    assert_eq!(store.lookup_proof(&node_hash), Some(proof_hash));
}
