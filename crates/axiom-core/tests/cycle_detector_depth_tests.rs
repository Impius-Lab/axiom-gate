#![forbid(unsafe_code)]

use axiom_core::error::CoreError;
use axiom_core::merkle::{CycleDetector, Digest, MerkleNode};
use std::collections::{BTreeMap, HashMap};

#[test]
fn test_rev_cor_004_cycle_detector_recursion_limit_at_depth_256() {
    let mut nodes = HashMap::new();

    // 1. Construct a linear DAG of depth 300 > 256
    let depth = 300;
    let mut prev_digest = Digest([0u8; 32]);
    nodes.insert(
        prev_digest,
        MerkleNode {
            tag: "leaf".into(),
            attrs: "0".into(),
            children: BTreeMap::new(),
            digest: prev_digest,
        },
    );

    for i in 1..=depth {
        let mut digest_bytes = [0u8; 32];
        digest_bytes[0..4].copy_from_slice(&(i as u32).to_le_bytes());
        let current_digest = Digest(digest_bytes);

        let mut children = BTreeMap::new();
        children.insert(format!("child_{}", i - 1), prev_digest);

        nodes.insert(
            current_digest,
            MerkleNode {
                tag: "node".into(),
                attrs: format!("{i}"),
                children,
                digest: current_digest,
            },
        );

        prev_digest = current_digest;
    }

    // Checking root of chain of 300 nodes must trigger RecursionLimitExceeded
    let res = CycleDetector::assert_acyclic(prev_digest, &nodes);
    match res {
        Err(CoreError::RecursionLimitExceeded(msg)) => {
            assert!(
                msg.contains("256"),
                "Error message should mention depth 256 limit: {msg}"
            );
        }
        other => panic!("Expected CoreError::RecursionLimitExceeded, got {other:?}"),
    }

    // 2. A chain of depth 200 <= 256 should succeed without limit exceeded
    let mut shallow_nodes = HashMap::new();
    let shallow_depth = 200;
    let mut shallow_prev = Digest([0u8; 32]);
    shallow_nodes.insert(
        shallow_prev,
        MerkleNode {
            tag: "leaf".into(),
            attrs: "0".into(),
            children: BTreeMap::new(),
            digest: shallow_prev,
        },
    );

    for i in 1..=shallow_depth {
        let mut digest_bytes = [0u8; 32];
        digest_bytes[0..4].copy_from_slice(&(i as u32).to_le_bytes());
        let current_digest = Digest(digest_bytes);

        let mut children = BTreeMap::new();
        children.insert(format!("child_{}", i - 1), shallow_prev);

        shallow_nodes.insert(
            current_digest,
            MerkleNode {
                tag: "node".into(),
                attrs: format!("{i}"),
                children,
                digest: current_digest,
            },
        );

        shallow_prev = current_digest;
    }

    let shallow_res = CycleDetector::assert_acyclic(shallow_prev, &shallow_nodes);
    assert!(
        shallow_res.is_ok(),
        "Chain of 200 nodes should be acyclic and within depth limit"
    );
}
