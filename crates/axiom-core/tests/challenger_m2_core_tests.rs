#![forbid(unsafe_code)]

use axiom_core::error::CoreError;
use axiom_core::merkle::{CycleDetector, Digest, MerkleNode};
use std::collections::{BTreeMap, HashMap};

fn make_linear_dag(depth: usize) -> (Digest, HashMap<Digest, MerkleNode>) {
    let mut nodes = HashMap::new();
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
        children.insert("c".into(), prev_digest);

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

    (prev_digest, nodes)
}

#[test]
fn test_challenge_exact_boundary_depth_255_and_256() {
    // Depth 254 (255 nodes total, stack reaches 255 <= 256) -> must be Ok
    let (root_254, nodes_254) = make_linear_dag(254);
    assert!(
        CycleDetector::assert_acyclic(root_254, &nodes_254).is_ok(),
        "Depth 254 should succeed"
    );

    // Depth 255 (256 nodes total, stack reaches 256 <= 256) -> must be Ok
    let (root_255, nodes_255) = make_linear_dag(255);
    assert!(
        CycleDetector::assert_acyclic(root_255, &nodes_255).is_ok(),
        "Depth 255 should succeed (stack size 256 <= MAX_CYCLE_DEPTH)"
    );

    // Depth 256 (257 nodes total, stack reaches 257 > 256) -> must trigger RecursionLimitExceeded
    let (root_256, nodes_256) = make_linear_dag(256);
    match CycleDetector::assert_acyclic(root_256, &nodes_256) {
        Err(CoreError::RecursionLimitExceeded(msg)) => {
            assert!(msg.contains("256"));
        }
        other => panic!("Depth 256 (257 nodes) must return RecursionLimitExceeded, got {other:?}"),
    }
}

#[test]
fn test_challenge_deep_dag_chain_5000_no_stack_overflow() {
    // 5000 nodes chain: in recursive DFS this would likely blow thread stack or consume megabytes
    // With iterative worklist and depth cap 256, it must return RecursionLimitExceeded immediately in < 1ms
    let (root_5000, nodes_5000) = make_linear_dag(5000);
    let t0 = std::time::Instant::now();
    let res = CycleDetector::assert_acyclic(root_5000, &nodes_5000);
    let elapsed = t0.elapsed();

    assert!(elapsed.as_millis() < 50, "Depth cap check must be near-instantaneous (took {elapsed:?})");
    match res {
        Err(CoreError::RecursionLimitExceeded(_)) => {}
        other => panic!("Expected RecursionLimitExceeded on 5000-node chain, got {other:?}"),
    }
}

#[test]
fn test_challenge_diamond_lattice_revisit_performance() {
    // Diamond lattice: depth 50 (< 256), but 2^50 paths if not using tri-color memoization
    // A -> (B_i, C_i) -> D_i+1
    let mut nodes = HashMap::new();
    let end_digest = Digest([255u8; 32]);
    nodes.insert(
        end_digest,
        MerkleNode {
            tag: "leaf".into(),
            attrs: "end".into(),
            children: BTreeMap::new(),
            digest: end_digest,
        },
    );

    let mut prev_layer = vec![end_digest];
    for layer in 0..50 {
        let mut current_layer = Vec::new();
        for k in 0..2 {
            let mut digest_bytes = [0u8; 32];
            digest_bytes[0..4].copy_from_slice(&(layer as u32).to_le_bytes());
            digest_bytes[4] = k as u8;
            let d = Digest(digest_bytes);

            let mut children = BTreeMap::new();
            for (idx, &target) in prev_layer.iter().enumerate() {
                children.insert(format!("child_{idx}"), target);
            }

            nodes.insert(
                d,
                MerkleNode {
                    tag: "node".into(),
                    attrs: format!("l_{layer}_k_{k}"),
                    children,
                    digest: d,
                },
            );
            current_layer.push(d);
        }
        prev_layer = current_layer;
    }

    let root = prev_layer[0];
    let res = CycleDetector::assert_acyclic(root, &nodes);
    assert!(res.is_ok(), "Diamond lattice of depth 50 must succeed without exponential blowup or depth limit error");
}

#[test]
fn test_challenge_cycle_detected_before_depth_limit() {
    // Depth 50 chain with back-edge from 50 to 10
    let mut nodes = HashMap::new();
    let mut digests = Vec::new();

    for i in 0..50 {
        let mut d_bytes = [0u8; 32];
        d_bytes[0..4].copy_from_slice(&(i as u32).to_le_bytes());
        digests.push(Digest(d_bytes));
    }

    for i in 0..50 {
        let mut children = BTreeMap::new();
        if i < 49 {
            children.insert("next".into(), digests[i + 1]);
        } else {
            // Back edge to node 10
            children.insert("back".into(), digests[10]);
        }

        nodes.insert(
            digests[i],
            MerkleNode {
                tag: "node".into(),
                attrs: format!("{i}"),
                children,
                digest: digests[i],
            },
        );
    }

    let res = CycleDetector::assert_acyclic(digests[0], &nodes);
    match res {
        Err(CoreError::CyclicGraphDetected(msg)) => {
            assert!(msg.contains("Cycle detected"), "Should report cycle: {msg}");
        }
        other => panic!("Expected CyclicGraphDetected, got {other:?}"),
    }
}
