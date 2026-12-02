#![forbid(unsafe_code)]

use axiom_core::merge::{merge_merkle_nodes, ConflictReason};
use axiom_core::merkle::{Digest, MerkleNode, MerkleStore};
use std::collections::BTreeMap;

/// Deterministic, zero-dependency XorShift64 PRNG for empirical stress tests.
struct SimpleRng {
    state: u64,
}

impl SimpleRng {
    fn new(seed: u64) -> Self {
        Self {
            state: if seed == 0 { 0x853c49e6748fea9b } else { seed },
        }
    }

    fn next_u64(&mut self) -> u64 {
        let mut x = self.state;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.state = x;
        x
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        assert!(bound > 0);
        (self.next_u64() % (bound as u64)) as usize
    }

    fn shuffle<T>(&mut self, slice: &mut [T]) {
        for i in (1..slice.len()).rev() {
            let j = self.next_usize(i + 1);
            slice.swap(i, j);
        }
    }
}

/// Helper to insert a leaf node in store
fn insert_leaf(store: &mut MerkleStore, label: &str, index: usize) -> Digest {
    let tag = format!("leaf_{label}");
    let payload = format!("leaf_content_{label}_{index}");
    store.insert(tag, payload, BTreeMap::new()).expect("insert leaf")
}

// ============================================================================
// 1. Permutation Invariance Stress Test (128 elements, 64 random permutations)
// ============================================================================
#[test]
fn test_adversarial_permutation_invariance_128_elements_64_permutations() {
    let mut store = MerkleStore::new();
    let mut rng = SimpleRng::new(0xABCD_1234_EF01);

    // Generate 128 distinct element digests
    let num_elements = 128;
    let mut elements = Vec::with_capacity(num_elements);
    for i in 0..num_elements {
        let d = insert_leaf(&mut store, "perm_inv", i);
        elements.push(d);
    }

    // Reference root with natural insertion order
    let ref_root = store
        .insert_commutative_bag("bag_perm_test", &elements)
        .expect("reference bag insertion");

    let num_permutations = 64;
    for perm_idx in 0..num_permutations {
        let mut permuted = elements.clone();
        rng.shuffle(&mut permuted);

        // 1. Check MerkleStore::insert_commutative_bag
        let root = store
            .insert_commutative_bag("bag_perm_test", &permuted)
            .expect("permuted bag insertion");
        assert_eq!(
            root, ref_root,
            "Permutation #{perm_idx} produced mismatched root digest from store"
        );

        // 2. Check direct MerkleNode constructor
        let node = MerkleNode::new_commutative_bag("bag_perm_test", &permuted);
        assert_eq!(
            node.digest, ref_root,
            "Permutation #{perm_idx} produced mismatched root digest from MerkleNode"
        );
        assert_eq!(node.attrs, "commutative_bag");
        assert_eq!(node.children.len(), num_elements);
    }
}

// ============================================================================
// 2. Disjoint Additions Fuzzing (Multiple iterations with 10-50 elements each)
// ============================================================================
#[test]
fn test_adversarial_disjoint_additions_fuzzing() {
    let mut store = MerkleStore::new();
    let mut rng = SimpleRng::new(0x9876_5432_10FE);

    for iteration in 0..15 {
        // Base bag with 20 base elements
        let mut base_elems = Vec::new();
        for i in 0..20 {
            base_elems.push(insert_leaf(&mut store, &format!("fuzz_b_{iteration}"), i));
        }
        let base_bag = store
            .insert_commutative_bag("bag_fuzz", &base_elems)
            .expect("insert base bag");

        // Left adds 10 to 50 disjoint elements
        let left_count = 10 + rng.next_usize(41);
        let mut left_elems = base_elems.clone();
        let mut left_added = Vec::new();
        for i in 0..left_count {
            let d = insert_leaf(&mut store, &format!("fuzz_l_{iteration}"), i);
            left_added.push(d);
            left_elems.push(d);
        }
        let left_bag = store
            .insert_commutative_bag("bag_fuzz", &left_elems)
            .expect("insert left bag");

        // Right adds 10 to 50 disjoint elements
        let right_count = 10 + rng.next_usize(41);
        let mut right_elems = base_elems.clone();
        let mut right_added = Vec::new();
        for i in 0..right_count {
            let d = insert_leaf(&mut store, &format!("fuzz_r_{iteration}"), i);
            right_added.push(d);
            right_elems.push(d);
        }
        let right_bag = store
            .insert_commutative_bag("bag_fuzz", &right_elems)
            .expect("insert right bag");

        // 3-way merge
        let merged_bag = merge_merkle_nodes(&mut store, base_bag, left_bag, right_bag, &[])
            .expect("3-way merge must succeed with 0.00% conflicts on disjoint additions");

        let merged_node = store.get(&merged_bag).expect("merged node exists");
        let expected_total = 20 + left_count + right_count;
        assert_eq!(
            merged_node.children.len(),
            expected_total,
            "Iteration {iteration}: Merged bag should contain exact union of all elements"
        );

        // Verify all elements are present
        for e in base_elems.iter().chain(left_added.iter()).chain(right_added.iter()) {
            assert!(
                merged_node.children.contains_key(&e.to_hex()),
                "Iteration {iteration}: Missing expected element {e} in merged bag"
            );
        }

        // Verify merge commutativity: merge(B, L, R) == merge(B, R, L)
        let merged_bag_rev = merge_merkle_nodes(&mut store, base_bag, right_bag, left_bag, &[])
            .expect("reverse 3-way merge must succeed");
        assert_eq!(
            merged_bag, merged_bag_rev,
            "Iteration {iteration}: Merkle merge must be symmetric/commutative"
        );
    }
}

// ============================================================================
// 3. Concurrent Mixed Operations (Simultaneous Additions & Deletions)
// ============================================================================
#[test]
fn test_adversarial_concurrent_mixed_operations() {
    let mut store = MerkleStore::new();

    // Base bag with 100 elements: E_0 .. E_99
    let mut base_elems = Vec::with_capacity(100);
    for i in 0..100 {
        base_elems.push(insert_leaf(&mut store, "mixed_base", i));
    }
    let base_bag = store
        .insert_commutative_bag("bag_mixed", &base_elems)
        .expect("base bag");

    // Left adds A_0..A_29 (30 elements) and deletes E_0..E_24 (25 elements)
    let mut left_added = Vec::with_capacity(30);
    for i in 0..30 {
        left_added.push(insert_leaf(&mut store, "mixed_left_add", i));
    }
    let mut left_elems = Vec::new();
    for e in &base_elems[25..] {
        left_elems.push(*e);
    }
    left_elems.extend_from_slice(&left_added);
    let left_bag = store
        .insert_commutative_bag("bag_mixed", &left_elems)
        .expect("left bag");

    // Right adds C_0..C_29 (30 elements) and deletes E_25..E_49 (25 elements)
    let mut right_added = Vec::with_capacity(30);
    for i in 0..30 {
        right_added.push(insert_leaf(&mut store, "mixed_right_add", i));
    }
    let mut right_elems = Vec::new();
    for e in &base_elems[..25] {
        right_elems.push(*e);
    }
    for e in &base_elems[50..] {
        right_elems.push(*e);
    }
    right_elems.extend_from_slice(&right_added);
    let right_bag = store
        .insert_commutative_bag("bag_mixed", &right_elems)
        .expect("right bag");

    // Merge
    let merged_bag = merge_merkle_nodes(&mut store, base_bag, left_bag, right_bag, &[])
        .expect("mixed operations merge");
    let merged_node = store.get(&merged_bag).expect("merged node");

    // Total should be: 50 retained (E_50..E_99) + 30 (left_added) + 30 (right_added) = 110
    assert_eq!(merged_node.children.len(), 110);

    // Assert deleted elements E_0..E_49 are ALL absent
    for (i, deleted) in base_elems.iter().enumerate().take(50) {
        assert_eq!(
            merged_node.children.get(&deleted.to_hex()),
            None,
            "Element E_{i} deleted by one of the branches must be absent in merged bag"
        );
    }

    // Assert retained elements E_50..E_99 are ALL present
    for (i, retained) in base_elems.iter().enumerate().skip(50).take(50) {
        assert_eq!(
            merged_node.children.get(&retained.to_hex()),
            Some(retained),
            "Element E_{i} untouched by both branches must be present in merged bag"
        );
    }

    // Assert all left additions are present
    for a in &left_added {
        assert_eq!(merged_node.children.get(&a.to_hex()), Some(a));
    }

    // Assert all right additions are present
    for c in &right_added {
        assert_eq!(merged_node.children.get(&c.to_hex()), Some(c));
    }
}

// ============================================================================
// 4. Concurrent Overlapping Operations (Shared Additions & Shared Deletions)
// ============================================================================
#[test]
fn test_adversarial_concurrent_overlapping_operations() {
    let mut store = MerkleStore::new();

    // Base bag with 60 elements
    let mut base_elems = Vec::with_capacity(60);
    for i in 0..60 {
        base_elems.push(insert_leaf(&mut store, "overlap_base", i));
    }
    let base_bag = store
        .insert_commutative_bag("bag_overlap", &base_elems)
        .expect("base bag");

    // Shared addition S_0..S_9 (10 elements)
    let mut shared_added = Vec::with_capacity(10);
    for i in 0..10 {
        shared_added.push(insert_leaf(&mut store, "overlap_shared_add", i));
    }

    // Left exclusive additions A_0..A_19
    let mut left_added = Vec::with_capacity(20);
    for i in 0..20 {
        left_added.push(insert_leaf(&mut store, "overlap_left_add", i));
    }

    // Right exclusive additions C_0..C_19
    let mut right_added = Vec::with_capacity(20);
    for i in 0..20 {
        right_added.push(insert_leaf(&mut store, "overlap_right_add", i));
    }

    // Deletions:
    // Left deletes E_0..E_9 (exclusive) and E_10..E_14 (shared delete)
    // Right deletes E_15..E_24 (exclusive) and E_10..E_14 (shared delete)
    // Retained elements: E_25..E_59 (35 elements)

    let mut left_elems = Vec::new();
    for e in &base_elems[15..] {
        left_elems.push(*e);
    }
    left_elems.extend_from_slice(&shared_added);
    left_elems.extend_from_slice(&left_added);
    let left_bag = store
        .insert_commutative_bag("bag_overlap", &left_elems)
        .expect("left bag");

    let mut right_elems = Vec::new();
    for e in &base_elems[..10] {
        right_elems.push(*e);
    }
    for e in &base_elems[25..] {
        right_elems.push(*e);
    }
    right_elems.extend_from_slice(&shared_added);
    right_elems.extend_from_slice(&right_added);
    let right_bag = store
        .insert_commutative_bag("bag_overlap", &right_elems)
        .expect("right bag");

    // Merge
    let merged_bag = merge_merkle_nodes(&mut store, base_bag, left_bag, right_bag, &[])
        .expect("overlapping merge");
    let merged_node = store.get(&merged_bag).expect("merged node");

    // Expected total: 35 (retained E_25..E_59) + 10 (shared_added) + 20 (left_added) + 20 (right_added) = 85
    assert_eq!(merged_node.children.len(), 85);

    // Verify shared addition exists exactly once
    for s in &shared_added {
        assert_eq!(merged_node.children.get(&s.to_hex()), Some(s));
    }

    // Verify shared deletion E_10..E_14 is absent
    for item in &base_elems[10..15] {
        assert_eq!(merged_node.children.get(&item.to_hex()), None);
    }

    // Verify exclusive deletions E_0..E_9 and E_15..E_24 are absent
    for item in &base_elems[0..10] {
        assert_eq!(merged_node.children.get(&item.to_hex()), None);
    }
    for item in &base_elems[15..25] {
        assert_eq!(merged_node.children.get(&item.to_hex()), None);
    }

    // Verify retained elements E_25..E_59 are present
    for item in &base_elems[25..60] {
        assert_eq!(merged_node.children.get(&item.to_hex()), Some(item));
    }
}

// ============================================================================
// 5. Adversarial Collision & Attribute Rejection Matrix
// ============================================================================
#[test]
fn test_adversarial_collision_rejection_matrix() {
    let mut store = MerkleStore::new();

    let e1 = insert_leaf(&mut store, "col", 1);
    let e2 = insert_leaf(&mut store, "col", 2);
    let base_bag = store.insert_commutative_bag("container", &[e1]).expect("base");

    // Left is valid commutative_bag
    let left_bag = store.insert_commutative_bag("container", &[e1, e2]).expect("left");

    // Test matrix of illegal attribute mutations on Right branch
    let illegal_attrs = ["plain", "commutative", "region", "module", ""];
    for attr in illegal_attrs {
        let right_mismatched = store
            .insert("container", attr, BTreeMap::new())
            .expect("insert mismatched attr");

        let err = merge_merkle_nodes(&mut store, base_bag, left_bag, right_mismatched, &[])
            .expect_err(&format!("Attribute mismatch '{attr}' must be rejected"));
        assert_eq!(
            err.reason,
            ConflictReason::AtomicOverwrite,
            "Attribute mismatch with '{attr}' must return AtomicOverwrite"
        );
    }

    // Test Tag Mismatch between Left and Right
    let left_tag_a = store.insert_commutative_bag("tag_alpha", &[e1]).expect("left tag a");
    let right_tag_b = store.insert_commutative_bag("tag_beta", &[e1]).expect("right tag b");
    let err_tag = merge_merkle_nodes(&mut store, base_bag, left_tag_a, right_tag_b, &[])
        .expect_err("Tag mismatch must be rejected");
    assert_eq!(
        err_tag.reason,
        ConflictReason::TagMismatch,
        "Mismatched tags must return TagMismatch"
    );

    // Test Missing Node in store (left != right)
    let missing_digest = Digest([0xFF; 32]);
    let right_bag = store.insert_commutative_bag("container", &[e2]).expect("right");
    let err_missing_base = merge_merkle_nodes(&mut store, missing_digest, left_bag, right_bag, &[])
        .expect_err("Missing base must error");
    assert!(err_missing_base.message.contains("not found in store"));

    let err_missing_left = merge_merkle_nodes(&mut store, base_bag, missing_digest, right_bag, &[])
        .expect_err("Missing left must error");
    assert!(err_missing_left.message.contains("not found in store"));

    let err_missing_right = merge_merkle_nodes(&mut store, base_bag, left_bag, missing_digest, &[])
        .expect_err("Missing right must error");
    assert!(err_missing_right.message.contains("not found in store"));
}

// ============================================================================
// 6. Multi-Branch Swarm Folding (16 Concurrent Agents)
// ============================================================================
#[test]
fn test_adversarial_multi_branch_swarm_folding_16_agents() {
    let mut store = MerkleStore::new();

    // 50 common base declarations
    let mut base_elems = Vec::with_capacity(50);
    for i in 0..50 {
        base_elems.push(insert_leaf(&mut store, "swarm_base", i));
    }
    let base_root = store
        .insert_commutative_bag("swarm_declarations", &base_elems)
        .expect("base bag");

    // 16 agents each adding 10 disjoint declarations
    let num_agents = 16;
    let items_per_agent = 10;
    let mut agent_branches = Vec::with_capacity(num_agents);

    for agent_id in 0..num_agents {
        let mut agent_elems = base_elems.clone();
        for item_id in 0..items_per_agent {
            let d = insert_leaf(&mut store, &format!("agent_{agent_id}"), item_id);
            agent_elems.push(d);
        }
        let branch_root = store
            .insert_commutative_bag("swarm_declarations", &agent_elems)
            .expect("agent branch bag");
        agent_branches.push(branch_root);
    }

    // Fold forward: Agent 0 to 15
    let mut current_root = base_root;
    for (i, branch) in agent_branches.iter().enumerate() {
        current_root = merge_merkle_nodes(&mut store, base_root, current_root, *branch, &[])
            .unwrap_or_else(|e| panic!("Fold merge failed for agent {i}: {e:?}"));
    }

    let final_node = store.get(&current_root).expect("final node");
    let expected_elements = 50 + (num_agents * items_per_agent);
    assert_eq!(
        final_node.children.len(),
        expected_elements,
        "All agent contributions must be cleanly merged without loss or collision"
    );

    // Fold reverse: Agent 15 down to 0 from base
    let mut reverse_root = base_root;
    for (i, branch) in agent_branches.iter().rev().enumerate() {
        reverse_root = merge_merkle_nodes(&mut store, base_root, reverse_root, *branch, &[])
            .unwrap_or_else(|e| panic!("Reverse fold merge failed for agent {i}: {e:?}"));
    }

    // The order of commits must not affect the final commutative bag Merkle root
    assert_eq!(
        current_root, reverse_root,
        "Commutative bag 3-way merge folding must be invariant under commit arrival order"
    );
}

// ============================================================================
// 7. Composite Region Tree with Nested Commutative Bag Leaves
// ============================================================================
#[test]
fn test_adversarial_composite_tree_with_commutative_bag_leaves() {
    let mut store = MerkleStore::new();

    // Base module has:
    // "functions": bag with 10 functions
    // "types": bag with 5 types
    let mut base_funcs = Vec::new();
    for i in 0..10 {
        base_funcs.push(insert_leaf(&mut store, "mod_fn", i));
    }
    let base_funcs_bag = store.insert_commutative_bag("funcs", &base_funcs).unwrap();

    let mut base_types = Vec::new();
    for i in 0..5 {
        base_types.push(insert_leaf(&mut store, "mod_type", i));
    }
    let base_types_bag = store.insert_commutative_bag("types", &base_types).unwrap();

    let mut base_mod_children = BTreeMap::new();
    base_mod_children.insert("functions".into(), base_funcs_bag);
    base_mod_children.insert("types".into(), base_types_bag);
    let base_module = store.insert("module", "composite_mod", base_mod_children).unwrap();

    // Branch Left: adds 4 functions to "functions"
    let mut left_funcs = base_funcs.clone();
    for i in 0..4 {
        left_funcs.push(insert_leaf(&mut store, "left_mod_fn", i));
    }
    let left_funcs_bag = store.insert_commutative_bag("funcs", &left_funcs).unwrap();

    let mut left_mod_children = BTreeMap::new();
    left_mod_children.insert("functions".into(), left_funcs_bag);
    left_mod_children.insert("types".into(), base_types_bag);
    let left_module = store.insert("module", "composite_mod", left_mod_children).unwrap();

    // Branch Right: adds 3 types to "types" AND 2 functions to "functions"
    let mut right_types = base_types.clone();
    for i in 0..3 {
        right_types.push(insert_leaf(&mut store, "right_mod_type", i));
    }
    let right_types_bag = store.insert_commutative_bag("types", &right_types).unwrap();

    let mut right_funcs = base_funcs.clone();
    for i in 0..2 {
        right_funcs.push(insert_leaf(&mut store, "right_mod_fn", i));
    }
    let right_funcs_bag = store.insert_commutative_bag("funcs", &right_funcs).unwrap();

    let mut right_mod_children = BTreeMap::new();
    right_mod_children.insert("functions".into(), right_funcs_bag);
    right_mod_children.insert("types".into(), right_types_bag);
    let right_module = store.insert("module", "composite_mod", right_mod_children).unwrap();

    // 3-way merge on the composite module root
    let merged_module = merge_merkle_nodes(&mut store, base_module, left_module, right_module, &[])
        .expect("composite module 3-way merge with bag children must succeed");

    let merged_mod_node = store.get(&merged_module).expect("merged module node");
    assert_eq!(merged_mod_node.tag, "module");

    // Check merged "functions" child
    let merged_funcs_digest = merged_mod_node.children.get("functions").expect("functions child");
    let merged_funcs_node = store.get(merged_funcs_digest).expect("merged funcs node");
    // Expected: 10 base + 4 left + 2 right = 16 functions
    assert_eq!(merged_funcs_node.children.len(), 16);

    // Check merged "types" child
    let merged_types_digest = merged_mod_node.children.get("types").expect("types child");
    let merged_types_node = store.get(merged_types_digest).expect("merged types node");
    // Expected: 5 base + 3 right = 8 types
    assert_eq!(merged_types_node.children.len(), 8);
}

// ============================================================================
// 8. Total Evacuation and Repopulation
// ============================================================================
#[test]
fn test_adversarial_total_evacuation_and_repopulation() {
    let mut store = MerkleStore::new();

    // Base bag with 50 elements
    let mut base_elems = Vec::with_capacity(50);
    for i in 0..50 {
        base_elems.push(insert_leaf(&mut store, "evac_base", i));
    }
    let base_bag = store.insert_commutative_bag("bag_evac", &base_elems).unwrap();

    // Left branch deletes ALL 50 elements and adds 12 new elements
    let mut left_new = Vec::new();
    for i in 0..12 {
        left_new.push(insert_leaf(&mut store, "evac_left_new", i));
    }
    let left_bag = store.insert_commutative_bag("bag_evac", &left_new).unwrap();

    // Right branch deletes 30 base elements and adds 15 new elements
    let mut right_new = Vec::new();
    for i in 0..15 {
        right_new.push(insert_leaf(&mut store, "evac_right_new", i));
    }
    let mut right_elems = Vec::new();
    for e in &base_elems[30..] {
        right_elems.push(*e);
    }
    right_elems.extend_from_slice(&right_new);
    let right_bag = store.insert_commutative_bag("bag_evac", &right_elems).unwrap();

    // Merge: Left deleted all 50, Right deleted 0..29.
    // Union of deletions = all 50.
    // Retained = empty.
    // Added = 12 (left) + 15 (right) = 27 elements.
    let merged_bag = merge_merkle_nodes(&mut store, base_bag, left_bag, right_bag, &[])
        .expect("evacuation merge");
    let merged_node = store.get(&merged_bag).expect("merged node");

    assert_eq!(merged_node.children.len(), 27);
    for e in &base_elems {
        assert_eq!(merged_node.children.get(&e.to_hex()), None);
    }
    for l in &left_new {
        assert_eq!(merged_node.children.get(&l.to_hex()), Some(l));
    }
    for r in &right_new {
        assert_eq!(merged_node.children.get(&r.to_hex()), Some(r));
    }
}
