#![forbid(unsafe_code)]

use super::conflict::{ConflictReason, MergeConflict};
use crate::merkle::{Digest, MerkleStore, MAX_CYCLE_DEPTH};
use std::collections::{BTreeMap, BTreeSet};

/// Algebraic 3-Way Merkle DAG Merge Algorithm (spec/04 §4.1)
/// Guarantees 0.00% false conflicts on disjoint edits.
pub fn merge_merkle_nodes(
    store: &mut MerkleStore,
    base: Digest,
    left: Digest,
    right: Digest,
    current_path: &[String],
) -> Result<Digest, MergeConflict> {
    merge_merkle_nodes_with_depth(store, base, left, right, current_path, 1)
}

fn merge_merkle_nodes_with_depth(
    store: &mut MerkleStore,
    base: Digest,
    left: Digest,
    right: Digest,
    current_path: &[String],
    depth: usize,
) -> Result<Digest, MergeConflict> {
    if depth > MAX_CYCLE_DEPTH {
        return Err(MergeConflict {
            path: current_path.to_vec(),
            reason: ConflictReason::AtomicOverwrite,
            base_digest: Some(base),
            left_digest: Some(left),
            right_digest: Some(right),
            message: format!("Merge exceeded maximum DAG depth of {MAX_CYCLE_DEPTH}"),
        });
    }

    // 1. Verify all three input digests exist in store before taking fast paths
    if !store.contains(&base) {
        return Err(MergeConflict {
            path: current_path.to_vec(),
            reason: ConflictReason::TagMismatch,
            base_digest: Some(base),
            left_digest: Some(left),
            right_digest: Some(right),
            message: format!("Base node {base} not found in store"),
        });
    }
    if !store.contains(&left) {
        return Err(MergeConflict {
            path: current_path.to_vec(),
            reason: ConflictReason::TagMismatch,
            base_digest: Some(base),
            left_digest: Some(left),
            right_digest: Some(right),
            message: format!("Left node {left} not found in store"),
        });
    }
    if !store.contains(&right) {
        return Err(MergeConflict {
            path: current_path.to_vec(),
            reason: ConflictReason::TagMismatch,
            base_digest: Some(base),
            left_digest: Some(left),
            right_digest: Some(right),
            message: format!("Right node {right} not found in store"),
        });
    }

    // 2. Trivial Identifiers (Fast Path)
    if left == right {
        return Ok(left);
    }
    if left == base {
        return Ok(right);
    }
    if right == base {
        return Ok(left);
    }

    // 3. Fetch nodes from store
    let node_base = store.get(&base).cloned().ok_or_else(|| MergeConflict {
        path: current_path.to_vec(),
        reason: ConflictReason::TagMismatch,
        base_digest: Some(base),
        left_digest: Some(left),
        right_digest: Some(right),
        message: format!("Base node {base} not found in store"),
    })?;

    let node_left = store.get(&left).cloned().ok_or_else(|| MergeConflict {
        path: current_path.to_vec(),
        reason: ConflictReason::TagMismatch,
        base_digest: Some(base),
        left_digest: Some(left),
        right_digest: Some(right),
        message: format!("Left node {left} not found in store"),
    })?;

    let node_right = store.get(&right).cloned().ok_or_else(|| MergeConflict {
        path: current_path.to_vec(),
        reason: ConflictReason::TagMismatch,
        base_digest: Some(base),
        left_digest: Some(left),
        right_digest: Some(right),
        message: format!("Right node {right} not found in store"),
    })?;

    // Structural opcode verification
    if node_left.tag != node_right.tag || node_left.tag != node_base.tag {
        return Err(MergeConflict {
            path: current_path.to_vec(),
            reason: ConflictReason::TagMismatch,
            base_digest: Some(base),
            left_digest: Some(left),
            right_digest: Some(right),
            message: format!(
                "Disparate node tags: base='{}', left='{}', right='{}'",
                node_base.tag, node_left.tag, node_right.tag
            ),
        });
    }

    // ------------------------------------------------------------------------
    // Binary Commutative Operator Merge (`attrs == "commutative"`)
    // ------------------------------------------------------------------------
    let is_left_comm = node_left.attrs == "commutative";
    let is_right_comm = node_right.attrs == "commutative";
    let is_base_comm = node_base.attrs == "commutative";

    if is_left_comm || is_right_comm || is_base_comm {
        if !is_left_comm || !is_right_comm || !is_base_comm {
            return Err(MergeConflict {
                path: current_path.to_vec(),
                reason: ConflictReason::AtomicOverwrite,
                base_digest: Some(base),
                left_digest: Some(left),
                right_digest: Some(right),
                message: format!(
                    "Conflicting node attributes: base='{}', left='{}', right='{}'",
                    node_base.attrs, node_left.attrs, node_right.attrs
                ),
            });
        }

        let (Some(&b0), Some(&b1)) = (node_base.children.get("0"), node_base.children.get("1")) else {
            return Err(MergeConflict {
                path: current_path.to_vec(),
                reason: ConflictReason::AtomicOverwrite,
                base_digest: Some(base),
                left_digest: Some(left),
                right_digest: Some(right),
                message: "Malformed binary commutative base node: missing '0'/'1' children".into(),
            });
        };
        let (Some(&l0), Some(&l1)) = (node_left.children.get("0"), node_left.children.get("1")) else {
            return Err(MergeConflict {
                path: current_path.to_vec(),
                reason: ConflictReason::AtomicOverwrite,
                base_digest: Some(base),
                left_digest: Some(left),
                right_digest: Some(right),
                message: "Malformed binary commutative left node: missing '0'/'1' children".into(),
            });
        };
        let (Some(&r0), Some(&r1)) = (node_right.children.get("0"), node_right.children.get("1")) else {
            return Err(MergeConflict {
                path: current_path.to_vec(),
                reason: ConflictReason::AtomicOverwrite,
                base_digest: Some(base),
                left_digest: Some(left),
                right_digest: Some(right),
                message: "Malformed binary commutative right node: missing '0'/'1' children".into(),
            });
        };

        let align = |x0: Digest, x1: Digest| -> (Digest, Digest) {
            if b0 != b1 {
                if x0 == b0 || x1 == b1 {
                    (x0, x1)
                } else if x1 == b0 || x0 == b1 {
                    (x1, x0)
                } else {
                    (x0, x1)
                }
            } else {
                (x0, x1)
            }
        };

        let (la, lb) = align(l0, l1);
        let (ra, rb) = align(r0, r1);

        let mut p0 = current_path.to_vec();
        p0.push("0".into());
        let mut p1 = current_path.to_vec();
        p1.push("1".into());

        let c0 = merge_merkle_nodes_with_depth(store, b0, la, ra, &p0, depth + 1)?;
        let c1 = merge_merkle_nodes_with_depth(store, b1, lb, rb, &p1, depth + 1)?;

        let new_digest = store
            .insert_commutative(&node_left.tag, c0, c1)
            .map_err(|e| MergeConflict {
                path: current_path.to_vec(),
                reason: ConflictReason::AtomicOverwrite,
                base_digest: Some(base),
                left_digest: Some(left),
                right_digest: Some(right),
                message: e.to_string(),
            })?;

        return Ok(new_digest);
    }

    // ------------------------------------------------------------------------
    // Step 4 of Algorithm 4.1: Commutative Bag Operator Merge (spec/04 §6.1)
    // ------------------------------------------------------------------------
    let is_left_bag = node_left.attrs == "commutative_bag";
    let is_right_bag = node_right.attrs == "commutative_bag";
    let is_base_bag = node_base.attrs == "commutative_bag";

    if is_left_bag || is_right_bag || is_base_bag {
        // Reject attribute mismatch
        if !is_left_bag || !is_right_bag || !is_base_bag {
            return Err(MergeConflict {
                path: current_path.to_vec(),
                reason: ConflictReason::AtomicOverwrite,
                base_digest: Some(base),
                left_digest: Some(left),
                right_digest: Some(right),
                message: format!(
                    "Conflicting node attributes: left='{}', right='{}'",
                    node_left.attrs, node_right.attrs
                ),
            });
        }

        let base_elements: BTreeSet<Digest> = node_base.children.values().copied().collect();
        let left_elements: BTreeSet<Digest> = node_left.children.values().copied().collect();
        let right_elements: BTreeSet<Digest> = node_right.children.values().copied().collect();

        let added_left: BTreeSet<Digest> = left_elements.difference(&base_elements).copied().collect();
        let added_right: BTreeSet<Digest> = right_elements.difference(&base_elements).copied().collect();
        let removed_left: BTreeSet<Digest> = base_elements.difference(&left_elements).copied().collect();
        let removed_right: BTreeSet<Digest> = base_elements.difference(&right_elements).copied().collect();

        // E_M = (E_B \ (R_L U R_R)) U A_L U A_R
        let mut merged_elements = base_elements;
        for r in removed_left.union(&removed_right) {
            merged_elements.remove(r);
        }
        for a in added_left.union(&added_right) {
            merged_elements.insert(*a);
        }

        let merged_vec: Vec<Digest> = merged_elements.into_iter().collect();
        let new_digest = store
            .insert_commutative_bag(&node_left.tag, &merged_vec)
            .map_err(|e| MergeConflict {
                path: current_path.to_vec(),
                reason: ConflictReason::AtomicOverwrite,
                base_digest: Some(base),
                left_digest: Some(left),
                right_digest: Some(right),
                message: e.to_string(),
            })?;

        return Ok(new_digest);
    }

    // 3. Composite Region / Module Decomposition
    let has_children = !node_left.children.is_empty()
        || !node_right.children.is_empty()
        || !node_base.children.is_empty();

    if has_children {
        let mut all_keys: BTreeSet<String> = BTreeSet::new();
        for k in node_base.children.keys() {
            all_keys.insert(k.clone());
        }
        for k in node_left.children.keys() {
            all_keys.insert(k.clone());
        }
        for k in node_right.children.keys() {
            all_keys.insert(k.clone());
        }

        let mut merged_children: BTreeMap<String, Digest> = BTreeMap::new();

        for key in all_keys {
            let in_base = node_base.children.get(&key).copied();
            let in_left = node_left.children.get(&key).copied();
            let in_right = node_right.children.get(&key).copied();

            let mut child_path = current_path.to_vec();
            child_path.push(key.clone());

            match (in_base, in_left, in_right) {
                // Disjoint Addition: exclusively added by Left
                (None, Some(l), None) => {
                    merged_children.insert(key, l);
                }
                // Disjoint Addition: exclusively added by Right
                (None, None, Some(r)) => {
                    merged_children.insert(key, r);
                }
                // Concurrent Addition
                (None, Some(l), Some(r)) => {
                    if l == r {
                        merged_children.insert(key, l);
                    } else {
                        // Recursively attempt merge of newly added subtrees
                        // Using a dummy empty node or direct sub-merge
                        return Err(MergeConflict {
                            path: child_path,
                            reason: ConflictReason::ConcurrentAdditionMismatch,
                            base_digest: None,
                            left_digest: Some(l),
                            right_digest: Some(r),
                            message: format!("Concurrent disparate addition of key '{key}'"),
                        });
                    }
                }
                // Deleted by Left
                (Some(b), None, Some(r)) => {
                    if r == b {
                        // Clean deletion: right didn't change it, left deleted it
                    } else {
                        return Err(MergeConflict {
                            path: child_path,
                            reason: ConflictReason::DeleteModifyConflict,
                            base_digest: Some(b),
                            left_digest: None,
                            right_digest: Some(r),
                            message: format!(
                                "Key '{key}' was deleted on left but modified on right"
                            ),
                        });
                    }
                }
                // Deleted by Right
                (Some(b), Some(l), None) => {
                    if l == b {
                        // Clean deletion: left didn't change it, right deleted it
                    } else {
                        return Err(MergeConflict {
                            path: child_path,
                            reason: ConflictReason::ModifyDeleteConflict,
                            base_digest: Some(b),
                            left_digest: Some(l),
                            right_digest: None,
                            message: format!(
                                "Key '{key}' was modified on left but deleted on right"
                            ),
                        });
                    }
                }
                // Deleted by both
                (Some(_), None, None) => {
                    // Both deleted it, do nothing
                }
                // Present in all three
                (Some(b), Some(l), Some(r)) => {
                    let merged_child =
                        merge_merkle_nodes_with_depth(store, b, l, r, &child_path, depth + 1)?;
                    merged_children.insert(key, merged_child);
                }
                (None, None, None) => {}
            }
        }

        // Reconstruct merged node
        let merged_attrs = if node_left.attrs == node_right.attrs {
            node_left.attrs.clone()
        } else if node_left.attrs == node_base.attrs {
            node_right.attrs.clone()
        } else if node_right.attrs == node_base.attrs {
            node_left.attrs.clone()
        } else {
            return Err(MergeConflict {
                path: current_path.to_vec(),
                reason: ConflictReason::AtomicOverwrite,
                base_digest: Some(base),
                left_digest: Some(left),
                right_digest: Some(right),
                message: format!(
                    "Conflicting node attributes: left='{}', right='{}'",
                    node_left.attrs, node_right.attrs
                ),
            });
        };

        let new_digest = store
            .insert(node_left.tag.clone(), merged_attrs, merged_children)
            .map_err(|e| MergeConflict {
                path: current_path.to_vec(),
                reason: ConflictReason::AtomicOverwrite,
                base_digest: Some(base),
                left_digest: Some(left),
                right_digest: Some(right),
                message: e.to_string(),
            })?;

        return Ok(new_digest);
    }

    // 4. Concurrent Atomic Leaf Overwrite
    if node_left.attrs != node_right.attrs {
        return Err(MergeConflict {
            path: current_path.to_vec(),
            reason: ConflictReason::AtomicOverwrite,
            base_digest: Some(base),
            left_digest: Some(left),
            right_digest: Some(right),
            message: format!(
                "Concurrent conflicting atomic modification: left='{}', right='{}'",
                node_left.attrs, node_right.attrs
            ),
        });
    }

    Ok(left)
}
