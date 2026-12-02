#![forbid(unsafe_code)]

use super::digest::Digest;
use super::node::MerkleNode;
use crate::error::CoreError;
use std::collections::HashMap;

pub const MAX_CYCLE_DEPTH: usize = 256;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Color {
    Gray,  // On current DFS stack
    Black, // Fully explored
}

pub struct CycleDetector;

impl CycleDetector {
    /// Validates that starting from `root` does not reach any cycles in `nodes`,
    /// using an explicit bounded iterative worklist (depth cap 256).
    pub fn assert_acyclic(
        root: Digest,
        nodes: &HashMap<Digest, MerkleNode>,
    ) -> Result<(), CoreError> {
        Self::max_acyclic_height(root, nodes).map(|_| ())
    }

    /// Validates acyclicity and checks total DAG height across both descendants (`nodes`)
    /// and ancestors (`parents`) so top-down (`root -> leaf`) insertions also enforce
    /// the `MAX_CYCLE_DEPTH` (256) bound.
    pub fn assert_acyclic_with_parents(
        root: Digest,
        nodes: &HashMap<Digest, MerkleNode>,
        parents: &HashMap<Digest, Vec<Digest>>,
    ) -> Result<(), CoreError> {
        let down_edges = Self::max_acyclic_height(root, nodes)?;
        let up_edges = Self::max_ancestor_depth(root, nodes, parents)?;
        if 1 + up_edges + down_edges > MAX_CYCLE_DEPTH {
            return Err(CoreError::RecursionLimitExceeded(format!(
                "Cycle detector exceeded maximum DAG depth of {MAX_CYCLE_DEPTH}"
            )));
        }
        Ok(())
    }

    fn max_acyclic_height(
        root: Digest,
        nodes: &HashMap<Digest, MerkleNode>,
    ) -> Result<usize, CoreError> {
        let mut visited: HashMap<Digest, Color> = HashMap::new();
        let mut heights: HashMap<Digest, usize> = HashMap::new();
        let mut stack: Vec<(Digest, Vec<Digest>)> = Vec::new();

        let initial_children: Vec<Digest> = nodes
            .get(&root)
            .map(|n| n.children.values().copied().collect())
            .unwrap_or_default();

        visited.insert(root, Color::Gray);
        stack.push((root, initial_children));

        while !stack.is_empty() {
            if stack.len() > MAX_CYCLE_DEPTH {
                return Err(CoreError::RecursionLimitExceeded(format!(
                    "Cycle detector exceeded maximum DAG depth of {MAX_CYCLE_DEPTH}"
                )));
            }

            let next_child = stack.last_mut().and_then(|(_, ch)| ch.pop());
            if let Some(child) = next_child {
                match visited.get(&child) {
                    Some(Color::Gray) => {
                        return Err(CoreError::CyclicGraphDetected(format!(
                            "Cycle detected at node {child}"
                        )));
                    }
                    Some(Color::Black) => continue,
                    None => {
                        visited.insert(child, Color::Gray);
                        let next_children: Vec<Digest> = nodes
                            .get(&child)
                            .map(|n| n.children.values().copied().collect())
                            .unwrap_or_default();
                        stack.push((child, next_children));
                    }
                }
            } else {
                let (curr, _) = stack.pop().unwrap();
                let mut h = 0usize;
                if let Some(node) = nodes.get(&curr) {
                    for ch in node.children.values() {
                        let ch_h = heights.get(ch).copied().unwrap_or(0);
                        h = h.max(1 + ch_h);
                    }
                }
                if 1 + h > MAX_CYCLE_DEPTH {
                    return Err(CoreError::RecursionLimitExceeded(format!(
                        "Cycle detector exceeded maximum DAG depth of {MAX_CYCLE_DEPTH}"
                    )));
                }
                heights.insert(curr, h);
                visited.insert(curr, Color::Black);
            }
        }

        Ok(heights.get(&root).copied().unwrap_or(0))
    }

    fn max_ancestor_depth(
        root: Digest,
        nodes: &HashMap<Digest, MerkleNode>,
        parents: &HashMap<Digest, Vec<Digest>>,
    ) -> Result<usize, CoreError> {
        let live_parents = |d: Digest| -> Vec<Digest> {
            parents
                .get(&d)
                .map(|ps| {
                    ps.iter()
                        .copied()
                        .filter(|p| {
                            nodes
                                .get(p)
                                .is_some_and(|n| n.children.values().any(|c| *c == d))
                        })
                        .collect()
                })
                .unwrap_or_default()
        };

        let initial_parents = live_parents(root);
        if initial_parents.is_empty() {
            return Ok(0);
        }

        let mut visited: HashMap<Digest, Color> = HashMap::new();
        let mut depths: HashMap<Digest, usize> = HashMap::new();
        let mut stack: Vec<(Digest, Vec<Digest>)> = Vec::new();

        visited.insert(root, Color::Gray);
        stack.push((root, initial_parents));

        while !stack.is_empty() {
            if stack.len() > MAX_CYCLE_DEPTH {
                return Err(CoreError::RecursionLimitExceeded(format!(
                    "Cycle detector exceeded maximum DAG depth of {MAX_CYCLE_DEPTH}"
                )));
            }

            let next_parent = stack.last_mut().and_then(|(_, ps)| ps.pop());
            if let Some(parent) = next_parent {
                match visited.get(&parent) {
                    Some(Color::Gray) => {
                        return Err(CoreError::CyclicGraphDetected(format!(
                            "Cycle detected at node {parent}"
                        )));
                    }
                    Some(Color::Black) => continue,
                    None => {
                        visited.insert(parent, Color::Gray);
                        let upper = live_parents(parent);
                        stack.push((parent, upper));
                    }
                }
            } else {
                let (curr, _) = stack.pop().unwrap();
                let mut d = 0usize;
                for p in live_parents(curr) {
                    let p_d = depths.get(&p).copied().unwrap_or(0);
                    d = d.max(1 + p_d);
                }
                if 1 + d > MAX_CYCLE_DEPTH {
                    return Err(CoreError::RecursionLimitExceeded(format!(
                        "Cycle detector exceeded maximum DAG depth of {MAX_CYCLE_DEPTH}"
                    )));
                }
                depths.insert(curr, d);
                visited.insert(curr, Color::Black);
            }
        }

        Ok(depths.get(&root).copied().unwrap_or(0))
    }
}
