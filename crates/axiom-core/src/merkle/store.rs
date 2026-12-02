#![forbid(unsafe_code)]

use super::cycle::CycleDetector;
use super::digest::Digest;
use super::node::{compute_commutative_digest, compute_digest, MerkleNode};
use crate::error::CoreError;
use std::collections::{BTreeMap, HashMap};

#[derive(Default, Debug, Clone)]
pub struct MerkleStore {
    pub nodes: HashMap<Digest, MerkleNode>,
    pub proof_cache: HashMap<Digest, Digest>,
    parents: HashMap<Digest, Vec<Digest>>,
}

impl MerkleStore {
    pub fn new() -> Self {
        Self::default()
    }

    fn record_parent_links(&mut self, parent: Digest, children: &BTreeMap<String, Digest>) {
        if self.parents.len() > self.nodes.len().saturating_mul(2).saturating_add(64) {
            let nodes_ref = &self.nodes;
            self.parents.retain(|_, ps| {
                ps.retain(|p| nodes_ref.contains_key(p));
                !ps.is_empty()
            });
        }
        for &child in children.values() {
            let list = self.parents.entry(child).or_default();
            if !list.contains(&parent) {
                list.push(parent);
            }
        }
    }

    fn rollback_parent_links(&mut self, parent: Digest, children: &BTreeMap<String, Digest>) {
        for child in children.values() {
            if let Some(list) = self.parents.get_mut(child) {
                list.retain(|&p| p != parent);
                if list.is_empty() {
                    self.parents.remove(child);
                }
            }
        }
    }

    /// Inserts a node into the store with content-addressing and deduplication
    pub fn insert(
        &mut self,
        tag: impl Into<String>,
        attrs: impl Into<String>,
        children: BTreeMap<String, Digest>,
    ) -> Result<Digest, CoreError> {
        let tag = tag.into();
        let attrs = attrs.into();
        let digest = compute_digest(&tag, &attrs, &children);

        // Deduplication: if identical node exists, return existing hash
        if self.nodes.contains_key(&digest) {
            return Ok(digest);
        }

        self.record_parent_links(digest, &children);

        // Insert node provisionally to check for cycles and total depth
        let node = MerkleNode {
            tag,
            attrs,
            children: children.clone(),
            digest,
        };
        self.nodes.insert(digest, node);

        // Cycle & bidirectional depth detection check
        if let Err(e) = CycleDetector::assert_acyclic_with_parents(digest, &self.nodes, &self.parents) {
            self.nodes.remove(&digest);
            self.rollback_parent_links(digest, &children);
            return Err(e);
        }

        Ok(digest)
    }

    /// Inserts a commutative binary operation node canonicalized by digest order
    pub fn insert_commutative(
        &mut self,
        op_tag: &str,
        a: Digest,
        b: Digest,
    ) -> Result<Digest, CoreError> {
        let digest = compute_commutative_digest(op_tag, a, b);

        if self.nodes.contains_key(&digest) {
            return Ok(digest);
        }

        let node = MerkleNode::new_commutative(op_tag, a, b);
        let children = node.children.clone();
        self.record_parent_links(digest, &children);
        self.nodes.insert(digest, node);

        if let Err(e) = CycleDetector::assert_acyclic_with_parents(digest, &self.nodes, &self.parents) {
            self.nodes.remove(&digest);
            self.rollback_parent_links(digest, &children);
            return Err(e);
        }

        Ok(digest)
    }

    /// Inserts an associative/commutative bag node whose children are canonicalized
    /// by sorted digest hex strings, guaranteeing identical roots for any element permutation.
    pub fn insert_commutative_bag(
        &mut self,
        tag: impl Into<String>,
        elements: &[Digest],
    ) -> Result<Digest, CoreError> {
        let mut children = BTreeMap::new();
        for d in elements {
            children.insert(d.to_hex(), *d);
        }
        self.insert(tag, "commutative_bag", children)
    }

    pub fn get(&self, digest: &Digest) -> Option<&MerkleNode> {
        self.nodes.get(digest)
    }

    pub fn contains(&self, digest: &Digest) -> bool {
        self.nodes.contains_key(digest)
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    pub fn register_proof(&mut self, node_hash: Digest, proof_hash: Digest) {
        self.proof_cache.insert(node_hash, proof_hash);
    }

    pub fn lookup_proof(&self, node_hash: &Digest) -> Option<Digest> {
        self.proof_cache.get(node_hash).copied()
    }
}
