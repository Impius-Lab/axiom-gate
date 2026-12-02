#![forbid(unsafe_code)]

use super::digest::Digest;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MerkleNode {
    pub tag: String,
    pub attrs: String,
    pub children: BTreeMap<String, Digest>,
    pub digest: Digest,
}

impl MerkleNode {
    pub fn new(tag: impl Into<String>, attrs: impl Into<String>, children: BTreeMap<String, Digest>) -> Self {
        let tag = tag.into();
        let attrs = attrs.into();
        let digest = compute_digest(&tag, &attrs, &children);
        Self {
            tag,
            attrs,
            children,
            digest,
        }
    }

    pub fn new_commutative(op_tag: &str, a: Digest, b: Digest) -> Self {
        let digest = compute_commutative_digest(op_tag, a, b);
        let mut children = BTreeMap::new();
        // Commutative canonical ordering: 0 is min, 1 is max
        let (min_d, max_d) = if a <= b { (a, b) } else { (b, a) };
        children.insert("0".into(), min_d);
        children.insert("1".into(), max_d);
        Self {
            tag: op_tag.into(),
            attrs: "commutative".into(),
            children,
            digest,
        }
    }

    pub fn new_commutative_bag(tag: impl Into<String>, elements: &[Digest]) -> Self {
        let mut children = BTreeMap::new();
        for d in elements {
            children.insert(d.to_hex(), *d);
        }
        Self::new(tag, "commutative_bag", children)
    }
}

/// Computes BLAKE3 digest: tag || attrs || sorted children (key_len || key || child_digest)
pub fn compute_digest(tag: &str, attrs: &str, children: &BTreeMap<String, Digest>) -> Digest {
    let mut hasher = blake3::Hasher::new();
    hasher.update(&(tag.len() as u32).to_le_bytes());
    hasher.update(tag.as_bytes());
    hasher.update(&(attrs.len() as u32).to_le_bytes());
    hasher.update(attrs.as_bytes());

    for (k, d) in children {
        hasher.update(&(k.len() as u32).to_le_bytes());
        hasher.update(k.as_bytes());
        hasher.update(&d.0);
    }

    Digest(*hasher.finalize().as_bytes())
}

/// Canonical commutative digest: min(a, b) || max(a, b)
pub fn compute_commutative_digest(op_tag: &str, a: Digest, b: Digest) -> Digest {
    let mut hasher = blake3::Hasher::new();
    hasher.update(op_tag.as_bytes());
    let (min_d, max_d) = if a <= b { (a, b) } else { (b, a) };
    hasher.update(&min_d.0);
    hasher.update(&max_d.0);
    Digest(*hasher.finalize().as_bytes())
}
