#![forbid(unsafe_code)]

use super::alpha::encode_decl_canonical;
use super::graph::extract_symbols;
use crate::error::CoreError;
use crate::ir::regions::Declaration;
use std::cmp::Ordering;
use std::collections::{BinaryHeap, HashMap, HashSet};

/// Computes a deterministic 256-bit BLAKE3 digest for an alpha-normalized AST declaration
pub fn compute_decl_hash(decl: &Declaration) -> [u8; 32] {
    let mut canonical_bytes = Vec::with_capacity(256);
    encode_decl_canonical(decl, &mut canonical_bytes);
    *blake3::hash(&canonical_bytes).as_bytes()
}

/// Helper struct for Min-Priority Queue ordered by BLAKE3 digest
#[derive(Clone)]
struct QueueEntry {
    hash: [u8; 32],
    index: usize,
}

impl PartialEq for QueueEntry {
    fn eq(&self, other: &Self) -> bool {
        self.hash == other.hash && self.index == other.index
    }
}

impl Eq for QueueEntry {}

impl PartialOrd for QueueEntry {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

// Reverse ordering for Min-Heap (ascending hash, then ascending original index)
impl Ord for QueueEntry {
    fn cmp(&self, other: &Self) -> Ordering {
        other
            .hash
            .cmp(&self.hash)
            .then_with(|| other.index.cmp(&self.index))
    }
}

/// Validates that declarations follow strict declaration-before-use (zero forward references)
pub fn validate_declaration_order(decls: &[Declaration]) -> Result<(), CoreError> {
    let mut defined_so_far = HashSet::new();

    // Map all symbol definitions to their declaration index
    let mut all_defs: HashMap<String, usize> = HashMap::new();
    for (idx, d) in decls.iter().enumerate() {
        let (defs, _) = extract_symbols(d);
        for def in defs {
            all_defs.insert(def, idx);
        }
    }

    for (current_idx, d) in decls.iter().enumerate() {
        let (defs, uses) = extract_symbols(d);

        for used_sym in uses {
            if let Some(&def_idx) = all_defs.get(&used_sym) {
                if def_idx > current_idx {
                    return Err(CoreError::IllegalForwardReference {
                        symbol: used_sym,
                        defined_at: def_idx,
                        used_at: current_idx,
                    });
                }
            }
        }

        defined_so_far.extend(defs);
    }

    Ok(())
}

/// Sorts declarations into BLAKE3 Canonical Normal Form:
/// - Topological order (dependency-first)
/// - Strict declaration-before-use
/// - Independent declarations sorted by ascending BLAKE3 digest
pub fn canonical_topological_sort(decls: &[Declaration]) -> Result<Vec<Declaration>, CoreError> {
    let n = decls.len();
    if n <= 1 {
        return Ok(decls.to_vec());
    }

    // 1. Symbol definitions to declaration index
    let mut sym_to_decl = HashMap::new();
    let mut decl_symbols = Vec::with_capacity(n);
    let mut decl_hashes = Vec::with_capacity(n);

    for (i, d) in decls.iter().enumerate() {
        let (defs, uses) = extract_symbols(d);
        for def in &defs {
            sym_to_decl.insert(def.clone(), i);
        }
        decl_symbols.push((defs, uses));
        decl_hashes.push(compute_decl_hash(d));
    }

    // 2. Build dependency DAG: edges[u] contains v where v depends on u (u must precede v)
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut in_degree: Vec<usize> = vec![0; n];

    for (v_idx, (_, uses)) in decl_symbols.iter().enumerate() {
        let mut dep_u_set = HashSet::new();
        for u_sym in uses {
            if let Some(&u_idx) = sym_to_decl.get(u_sym) {
                if u_idx != v_idx {
                    dep_u_set.insert(u_idx);
                }
            }
        }
        for &u_idx in &dep_u_set {
            edges[u_idx].push(v_idx);
            in_degree[v_idx] += 1;
        }
    }

    // 3. Kahn's Algorithm with Min-Priority Queue ordered by BLAKE3 hash
    let mut heap = BinaryHeap::new();
    for (i, &deg) in in_degree.iter().enumerate() {
        if deg == 0 {
            heap.push(QueueEntry {
                hash: decl_hashes[i],
                index: i,
            });
        }
    }

    let mut result_indices = Vec::with_capacity(n);
    while let Some(QueueEntry { index: u, .. }) = heap.pop() {
        result_indices.push(u);
        for &v in &edges[u] {
            in_degree[v] -= 1;
            if in_degree[v] == 0 {
                heap.push(QueueEntry {
                    hash: decl_hashes[v],
                    index: v,
                });
            }
        }
    }

    if result_indices.len() != n {
        return Err(CoreError::IllegalMutualRecursion(
            "Mutual recursion cycle detected outside explicit mutual block".into(),
        ));
    }

    let sorted_decls = result_indices.into_iter().map(|i| decls[i].clone()).collect();
    Ok(sorted_decls)
}
