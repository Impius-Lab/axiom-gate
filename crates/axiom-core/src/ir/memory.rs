#![forbid(unsafe_code)]

use super::nodes::Expr;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum MemoryOp {
    /// Increments reference count (elided when borrowed)
    Dup(String),
    /// Decrements reference count and reclaims when RC == 0
    Drop(String),
    /// When RC == 1, captures cell into ReuseToken without allocator deallocation
    DropReuse(String),
    /// Reinitializes memory cell referenced by ReuseToken in-place (FBIP 0 bytes allocated)
    Reuse {
        token: String,
        ctor: String,
        args: Vec<Expr>,
    },
    /// Scoped bump-pointer region arena (O(1) bulk teardown on exit)
    RegionScope {
        region: String,
        body: Box<Expr>,
    },
    /// Allocates within bump-pointer region
    RegionAlloc {
        region: String,
        ctor: String,
        args: Vec<Expr>,
    },
}
