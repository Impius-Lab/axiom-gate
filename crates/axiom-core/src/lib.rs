#![forbid(unsafe_code)]
#![allow(clippy::result_large_err)]

pub mod cnf;
pub mod error;
pub mod ir;
pub mod merge;
pub mod merkle;
pub mod rosetta;

pub use cnf::{canonical_topological_sort, compute_decl_hash, validate_declaration_order};
pub use error::{CoreError, DiagnosticGraph, SourceSpan};
pub use ir::{
    BinaryOp, Declaration, Expr, GammaNode, LambdaNode, Literal, MemoryOp, OmegaNode, Param,
    PrimitiveType, ThetaNode, Type, UnaryOp,
};
pub use merge::{merge_merkle_nodes, ConflictReason, MergeConflict};
pub use merkle::{
    compute_commutative_digest, compute_digest, CycleDetector, Digest, MerkleNode, MerkleStore,
};
