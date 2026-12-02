#![forbid(unsafe_code)]

pub mod conflict;
pub mod three_way;

pub use conflict::{ConflictReason, MergeConflict};
pub use three_way::merge_merkle_nodes;
