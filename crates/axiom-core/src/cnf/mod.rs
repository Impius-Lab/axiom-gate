#![forbid(unsafe_code)]

pub mod alpha;
pub mod graph;
pub mod top_sort;

pub use alpha::encode_decl_canonical;
pub use graph::extract_symbols;
pub use top_sort::{canonical_topological_sort, compute_decl_hash, validate_declaration_order};
