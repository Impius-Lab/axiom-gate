#![forbid(unsafe_code)]

pub mod debruijn;

pub use debruijn::{lift_expr, lower_expr, surface_to_wire, wire_to_surface, LexicalEnv};
