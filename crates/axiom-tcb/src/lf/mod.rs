#![forbid(unsafe_code)]

pub mod check;
pub mod norm;
pub mod subst;
pub mod syntax;

pub use check::{check_kind, check_type, synthesize_type};
pub use norm::{is_beta_eta_convertible, normalize_term, normalize_type, whnf_term, whnf_type};
pub use subst::{shift_term, shift_type, subst_term, subst_type};
pub use syntax::{Kind, Signature, Term, Type};
