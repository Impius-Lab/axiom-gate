#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};
use std::fmt;

/// Strongly-typed SSA Value identifier.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum MlirValue {
    Ssa(u32),
    Named(String),
}

impl MlirValue {
    pub fn ssa(id: u32) -> Self {
        Self::Ssa(id)
    }

    pub fn named(name: impl Into<String>) -> Self {
        Self::Named(name.into())
    }
}

impl fmt::Display for MlirValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MlirValue::Ssa(id) => write!(f, "%{id}"),
            MlirValue::Named(name) => write!(f, "%{name}"),
        }
    }
}
