#![forbid(unsafe_code)]

use crate::merkle::Digest;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ConflictReason {
    TagMismatch,
    AtomicOverwrite,
    ConcurrentAdditionMismatch,
    DeleteModifyConflict,
    ModifyDeleteConflict,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MergeConflict {
    pub path: Vec<String>,
    pub reason: ConflictReason,
    pub base_digest: Option<Digest>,
    pub left_digest: Option<Digest>,
    pub right_digest: Option<Digest>,
    pub message: String,
}

impl std::fmt::Display for MergeConflict {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "MergeConflict at '{:?}': {:?} - {}",
            self.path, self.reason, self.message
        )
    }
}

impl std::error::Error for MergeConflict {}
