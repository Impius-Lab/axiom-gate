#![forbid(unsafe_code)]

use super::ops::MlirOp;
use super::types::MlirType;
use super::values::MlirValue;
use serde::{Deserialize, Serialize};

/// A basic block containing optional label, arguments, and a sequence of operations.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MlirBlock {
    pub label: String,
    pub args: Vec<(MlirValue, MlirType)>,
    pub ops: Vec<MlirOp>,
}

impl MlirBlock {
    pub fn new(label: impl Into<String>) -> Self {
        Self {
            label: label.into(),
            args: Vec::new(),
            ops: Vec::new(),
        }
    }

    pub fn with_args(mut self, args: Vec<(MlirValue, MlirType)>) -> Self {
        self.args = args;
        self
    }

    pub fn push_op(&mut self, op: MlirOp) {
        self.ops.push(op);
    }
}
