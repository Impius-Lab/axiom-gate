#![forbid(unsafe_code)]

use super::ops::{MlirAttr, MlirOp};
use super::region::MlirRegion;
use serde::{Deserialize, Serialize};

/// High-level MLIR Module containing top-level operations and attributes.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MlirModule {
    pub name: String,
    pub attributes: Vec<(String, MlirAttr)>,
    pub body: MlirRegion,
}

impl MlirModule {
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            attributes: Vec::new(),
            body: MlirRegion::default(),
        }
    }

    pub fn with_attribute(mut self, key: impl Into<String>, val: MlirAttr) -> Self {
        self.attributes.push((key.into(), val));
        self
    }

    pub fn push_op(&mut self, op: MlirOp) {
        if self.body.blocks.is_empty() {
            self.body.push_block(crate::ast::block::MlirBlock::new(""));
        }
        if let Some(block) = self.body.entry_block_mut() {
            block.push_op(op);
        }
    }
}
