#![forbid(unsafe_code)]

use super::block::MlirBlock;
use serde::{Deserialize, Serialize};

/// A nested MLIR region containing an ordered sequence of basic blocks.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct MlirRegion {
    pub blocks: Vec<MlirBlock>,
}

impl MlirRegion {
    pub fn new() -> Self {
        Self { blocks: Vec::new() }
    }

    pub fn single_block(block: MlirBlock) -> Self {
        Self {
            blocks: vec![block],
        }
    }

    pub fn push_block(&mut self, block: MlirBlock) {
        self.blocks.push(block);
    }

    pub fn entry_block(&self) -> Option<&MlirBlock> {
        self.blocks.first()
    }

    pub fn entry_block_mut(&mut self) -> Option<&mut MlirBlock> {
        self.blocks.first_mut()
    }
}
