#![forbid(unsafe_code)]

use crate::ast::block::MlirBlock;
use crate::ast::module::MlirModule;
use crate::ast::region::MlirRegion;
use crate::error::MlirError;

/// Lowers `axiom` dialect operations in an `MlirModule` to standard upstream dialects:
/// `func`, `arith`, `scf`, `memref`.
pub fn lower_to_standard(module: &mut MlirModule) -> Result<(), MlirError> {
    for block in &mut module.body.blocks {
        lower_block(block)?;
    }
    Ok(())
}

fn lower_block(block: &mut MlirBlock) -> Result<(), MlirError> {
    let mut new_ops = Vec::new();

    for mut op in block.ops.drain(..) {
        // Lower nested regions recursively first
        for region in &mut op.regions {
            lower_region(region)?;
        }

        match (op.dialect.as_str(), op.op_name.as_str()) {
            ("axiom", "lambda") => {
                op.dialect = "func".to_string();
                op.op_name = "func".to_string();
                new_ops.push(op);
            }
            ("axiom", "ret") => {
                op.dialect = "func".to_string();
                op.op_name = "return".to_string();
                new_ops.push(op);
            }
            ("axiom", "call") => {
                op.dialect = "func".to_string();
                op.op_name = "call".to_string();
                new_ops.push(op);
            }
            ("axiom", "gamma") => {
                op.dialect = "scf".to_string();
                op.op_name = "if".to_string();
                new_ops.push(op);
            }
            ("axiom", "theta") => {
                op.dialect = "scf".to_string();
                op.op_name = "while".to_string();
                new_ops.push(op);
            }
            ("axiom", "yield") => {
                op.dialect = "scf".to_string();
                op.op_name = "yield".to_string();
                new_ops.push(op);
            }
            ("axiom", "condition") => {
                op.dialect = "scf".to_string();
                op.op_name = "condition".to_string();
                new_ops.push(op);
            }
            _ => {
                new_ops.push(op);
            }
        }
    }

    block.ops = new_ops;
    Ok(())
}

fn lower_region(region: &mut MlirRegion) -> Result<(), MlirError> {
    for block in &mut region.blocks {
        lower_block(block)?;
    }
    Ok(())
}
