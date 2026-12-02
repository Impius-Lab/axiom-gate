#![forbid(unsafe_code)]

use crate::ast::block::MlirBlock;
use crate::ast::module::MlirModule;
use crate::ast::ops::{MlirAttr, MlirOp};
use crate::ast::region::MlirRegion;
use crate::ast::types::MlirType;
use crate::ast::values::MlirValue;
use crate::dialects::arith::ArithDialect;
use crate::dialects::memref::MemRefDialect;
use crate::error::MlirError;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct BufferizationReport {
    pub in_place_reuses: usize,
    pub stack_mutations: usize,
    pub heap_allocations: usize,
}

fn max_ssa_id_in_value(val: &MlirValue) -> u32 {
    match val {
        MlirValue::Ssa(id) => *id,
        MlirValue::Named(_) => 0,
    }
}

fn max_ssa_id_in_op(op: &MlirOp) -> u32 {
    let mut max_id = 0;
    for val in &op.operands {
        max_id = max_id.max(max_ssa_id_in_value(val));
    }
    for (val, _) in &op.results {
        max_id = max_id.max(max_ssa_id_in_value(val));
    }
    for region in &op.regions {
        for block in &region.blocks {
            max_id = max_id.max(max_ssa_id_in_block(block));
        }
    }
    max_id
}

fn max_ssa_id_in_block(block: &MlirBlock) -> u32 {
    let mut max_id = 0;
    for (val, _) in &block.args {
        max_id = max_id.max(max_ssa_id_in_value(val));
    }
    for op in &block.ops {
        max_id = max_id.max(max_ssa_id_in_op(op));
    }
    max_id
}

fn compute_max_ssa_id(module: &MlirModule) -> u32 {
    let mut max_id = 0;
    for block in &module.body.blocks {
        max_id = max_id.max(max_ssa_id_in_block(block));
    }
    max_id
}

/// Performs One-Shot Bufferization on an `MlirModule`, lowering MVS mutable bindings
/// and FBIP constructor reuses into in-place `memref.store` operations with 0 heap allocations.
pub fn bufferize_module(module: &mut MlirModule) -> Result<BufferizationReport, MlirError> {
    let mut report = BufferizationReport::default();
    let mut next_const_id = compute_max_ssa_id(module).max(9000) + 1;

    for block in &mut module.body.blocks {
        bufferize_block(block, &mut report, &mut next_const_id)?;
    }

    Ok(report)
}

fn bufferize_block(
    block: &mut MlirBlock,
    report: &mut BufferizationReport,
    next_const_id: &mut u32,
) -> Result<(), MlirError> {
    let mut new_ops = Vec::new();

    for op in block.ops.drain(..) {
        if !op.regions.is_empty() {
            let mut bufferized_op = op;
            for region in &mut bufferized_op.regions {
                bufferize_region(region, report, next_const_id)?;
            }
            new_ops.push(bufferized_op);
            continue;
        }

        match (op.dialect.as_str(), op.op_name.as_str()) {
            ("axiom", "var_mut") => {
                // Lowering axiom.var_mut %init ->
                // %slot = memref.alloca() : memref<1 x !T>
                // %c0 = arith.constant 0 : index
                // memref.store %init, %slot[%c0]
                let init_val = op.operands[0].clone();
                let (slot_val, elem_ty) = if let Some((slot, MlirType::AxiomMut(inner))) = op.results.first() {
                    (slot.clone(), *inner.clone())
                } else {
                    (op.results[0].0.clone(), MlirType::SI(64))
                };

                let alloca_op = MemRefDialect::alloca(slot_val.clone(), vec![1], elem_ty);
                new_ops.push(alloca_op);

                let c0_val = MlirValue::Ssa(*next_const_id);
                *next_const_id += 1;
                let c0_op = ArithDialect::constant_int(c0_val.clone(), 0, MlirType::Index);
                new_ops.push(c0_op);

                let store_op = MemRefDialect::store(init_val, slot_val, vec![c0_val]);
                new_ops.push(store_op);

                report.stack_mutations += 1;
            }
            ("axiom", "assign_mut") => {
                // Lowering axiom.assign_mut %slot, %new_val ->
                // %c0 = arith.constant 0 : index
                // memref.store %new_val, %slot[%c0]
                let slot_val = op.operands[0].clone();
                let new_val = op.operands[1].clone();

                let c0_val = MlirValue::Ssa(*next_const_id);
                *next_const_id += 1;
                let c0_op = ArithDialect::constant_int(c0_val.clone(), 0, MlirType::Index);
                new_ops.push(c0_op);

                let store_op = MemRefDialect::store(new_val, slot_val, vec![c0_val]);
                new_ops.push(store_op);

                report.stack_mutations += 1;
            }
            ("axiom", "load_mut") => {
                // Lowering axiom.load_mut %slot : !T ->
                // %c0 = arith.constant 0 : index
                // %res = memref.load %slot[%c0] : !T
                let slot_val = op.operands[0].clone();
                let (res_val, elem_ty) = op
                    .results
                    .first()
                    .cloned()
                    .unwrap_or((MlirValue::Ssa(*next_const_id), MlirType::SI(64)));

                let c0_val = MlirValue::Ssa(*next_const_id);
                *next_const_id += 1;
                let c0_op = ArithDialect::constant_int(c0_val.clone(), 0, MlirType::Index);
                new_ops.push(c0_op);

                let mut load_op = MemRefDialect::load(slot_val, vec![c0_val], res_val, elem_ty);
                load_op
                    .attributes
                    .push(("byte_offset".to_string(), MlirAttr::Int(0, MlirType::Index)));
                new_ops.push(load_op);
            }
            ("axiom", "reuse") => {
                // In-place FBIP reuse:
                // %tok is reused directly without any heap allocation!
                // Fields sit past the 8-byte RC/tag header at byte offsets 8 + i * 8.
                let tok_val = op.operands[0].clone();
                let (res_val, res_ty) = op.results.first().cloned().unwrap_or_else(|| {
                    (
                        tok_val.clone(),
                        MlirType::AxiomPtr(Box::new(MlirType::Custom("any".to_string()))),
                    )
                });

                for (i, field_arg) in op.operands.iter().skip(1).enumerate() {
                    let byte_offset = 8 + (i as i64) * 8;
                    let offset_val = MlirValue::Ssa(*next_const_id);
                    *next_const_id += 1;
                    let offset_op =
                        ArithDialect::constant_int(offset_val.clone(), byte_offset, MlirType::Index);
                    new_ops.push(offset_op);

                    let mut store_op =
                        MemRefDialect::store(field_arg.clone(), tok_val.clone(), vec![offset_val]);
                    store_op.attributes.push((
                        "byte_offset".to_string(),
                        MlirAttr::Int(byte_offset, MlirType::Index),
                    ));
                    new_ops.push(store_op);
                }

                // Forward token as result
                let identity_op = MlirOp::new("arith", "identity")
                    .with_operands(vec![tok_val])
                    .with_results(vec![(res_val, res_ty)]);
                new_ops.push(identity_op);

                report.in_place_reuses += 1;
                // Note: report.heap_allocations remains strictly 0!
            }
            ("axiom", "alloc_region") => {
                // Scoped bump arena bufferization:
                // %arena = memref.alloca() : memref<65536 x i8>
                let res_val = op.results[0].0.clone();
                let alloca_op = MemRefDialect::alloca(res_val, vec![65536], MlirType::SI(8));
                new_ops.push(alloca_op);
            }
            ("axiom", "dealloc_region") => {
                // O(1) bulk teardown: marker reset in bufferized model
                let dealloc_op = MlirOp::new("axiom", "region_teardown")
                    .with_operands(op.operands)
                    .with_attributes(vec![("bulk_reset".to_string(), MlirAttr::Bool(true))]);
                new_ops.push(dealloc_op);
            }
            _ => {
                new_ops.push(op);
            }
        }
    }

    block.ops = new_ops;
    Ok(())
}

fn bufferize_region(
    region: &mut MlirRegion,
    report: &mut BufferizationReport,
    next_const_id: &mut u32,
) -> Result<(), MlirError> {
    for block in &mut region.blocks {
        bufferize_block(block, report, next_const_id)?;
    }
    Ok(())
}
