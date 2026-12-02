#![forbid(unsafe_code)]

use crate::ast::ops::{MlirAttr, MlirOp};
use crate::ast::region::MlirRegion;
use crate::ast::types::MlirType;
use crate::ast::values::MlirValue;

/// Builder helpers for CIRCT dialects (`hw`, `comb`, `seq`).
pub struct CirctDialect;

impl CirctDialect {
    /// Creates an `hw.module` definition.
    pub fn hw_module(name: &str, body: MlirRegion) -> MlirOp {
        MlirOp::new("hw", "module")
            .with_attributes(vec![("sym_name".to_string(), MlirAttr::String(name.to_string()))])
            .with_regions(vec![body])
    }

    /// Creates an `hw.output` operation.
    pub fn hw_output(outputs: Vec<MlirValue>) -> MlirOp {
        MlirOp::new("hw", "output").with_operands(outputs)
    }

    /// Creates a `comb.add` operation.
    pub fn comb_add(lhs: MlirValue, rhs: MlirValue, res: MlirValue, ty: MlirType) -> MlirOp {
        MlirOp::new("comb", "add")
            .with_operands(vec![lhs, rhs])
            .with_results(vec![(res, ty)])
    }

    /// Creates a `comb.mul` operation.
    pub fn comb_mul(lhs: MlirValue, rhs: MlirValue, res: MlirValue, ty: MlirType) -> MlirOp {
        MlirOp::new("comb", "mul")
            .with_operands(vec![lhs, rhs])
            .with_results(vec![(res, ty)])
    }

    /// Creates a `seq.compreg` sequential register.
    pub fn seq_compreg(
        d: MlirValue,
        clk: MlirValue,
        rst: MlirValue,
        reset_val: i64,
        q: MlirValue,
        ty: MlirType,
    ) -> MlirOp {
        MlirOp::new("seq", "compreg")
            .with_operands(vec![d, clk, rst])
            .with_results(vec![(q, ty.clone())])
            .with_attributes(vec![("reset_val".to_string(), MlirAttr::Int(reset_val, ty))])
    }
}
