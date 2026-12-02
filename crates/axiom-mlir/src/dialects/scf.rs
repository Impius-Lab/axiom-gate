#![forbid(unsafe_code)]

use crate::ast::ops::MlirOp;
use crate::ast::region::MlirRegion;
use crate::ast::types::MlirType;
use crate::ast::values::MlirValue;

/// Builder helpers for the upstream `scf` (Structured Control Flow) MLIR dialect.
pub struct ScfDialect;

impl ScfDialect {
    pub const DIALECT: &'static str = "scf";

    /// Creates an `scf.if` structured conditional.
    pub fn if_op(
        cond: MlirValue,
        results: Vec<(MlirValue, MlirType)>,
        then_region: MlirRegion,
        else_region: Option<MlirRegion>,
    ) -> MlirOp {
        let mut regions = vec![then_region];
        if let Some(else_r) = else_region {
            regions.push(else_r);
        }

        MlirOp::new(Self::DIALECT, "if")
            .with_operands(vec![cond])
            .with_results(results)
            .with_regions(regions)
    }

    /// Creates an `scf.yield` yield operation.
    pub fn yield_op(vals: Vec<MlirValue>) -> MlirOp {
        MlirOp::new(Self::DIALECT, "yield").with_operands(vals)
    }

    /// Creates an `scf.while` loop.
    pub fn while_op(
        inits: Vec<MlirValue>,
        results: Vec<(MlirValue, MlirType)>,
        before_region: MlirRegion,
        after_region: MlirRegion,
    ) -> MlirOp {
        MlirOp::new(Self::DIALECT, "while")
            .with_operands(inits)
            .with_results(results)
            .with_regions(vec![before_region, after_region])
    }

    /// Creates an `scf.condition` loop continuation.
    pub fn condition(cond: MlirValue, args: Vec<MlirValue>) -> MlirOp {
        let mut operands = vec![cond];
        operands.extend(args);
        MlirOp::new(Self::DIALECT, "condition").with_operands(operands)
    }
}
