#![forbid(unsafe_code)]

use crate::ast::ops::{MlirAttr, MlirOp};
use crate::ast::types::MlirType;
use crate::ast::values::MlirValue;

/// Builder helpers for the upstream `arith` MLIR dialect.
pub struct ArithDialect;

impl ArithDialect {
    pub const DIALECT: &'static str = "arith";

    /// Creates an `arith.constant` for an integer.
    pub fn constant_int(res: MlirValue, val: i64, ty: MlirType) -> MlirOp {
        MlirOp::new(Self::DIALECT, "constant")
            .with_results(vec![(res, ty.clone())])
            .with_attributes(vec![("value".to_string(), MlirAttr::Int(val, ty))])
    }

    /// Creates an `arith.constant` for a float.
    pub fn constant_float(res: MlirValue, val: f64, ty: MlirType) -> MlirOp {
        MlirOp::new(Self::DIALECT, "constant")
            .with_results(vec![(res, ty)])
            .with_attributes(vec![("value".to_string(), MlirAttr::Float(val.to_string()))])
    }

    /// Creates an `arith.constant` for a boolean.
    pub fn constant_bool(res: MlirValue, val: bool) -> MlirOp {
        MlirOp::new(Self::DIALECT, "constant")
            .with_results(vec![(res, MlirType::Bool)])
            .with_attributes(vec![("value".to_string(), MlirAttr::Bool(val))])
    }

    pub fn binary_int(op: &str, lhs: MlirValue, rhs: MlirValue, res: MlirValue, ty: MlirType) -> MlirOp {
        MlirOp::new(Self::DIALECT, op)
            .with_operands(vec![lhs, rhs])
            .with_results(vec![(res, ty)])
    }

    pub fn addi(lhs: MlirValue, rhs: MlirValue, res: MlirValue, ty: MlirType) -> MlirOp {
        Self::binary_int("addi", lhs, rhs, res, ty)
    }

    pub fn subi(lhs: MlirValue, rhs: MlirValue, res: MlirValue, ty: MlirType) -> MlirOp {
        Self::binary_int("subi", lhs, rhs, res, ty)
    }

    pub fn muli(lhs: MlirValue, rhs: MlirValue, res: MlirValue, ty: MlirType) -> MlirOp {
        Self::binary_int("muli", lhs, rhs, res, ty)
    }

    pub fn divsi(lhs: MlirValue, rhs: MlirValue, res: MlirValue, ty: MlirType) -> MlirOp {
        Self::binary_int("divsi", lhs, rhs, res, ty)
    }

    pub fn divui(lhs: MlirValue, rhs: MlirValue, res: MlirValue, ty: MlirType) -> MlirOp {
        Self::binary_int("divui", lhs, rhs, res, ty)
    }

    pub fn cmpi(predicate: &str, lhs: MlirValue, rhs: MlirValue, res: MlirValue) -> MlirOp {
        MlirOp::new(Self::DIALECT, "cmpi")
            .with_operands(vec![lhs, rhs])
            .with_results(vec![(res, MlirType::Bool)])
            .with_attributes(vec![("predicate".to_string(), MlirAttr::String(predicate.to_string()))])
    }

    pub fn addf(lhs: MlirValue, rhs: MlirValue, res: MlirValue, ty: MlirType) -> MlirOp {
        Self::binary_int("addf", lhs, rhs, res, ty)
    }

    pub fn subf(lhs: MlirValue, rhs: MlirValue, res: MlirValue, ty: MlirType) -> MlirOp {
        Self::binary_int("subf", lhs, rhs, res, ty)
    }

    pub fn mulf(lhs: MlirValue, rhs: MlirValue, res: MlirValue, ty: MlirType) -> MlirOp {
        Self::binary_int("mulf", lhs, rhs, res, ty)
    }

    pub fn divf(lhs: MlirValue, rhs: MlirValue, res: MlirValue, ty: MlirType) -> MlirOp {
        Self::binary_int("divf", lhs, rhs, res, ty)
    }

    pub fn cmpf(predicate: &str, lhs: MlirValue, rhs: MlirValue, res: MlirValue) -> MlirOp {
        MlirOp::new(Self::DIALECT, "cmpf")
            .with_operands(vec![lhs, rhs])
            .with_results(vec![(res, MlirType::Bool)])
            .with_attributes(vec![(
                "predicate".to_string(),
                MlirAttr::String(predicate.to_string()),
            )])
    }
}
