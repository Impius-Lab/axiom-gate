#![forbid(unsafe_code)]

use crate::ast::ops::MlirOp;
use crate::ast::types::MlirType;
use crate::ast::values::MlirValue;

/// Builder helpers for the upstream `memref` MLIR dialect.
pub struct MemRefDialect;

impl MemRefDialect {
    pub const DIALECT: &'static str = "memref";

    /// Creates a `memref.alloca` operation.
    pub fn alloca(res: MlirValue, shape: Vec<i64>, elem_ty: MlirType) -> MlirOp {
        let memref_ty = MlirType::MemRef {
            shape,
            elem_ty: Box::new(elem_ty),
            memory_space: None,
        };
        MlirOp::new(Self::DIALECT, "alloca").with_results(vec![(res, memref_ty)])
    }

    /// Creates a `memref.alloc` operation.
    pub fn alloc(res: MlirValue, shape: Vec<i64>, elem_ty: MlirType) -> MlirOp {
        let memref_ty = MlirType::MemRef {
            shape,
            elem_ty: Box::new(elem_ty),
            memory_space: None,
        };
        MlirOp::new(Self::DIALECT, "alloc").with_results(vec![(res, memref_ty)])
    }

    /// Creates a `memref.load` operation.
    pub fn load(memref: MlirValue, indices: Vec<MlirValue>, res: MlirValue, elem_ty: MlirType) -> MlirOp {
        let mut operands = vec![memref];
        operands.extend(indices);
        MlirOp::new(Self::DIALECT, "load")
            .with_operands(operands)
            .with_results(vec![(res, elem_ty)])
    }

    /// Creates a `memref.store` operation.
    pub fn store(val: MlirValue, memref: MlirValue, indices: Vec<MlirValue>) -> MlirOp {
        let mut operands = vec![val, memref];
        operands.extend(indices);
        MlirOp::new(Self::DIALECT, "store").with_operands(operands)
    }

    /// Creates a `memref.dealloc` operation.
    pub fn dealloc(memref: MlirValue) -> MlirOp {
        MlirOp::new(Self::DIALECT, "dealloc").with_operands(vec![memref])
    }
}
