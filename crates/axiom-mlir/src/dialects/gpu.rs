#![forbid(unsafe_code)]

use crate::ast::ops::{MlirAttr, MlirOp};
use crate::ast::values::MlirValue;

/// Builder helpers for the `gpu` MLIR dialect.
pub struct GpuDialect;

impl GpuDialect {
    pub const DIALECT: &'static str = "gpu";

    /// Creates a `gpu.launch_func` operation.
    pub fn launch_func(
        kernel_sym: &str,
        grid_dims: (MlirValue, MlirValue, MlirValue),
        block_dims: (MlirValue, MlirValue, MlirValue),
        kernel_args: Vec<MlirValue>,
    ) -> MlirOp {
        let mut operands = vec![
            grid_dims.0, grid_dims.1, grid_dims.2,
            block_dims.0, block_dims.1, block_dims.2,
        ];
        operands.extend(kernel_args);

        MlirOp::new(Self::DIALECT, "launch_func")
            .with_operands(operands)
            .with_attributes(vec![("kernel".to_string(), MlirAttr::Symbol(kernel_sym.to_string()))])
    }
}
