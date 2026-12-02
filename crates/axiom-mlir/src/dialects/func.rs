#![forbid(unsafe_code)]

use crate::ast::ops::{MlirAttr, MlirOp};
use crate::ast::region::MlirRegion;
use crate::ast::types::MlirType;
use crate::ast::values::MlirValue;

/// Builder helpers for the upstream `func` MLIR dialect.
pub struct FuncDialect;

impl FuncDialect {
    pub const DIALECT: &'static str = "func";

    /// Creates a `func.func` function definition.
    pub fn func(
        name: &str,
        param_types: Vec<MlirType>,
        ret_types: Vec<MlirType>,
        body: MlirRegion,
    ) -> MlirOp {
        let func_ty = MlirType::Function {
            inputs: param_types,
            outputs: ret_types,
        };

        MlirOp::new(Self::DIALECT, "func")
            .with_attributes(vec![
                ("sym_name".to_string(), MlirAttr::String(name.to_string())),
                ("function_type".to_string(), MlirAttr::Type(func_ty)),
            ])
            .with_regions(vec![body])
    }

    /// Creates a `func.return` operation.
    pub fn return_op(vals: Vec<MlirValue>) -> MlirOp {
        MlirOp::new(Self::DIALECT, "return").with_operands(vals)
    }

    /// Creates a `func.call` operation.
    pub fn call(
        callee: &str,
        args: Vec<MlirValue>,
        results: Vec<(MlirValue, MlirType)>,
    ) -> MlirOp {
        MlirOp::new(Self::DIALECT, "call")
            .with_operands(args)
            .with_results(results)
            .with_attributes(vec![("callee".to_string(), MlirAttr::Symbol(callee.to_string()))])
    }
}
