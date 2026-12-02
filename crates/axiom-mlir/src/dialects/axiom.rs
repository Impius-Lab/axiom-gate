#![forbid(unsafe_code)]

use crate::ast::ops::{MlirAttr, MlirOp};
use crate::ast::region::MlirRegion;
use crate::ast::types::MlirType;
use crate::ast::values::MlirValue;

/// Builder helpers for the `axiom` MLIR dialect.
pub struct AxiomDialect;

impl AxiomDialect {
    pub const DIALECT: &'static str = "axiom";

    /// Creates an `axiom.omega` module boundary operation.
    pub fn omega(name: &str, digest: Option<[u8; 32]>, body: MlirRegion) -> MlirOp {
        let mut op = MlirOp::new(Self::DIALECT, "omega")
            .with_regions(vec![body]);
        let mut attrs = vec![("sym_name".to_string(), MlirAttr::String(name.to_string()))];
        if let Some(d) = digest {
            let hex_digest = blake3::Hash::from_bytes(d).to_hex().to_string();
            attrs.push(("blake3_digest".to_string(), MlirAttr::String(hex_digest)));
        }
        op.attributes = attrs;
        op
    }

    /// Creates an `axiom.lambda` function definition operation.
    pub fn lambda(
        name: &str,
        arg_types: Vec<MlirType>,
        ret_type: MlirType,
        effects: Vec<String>,
        param_borrows: Vec<bool>,
        body: MlirRegion,
    ) -> MlirOp {
        let effect_attrs = MlirAttr::Array(effects.into_iter().map(MlirAttr::String).collect());
        let borrow_attrs = MlirAttr::Array(param_borrows.into_iter().map(MlirAttr::Bool).collect());
        let func_ty = MlirType::Function {
            inputs: arg_types,
            outputs: if ret_type == MlirType::Unit { vec![] } else { vec![ret_type] },
        };

        MlirOp::new(Self::DIALECT, "lambda")
            .with_attributes(vec![
                ("sym_name".to_string(), MlirAttr::String(name.to_string())),
                ("function_type".to_string(), MlirAttr::Type(func_ty)),
                ("effects".to_string(), effect_attrs),
                ("param_borrows".to_string(), borrow_attrs),
            ])
            .with_regions(vec![body])
    }

    /// Creates a bodyless external contract stub (`extern_import`) operation.
    pub fn lambda_extern(
        name: &str,
        arg_types: Vec<MlirType>,
        ret_type: MlirType,
        effects: Vec<String>,
        param_borrows: Vec<bool>,
    ) -> MlirOp {
        let effect_attrs = MlirAttr::Array(effects.into_iter().map(MlirAttr::String).collect());
        let borrow_attrs = MlirAttr::Array(param_borrows.into_iter().map(MlirAttr::Bool).collect());
        let func_ty = MlirType::Function {
            inputs: arg_types,
            outputs: if ret_type == MlirType::Unit {
                vec![]
            } else {
                vec![ret_type]
            },
        };

        MlirOp::new(Self::DIALECT, "lambda").with_attributes(vec![
            ("sym_name".to_string(), MlirAttr::String(name.to_string())),
            (
                "sym_visibility".to_string(),
                MlirAttr::String("private".to_string()),
            ),
            ("extern_import".to_string(), MlirAttr::Bool(true)),
            ("function_type".to_string(), MlirAttr::Type(func_ty)),
            ("effects".to_string(), effect_attrs),
            ("param_borrows".to_string(), borrow_attrs),
        ])
    }

    /// Creates an `axiom.ret` return operation.
    pub fn ret(val: Option<MlirValue>) -> MlirOp {
        let operands = val.map(|v| vec![v]).unwrap_or_default();
        MlirOp::new(Self::DIALECT, "ret").with_operands(operands)
    }

    /// Creates an `axiom.yield` yield operation.
    pub fn yield_op(vals: Vec<MlirValue>) -> MlirOp {
        MlirOp::new(Self::DIALECT, "yield").with_operands(vals)
    }

    /// Creates an `axiom.gamma` structured conditional region.
    pub fn gamma(
        cond: MlirValue,
        res_val: MlirValue,
        res_type: MlirType,
        then_region: MlirRegion,
        else_region: MlirRegion,
    ) -> MlirOp {
        MlirOp::new(Self::DIALECT, "gamma")
            .with_operands(vec![cond])
            .with_results(vec![(res_val, res_type)])
            .with_regions(vec![then_region, else_region])
    }

    /// Creates an `axiom.theta` structured loop region.
    pub fn theta(
        inits: Vec<MlirValue>,
        results: Vec<(MlirValue, MlirType)>,
        cond_region: MlirRegion,
        step_region: MlirRegion,
    ) -> MlirOp {
        MlirOp::new(Self::DIALECT, "theta")
            .with_operands(inits)
            .with_results(results)
            .with_regions(vec![cond_region, step_region])
    }

    /// Creates an `axiom.condition` loop condition operation.
    pub fn condition(cond: MlirValue, carried: Vec<MlirValue>) -> MlirOp {
        let mut operands = vec![cond];
        operands.extend(carried);
        MlirOp::new(Self::DIALECT, "condition").with_operands(operands)
    }

    /// Creates an `axiom.call` operation.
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

    /// Creates an `axiom.dup` reference count increment.
    pub fn dup(ptr: MlirValue) -> MlirOp {
        MlirOp::new(Self::DIALECT, "dup").with_operands(vec![ptr])
    }

    /// Creates a type-annotated `axiom.dup` reference count increment.
    pub fn dup_typed(ptr: MlirValue, operand_ty: MlirType) -> MlirOp {
        MlirOp::new(Self::DIALECT, "dup")
            .with_operands(vec![ptr])
            .with_attributes(vec![("operand_type".to_string(), MlirAttr::Type(operand_ty))])
    }

    /// Creates an `axiom.drop` reference count decrement and conditional reclamation.
    pub fn drop(ptr: MlirValue) -> MlirOp {
        MlirOp::new(Self::DIALECT, "drop").with_operands(vec![ptr])
    }

    /// Creates a type-annotated `axiom.drop` reference count decrement.
    pub fn drop_typed(ptr: MlirValue, operand_ty: MlirType) -> MlirOp {
        MlirOp::new(Self::DIALECT, "drop")
            .with_operands(vec![ptr])
            .with_attributes(vec![("operand_type".to_string(), MlirAttr::Type(operand_ty))])
    }

    /// Creates an `axiom.drop_reuse` operation producing a reuse token.
    pub fn drop_reuse(ptr: MlirValue, tok_val: MlirValue) -> MlirOp {
        MlirOp::new(Self::DIALECT, "drop_reuse")
            .with_operands(vec![ptr])
            .with_results(vec![(tok_val, MlirType::AxiomTok)])
    }

    /// Creates an `axiom.reuse` operation overwriting constructor fields in-place.
    pub fn reuse(
        tok: MlirValue,
        ctor_tag: &str,
        fields: Vec<MlirValue>,
        res_val: MlirValue,
        res_type: MlirType,
    ) -> MlirOp {
        let mut operands = vec![tok];
        operands.extend(fields);
        MlirOp::new(Self::DIALECT, "reuse")
            .with_operands(operands)
            .with_results(vec![(res_val, res_type)])
            .with_attributes(vec![("ctor".to_string(), MlirAttr::String(ctor_tag.to_string()))])
    }

    /// Creates an `axiom.alloc_region` operation.
    pub fn alloc_region(res_val: MlirValue) -> MlirOp {
        MlirOp::new(Self::DIALECT, "alloc_region")
            .with_results(vec![(res_val, MlirType::AxiomRegion)])
    }

    /// Creates an `axiom.dealloc_region` operation.
    pub fn dealloc_region(reg_val: MlirValue) -> MlirOp {
        MlirOp::new(Self::DIALECT, "dealloc_region")
            .with_operands(vec![reg_val])
    }

    /// Creates an `axiom.var_mut` mutable slot allocation.
    pub fn var_mut(init_val: MlirValue, slot_val: MlirValue, elem_type: MlirType) -> MlirOp {
        let mut_type = MlirType::AxiomMut(Box::new(elem_type));
        MlirOp::new(Self::DIALECT, "var_mut")
            .with_operands(vec![init_val])
            .with_results(vec![(slot_val, mut_type)])
    }

    /// Creates an `axiom.assign_mut` in-place assignment.
    pub fn assign_mut(slot_val: MlirValue, new_val: MlirValue) -> MlirOp {
        MlirOp::new(Self::DIALECT, "assign_mut")
            .with_operands(vec![slot_val, new_val])
    }

    /// Creates an `axiom.load_mut` load from a mutable slot.
    pub fn load_mut(slot_val: MlirValue, res_val: MlirValue, elem_type: MlirType) -> MlirOp {
        MlirOp::new(Self::DIALECT, "load_mut")
            .with_operands(vec![slot_val])
            .with_results(vec![(res_val, elem_type)])
    }
}
