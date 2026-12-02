#![forbid(unsafe_code)]

//! Alpha-normalized canonical serialization for AXIOM Core IR declarations.
//! Guarantees identical BLAKE3 digests across all alpha-equivalent AST variants
//! without requiring circular dependencies on `axiom-codec`.

use crate::ir::memory::MemoryOp;
use crate::ir::nodes::{BinaryOp, Expr, Literal, UnaryOp};
use crate::ir::regions::{Declaration, LambdaNode};
use crate::ir::types::{PrimitiveType, Type};

/// Encodes an IR declaration into a canonical, alpha-normalized binary byte stream.
pub fn encode_decl_canonical(decl: &Declaration, buf: &mut Vec<u8>) {
    match decl {
        Declaration::Func(lam) => {
            buf.push(0x01); // Func tag
            encode_lambda_canonical(lam, buf);
        }
        Declaration::TypeDef { name, ty } => {
            buf.push(0x02); // TypeDef tag
            encode_string(name, buf);
            encode_type(ty, buf);
        }
        Declaration::EffectDef { name, operations } => {
            buf.push(0x03); // EffectDef tag
            encode_string(name, buf);
            buf.extend_from_slice(&(operations.len() as u32).to_le_bytes());
            for (op_name, op_ty) in operations {
                encode_string(op_name, buf);
                encode_type(op_ty, buf);
            }
        }
        Declaration::MutualBlock { declarations } => {
            buf.push(0x04); // MutualBlock tag
            // Recursively encode and sort inner declarations canonically
            let mut inner_encoded: Vec<Vec<u8>> = declarations
                .iter()
                .map(|d| {
                    let mut b = Vec::new();
                    encode_decl_canonical(d, &mut b);
                    b
                })
                .collect();
            inner_encoded.sort();
            buf.extend_from_slice(&(inner_encoded.len() as u32).to_le_bytes());
            for inner in inner_encoded {
                buf.extend_from_slice(&inner);
            }
        }
    }
}

fn encode_lambda_canonical(lam: &LambdaNode, buf: &mut Vec<u8>) {
    let mut env: Vec<String> = Vec::with_capacity(lam.params.len() + 16);
    encode_lambda_with_env(lam, &mut env, buf);
}

fn encode_lambda_with_env(lam: &LambdaNode, env: &mut Vec<String>, buf: &mut Vec<u8>) {
    // Function name (if present)
    if let Some(name) = &lam.name {
        buf.push(0x01);
        encode_string(name, buf);
    } else {
        buf.push(0x00);
    }

    // Parameters: strip variable names, preserve count, types, and borrows
    buf.extend_from_slice(&(lam.params.len() as u32).to_le_bytes());
    let base_env_len = env.len();
    for param in &lam.params {
        buf.push(if param.is_borrow { 0x01 } else { 0x00 });
        encode_type(&param.ty, buf);
        // Push param into env stack (index 0 is outermost)
        env.push(param.name.clone());
    }

    // Return type & effects
    encode_type(&lam.ret_type, buf);
    buf.extend_from_slice(&(lam.effects.len() as u32).to_le_bytes());
    for eff in &lam.effects {
        encode_string(eff, buf);
    }

    // Preconditions
    buf.extend_from_slice(&(lam.preconditions.len() as u32).to_le_bytes());
    for pre in &lam.preconditions {
        encode_expr_canonical(pre, env, buf);
    }

    // Postconditions
    buf.extend_from_slice(&(lam.postconditions.len() as u32).to_le_bytes());
    for post in &lam.postconditions {
        encode_expr_canonical(post, env, buf);
    }

    // Body
    encode_expr_canonical(&lam.body, env, buf);
    env.truncate(base_env_len);
}

fn encode_expr_canonical(expr: &Expr, env: &mut Vec<String>, buf: &mut Vec<u8>) {
    match expr {
        Expr::Var(name) => {
            // Check if variable is bound in env (de Bruijn lookup from innermost)
            if let Some(pos) = env.iter().rev().position(|n| n == name) {
                buf.push(0x10); // Bound Var
                buf.extend_from_slice(&(pos as u32).to_le_bytes());
            } else {
                buf.push(0x11); // Free Var (global symbol / external function)
                encode_string(name, buf);
            }
        }
        Expr::Const(lit) => {
            buf.push(0x12);
            encode_literal(lit, buf);
        }
        Expr::Let { name, val, body } => {
            buf.push(0x20); // Let (binding name omitted for alpha-equivalence)
            encode_expr_canonical(val, env, buf);
            env.push(name.clone());
            encode_expr_canonical(body, env, buf);
            env.pop();
        }
        Expr::LetMut { name, val, body } => {
            buf.push(0x21); // LetMut
            encode_expr_canonical(val, env, buf);
            env.push(name.clone());
            encode_expr_canonical(body, env, buf);
            env.pop();
        }
        Expr::AssignMut { target, val, body } => {
            buf.push(0x22);
            if let Some(pos) = env.iter().rev().position(|n| n == target) {
                buf.push(0x01);
                buf.extend_from_slice(&(pos as u32).to_le_bytes());
            } else {
                buf.push(0x00);
                encode_string(target, buf);
            }
            encode_expr_canonical(val, env, buf);
            encode_expr_canonical(body, env, buf);
        }
        Expr::Binary { op, lhs, rhs } => {
            buf.push(0x30);
            encode_binary_op(op, buf);
            encode_expr_canonical(lhs, env, buf);
            encode_expr_canonical(rhs, env, buf);
        }
        Expr::Unary { op, expr } => {
            buf.push(0x31);
            encode_unary_op(op, buf);
            encode_expr_canonical(expr, env, buf);
        }
        Expr::Call { func, args } => {
            buf.push(0x32);
            encode_expr_canonical(func, env, buf);
            buf.extend_from_slice(&(args.len() as u32).to_le_bytes());
            for arg in args {
                encode_expr_canonical(arg, env, buf);
            }
        }
        Expr::Gamma(g) => {
            buf.push(0x40);
            encode_expr_canonical(&g.condition, env, buf);
            encode_expr_canonical(&g.then_branch, env, buf);
            encode_expr_canonical(&g.else_branch, env, buf);
        }
        Expr::Theta(t) => {
            buf.push(0x41);
            buf.extend_from_slice(&(t.initial_values.len() as u32).to_le_bytes());
            for v in &t.initial_values {
                encode_expr_canonical(v, env, buf);
            }
            buf.extend_from_slice(&(t.initial_states.len() as u32).to_le_bytes());
            for s in &t.initial_states {
                encode_expr_canonical(s, env, buf);
            }
            encode_expr_canonical(&t.predicate, env, buf);
            encode_expr_canonical(&t.step_body, env, buf);
        }
        Expr::Lambda(lam) => {
            buf.push(0x42);
            encode_lambda_with_env(lam, env, buf);
        }
        Expr::Block(exprs) => {
            buf.push(0x50);
            buf.extend_from_slice(&(exprs.len() as u32).to_le_bytes());
            for e in exprs {
                encode_expr_canonical(e, env, buf);
            }
        }
        Expr::Return(expr) => {
            buf.push(0x51);
            encode_expr_canonical(expr, env, buf);
        }
        Expr::RecordConstruct { ctor, fields } => {
            buf.push(0x60);
            encode_string(ctor, buf);
            buf.extend_from_slice(&(fields.len() as u32).to_le_bytes());
            for (fname, fexpr) in fields {
                encode_string(fname, buf);
                encode_expr_canonical(fexpr, env, buf);
            }
        }
        Expr::FieldAccess { target, field } => {
            buf.push(0x61);
            encode_expr_canonical(target, env, buf);
            encode_string(field, buf);
        }
        Expr::DialectOp {
            dialect,
            op,
            args,
            attrs,
        } => {
            buf.push(0x70);
            encode_string(dialect, buf);
            encode_string(op, buf);
            buf.extend_from_slice(&(args.len() as u32).to_le_bytes());
            for a in args {
                encode_expr_canonical(a, env, buf);
            }
            buf.extend_from_slice(&(attrs.len() as u32).to_le_bytes());
            for (k, v) in attrs {
                encode_string(k, buf);
                encode_string(v, buf);
            }
        }
        Expr::Memory(op) => {
            buf.push(0x80);
            match op {
                MemoryOp::Dup(n) => {
                    buf.push(0x01);
                    encode_var_or_string(n, env, buf);
                }
                MemoryOp::Drop(n) => {
                    buf.push(0x02);
                    encode_var_or_string(n, env, buf);
                }
                MemoryOp::DropReuse(n) => {
                    buf.push(0x03);
                    encode_var_or_string(n, env, buf);
                }
                MemoryOp::Reuse { token, ctor, args } => {
                    buf.push(0x04);
                    encode_var_or_string(token, env, buf);
                    encode_string(ctor, buf);
                    buf.extend_from_slice(&(args.len() as u32).to_le_bytes());
                    for a in args {
                        encode_expr_canonical(a, env, buf);
                    }
                }
                MemoryOp::RegionScope { region, body } => {
                    buf.push(0x05);
                    encode_string(region, buf);
                    encode_expr_canonical(body, env, buf);
                }
                MemoryOp::RegionAlloc {
                    region,
                    ctor,
                    args,
                } => {
                    buf.push(0x06);
                    encode_string(region, buf);
                    encode_string(ctor, buf);
                    buf.extend_from_slice(&(args.len() as u32).to_le_bytes());
                    for a in args {
                        encode_expr_canonical(a, env, buf);
                    }
                }
            }
        }
    }
}

fn encode_var_or_string(name: &str, env: &[String], buf: &mut Vec<u8>) {
    if let Some(pos) = env.iter().rev().position(|n| n == name) {
        buf.push(0x01);
        buf.extend_from_slice(&(pos as u32).to_le_bytes());
    } else {
        buf.push(0x00);
        encode_string(name, buf);
    }
}

fn encode_binary_op(op: &BinaryOp, buf: &mut Vec<u8>) {
    buf.push(match op {
        BinaryOp::Add => 0x01,
        BinaryOp::Sub => 0x02,
        BinaryOp::Mul => 0x03,
        BinaryOp::Div => 0x04,
        BinaryOp::Mod => 0x05,
        BinaryOp::Eq => 0x06,
        BinaryOp::Neq => 0x07,
        BinaryOp::Lt => 0x08,
        BinaryOp::Le => 0x09,
        BinaryOp::Gt => 0x0A,
        BinaryOp::Ge => 0x0B,
        BinaryOp::And => 0x0C,
        BinaryOp::Or => 0x0D,
        BinaryOp::BitAnd => 0x0E,
        BinaryOp::BitOr => 0x0F,
        BinaryOp::BitXor => 0x10,
    });
}

fn encode_unary_op(op: &UnaryOp, buf: &mut Vec<u8>) {
    buf.push(match op {
        UnaryOp::Neg => 0x01,
        UnaryOp::Not => 0x02,
        UnaryOp::BitNot => 0x03,
    });
}

fn encode_literal(lit: &Literal, buf: &mut Vec<u8>) {
    match lit {
        Literal::U64(v) => {
            buf.push(0x01);
            buf.extend_from_slice(&v.to_le_bytes());
        }
        Literal::I64(v) => {
            buf.push(0x02);
            buf.extend_from_slice(&v.to_le_bytes());
        }
        Literal::F64Bits(v) => {
            buf.push(0x03);
            buf.extend_from_slice(&v.to_le_bytes());
        }
        Literal::Bool(b) => {
            buf.push(0x04);
            buf.push(if *b { 0x01 } else { 0x00 });
        }
        Literal::Unit => buf.push(0x05),
        Literal::String(s) => {
            buf.push(0x06);
            encode_string(s, buf);
        }
    }
}

fn encode_type(ty: &Type, buf: &mut Vec<u8>) {
    match ty {
        Type::Primitive(p) => {
            buf.push(0x01);
            encode_primitive_type(p, buf);
        }
        Type::Var(name) => {
            buf.push(0x02);
            encode_string(name, buf);
        }
        Type::Array { element, size } => {
            buf.push(0x03);
            encode_type(element, buf);
            buf.extend_from_slice(&(*size as u64).to_le_bytes());
        }
        Type::Record(fields) => {
            buf.push(0x04);
            buf.extend_from_slice(&(fields.len() as u32).to_le_bytes());
            for (fname, fty) in fields {
                encode_string(fname, buf);
                encode_type(fty, buf);
            }
        }
        Type::Borrow(inner) => {
            buf.push(0x05);
            encode_type(inner, buf);
        }
        Type::RegionRef { region, inner } => {
            buf.push(0x06);
            encode_string(region, buf);
            encode_type(inner, buf);
        }
        Type::Func { params, ret, effects } => {
            buf.push(0x07);
            buf.extend_from_slice(&(params.len() as u32).to_le_bytes());
            for p in params {
                encode_type(p, buf);
            }
            encode_type(ret, buf);
            buf.extend_from_slice(&(effects.len() as u32).to_le_bytes());
            for eff in effects {
                encode_string(eff, buf);
            }
        }
        Type::Tensor { element, dims } => {
            buf.push(0x08);
            encode_primitive_type(element, buf);
            buf.extend_from_slice(&(dims.len() as u32).to_le_bytes());
            for d in dims {
                buf.extend_from_slice(&(*d as u64).to_le_bytes());
            }
        }
        Type::Capability(cap) => {
            buf.push(0x09);
            encode_string(cap, buf);
        }
        Type::LinearState(state) => {
            buf.push(0x0A);
            encode_string(state, buf);
        }
        Type::Refined {
            base,
            var,
            predicate,
        } => {
            buf.push(0x0B);
            encode_primitive_type(base, buf);
            encode_string(var, buf);
            encode_string(predicate, buf);
        }
    }
}

fn encode_primitive_type(p: &PrimitiveType, buf: &mut Vec<u8>) {
    buf.push(match p {
        PrimitiveType::U8 => 0x01,
        PrimitiveType::U16 => 0x02,
        PrimitiveType::U32 => 0x03,
        PrimitiveType::U64 => 0x04,
        PrimitiveType::I8 => 0x05,
        PrimitiveType::I16 => 0x06,
        PrimitiveType::I32 => 0x07,
        PrimitiveType::I64 => 0x08,
        PrimitiveType::F32 => 0x09,
        PrimitiveType::F64 => 0x0A,
        PrimitiveType::Bool => 0x0B,
        PrimitiveType::Unit => 0x0C,
    });
}

fn encode_string(s: &str, buf: &mut Vec<u8>) {
    buf.extend_from_slice(&(s.len() as u32).to_le_bytes());
    buf.extend_from_slice(s.as_bytes());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cnf::compute_decl_hash;
    use crate::ir::types::Param;

    #[test]
    fn test_alpha_equivalence_hash_identity() {
        // Function 1: fn f(x: u64) = let a = x + 1; a * 2
        let f1 = Declaration::Func(LambdaNode {
            name: Some("calc".into()),
            params: vec![Param {
                name: "x".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            }],
            ret_type: Type::Primitive(PrimitiveType::U64),
            effects: vec![],
            preconditions: vec![],
            postconditions: vec![],
            body: Box::new(Expr::Let {
                name: "a".into(),
                val: Box::new(Expr::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(Expr::Var("x".into())),
                    rhs: Box::new(Expr::Const(Literal::U64(1))),
                }),
                body: Box::new(Expr::Binary {
                    op: BinaryOp::Mul,
                    lhs: Box::new(Expr::Var("a".into())),
                    rhs: Box::new(Expr::Const(Literal::U64(2))),
                }),
            }),
        });

        // Function 2: fn f(y: u64) = let b = y + 1; b * 2
        // Identical semantics, different parameter and let-bound variable names
        let f2 = Declaration::Func(LambdaNode {
            name: Some("calc".into()),
            params: vec![Param {
                name: "y".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            }],
            ret_type: Type::Primitive(PrimitiveType::U64),
            effects: vec![],
            preconditions: vec![],
            postconditions: vec![],
            body: Box::new(Expr::Let {
                name: "b".into(),
                val: Box::new(Expr::Binary {
                    op: BinaryOp::Add,
                    lhs: Box::new(Expr::Var("y".into())),
                    rhs: Box::new(Expr::Const(Literal::U64(1))),
                }),
                body: Box::new(Expr::Binary {
                    op: BinaryOp::Mul,
                    lhs: Box::new(Expr::Var("b".into())),
                    rhs: Box::new(Expr::Const(Literal::U64(2))),
                }),
            }),
        });

        let hash1 = compute_decl_hash(&f1);
        let hash2 = compute_decl_hash(&f2);
        assert_eq!(
            hash1, hash2,
            "Alpha-equivalent functions must yield identical BLAKE3 declaration hashes"
        );
    }
}
