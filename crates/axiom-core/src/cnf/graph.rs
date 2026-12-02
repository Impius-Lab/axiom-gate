#![forbid(unsafe_code)]

use crate::ir::memory::MemoryOp;
use crate::ir::nodes::Expr;
use crate::ir::regions::{Declaration, LambdaNode};
use crate::ir::types::Type;
use std::collections::HashSet;

/// Extracts (Defs, Uses) from an AST declaration
pub fn extract_symbols(decl: &Declaration) -> (HashSet<String>, HashSet<String>) {
    let mut defs = HashSet::new();
    let mut uses = HashSet::new();
    let mut bound = Vec::new();

    match decl {
        Declaration::Func(lam) => {
            if let Some(name) = &lam.name {
                defs.insert(name.clone());
            }
            extract_lambda_uses(lam, &mut bound, &mut uses);
        }
        Declaration::TypeDef { name, ty } => {
            defs.insert(name.clone());
            extract_type_uses(ty, &mut uses);
        }
        Declaration::EffectDef { name, operations } => {
            defs.insert(name.clone());
            for (_, op_ty) in operations {
                extract_type_uses(op_ty, &mut uses);
            }
        }
        Declaration::MutualBlock { declarations } => {
            for d in declarations {
                let (d_defs, d_uses) = extract_symbols(d);
                defs.extend(d_defs);
                uses.extend(d_uses);
            }
            // Symbols defined inside the mutual block are satisfied internally
            for d in &defs {
                uses.remove(d);
            }
        }
    }

    // A function calling itself directly is recursion, not an external dependency
    for d in &defs {
        uses.remove(d);
    }

    (defs, uses)
}

fn extract_lambda_uses(
    lam: &LambdaNode,
    bound: &mut Vec<String>,
    uses: &mut HashSet<String>,
) {
    for p in &lam.params {
        extract_type_uses(&p.ty, uses);
    }
    extract_type_uses(&lam.ret_type, uses);

    let base_len = bound.len();
    for p in &lam.params {
        bound.push(p.name.clone());
    }

    for pre in &lam.preconditions {
        extract_expr_uses(pre, bound, uses);
    }

    bound.push("ret".to_string());
    for post in &lam.postconditions {
        extract_expr_uses(post, bound, uses);
    }
    bound.pop();

    extract_expr_uses(&lam.body, bound, uses);
    bound.truncate(base_len);
}

fn is_bound(bound: &[String], name: &str) -> bool {
    bound.iter().any(|b| b == name)
}

fn extract_type_uses(ty: &Type, uses: &mut HashSet<String>) {
    match ty {
        Type::Var(name) => {
            uses.insert(name.clone());
        }
        Type::Array { element, .. } => {
            extract_type_uses(element, uses);
        }
        Type::Record(fields) => {
            for (_, field_ty) in fields {
                extract_type_uses(field_ty, uses);
            }
        }
        Type::RegionRef { inner, .. } | Type::Borrow(inner) => {
            extract_type_uses(inner, uses);
        }
        Type::Func { params, ret, .. } => {
            for p in params {
                extract_type_uses(p, uses);
            }
            extract_type_uses(ret, uses);
        }
        _ => {}
    }
}

fn extract_expr_uses(expr: &Expr, bound: &mut Vec<String>, uses: &mut HashSet<String>) {
    match expr {
        Expr::Var(name) => {
            if !is_bound(bound, name) {
                uses.insert(name.clone());
            }
        }
        Expr::Call { func, args } => {
            extract_expr_uses(func, bound, uses);
            for a in args {
                extract_expr_uses(a, bound, uses);
            }
        }
        Expr::Let { name, val, body } | Expr::LetMut { name, val, body } => {
            extract_expr_uses(val, bound, uses);
            bound.push(name.clone());
            extract_expr_uses(body, bound, uses);
            bound.pop();
        }
        Expr::AssignMut { target, val, body } => {
            if !is_bound(bound, target) {
                uses.insert(target.clone());
            }
            extract_expr_uses(val, bound, uses);
            extract_expr_uses(body, bound, uses);
        }
        Expr::Memory(op) => match op {
            MemoryOp::Dup(name) | MemoryOp::Drop(name) | MemoryOp::DropReuse(name) => {
                if !is_bound(bound, name) {
                    uses.insert(name.clone());
                }
            }
            MemoryOp::Reuse { token, ctor, args } => {
                if !is_bound(bound, token) {
                    uses.insert(token.clone());
                }
                uses.insert(ctor.clone());
                for a in args {
                    extract_expr_uses(a, bound, uses);
                }
            }
            MemoryOp::RegionScope { body, .. } => {
                extract_expr_uses(body, bound, uses);
            }
            MemoryOp::RegionAlloc { ctor, args, .. } => {
                uses.insert(ctor.clone());
                for a in args {
                    extract_expr_uses(a, bound, uses);
                }
            }
        }
        Expr::Binary { lhs, rhs, .. } => {
            extract_expr_uses(lhs, bound, uses);
            extract_expr_uses(rhs, bound, uses);
        }
        Expr::Unary { expr, .. } | Expr::Return(expr) => {
            extract_expr_uses(expr, bound, uses);
        }
        Expr::Gamma(g) => {
            extract_expr_uses(&g.condition, bound, uses);
            extract_expr_uses(&g.then_branch, bound, uses);
            extract_expr_uses(&g.else_branch, bound, uses);
        }
        Expr::Theta(t) => {
            for v in &t.initial_values {
                extract_expr_uses(v, bound, uses);
            }
            for s in &t.initial_states {
                extract_expr_uses(s, bound, uses);
            }
            extract_expr_uses(&t.predicate, bound, uses);
            extract_expr_uses(&t.step_body, bound, uses);
        }
        Expr::Lambda(lam) => {
            extract_lambda_uses(lam, bound, uses);
        }
        Expr::Block(exprs) => {
            for e in exprs {
                extract_expr_uses(e, bound, uses);
            }
        }
        Expr::RecordConstruct { ctor, fields } => {
            uses.insert(ctor.clone());
            for (_, f_expr) in fields {
                extract_expr_uses(f_expr, bound, uses);
            }
        }
        Expr::FieldAccess { target, .. } => {
            extract_expr_uses(target, bound, uses);
        }
        Expr::DialectOp { args, .. } => {
            for a in args {
                extract_expr_uses(a, bound, uses);
            }
        }
        Expr::Const(_) => {}
    }
}
