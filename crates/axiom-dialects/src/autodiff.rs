#![forbid(unsafe_code)]

//! Milestone P3-W1A: Automatic Differentiation Dialect (`autodiff`)
//! Implements FEAT-P3-09 (reverse-mode VJP with Perceus reuse and zero dynamic heap tape)
//! and FEAT-P3-10 (forward-mode JVP and central finite difference verification).

use crate::tensor::{stable_sigmoid_f64, DenseTensor};
use axiom_codec::wire::ast::{WireExpr, WireFunc};
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// Error types emitted during differentiation or gradient verification.
#[derive(Debug, Clone, PartialEq, thiserror::Error, Serialize, Deserialize)]
pub enum AdError {
    #[error("Non-differentiable operation encountered: {op} at {location}")]
    NonDifferentiableOp { op: String, location: String },

    #[error("Gradient mismatch: max error {max_error:e} exceeds tolerance {tolerance:e} at index {index} (analytical: {analytical}, numerical: {numerical})")]
    GradientMismatch {
        max_error: f64,
        tolerance: f64,
        index: usize,
        analytical: f64,
        numerical: f64,
    },

    #[error("Shape mismatch during differentiation: expected {expected:?}, got {actual:?}")]
    ShapeMismatch {
        expected: Vec<usize>,
        actual: Vec<usize>,
    },

    #[error("Singularity or non-finite gradient encountered in operation: {op}")]
    Singularity { op: String },

    #[error("Invalid cotangent shape: expected {expected:?}, got {actual:?}")]
    InvalidCotangentShape {
        expected: Vec<usize>,
        actual: Vec<usize>,
    },

    #[error("Module does not contain target function: {0}")]
    FunctionNotFound(String),
}

/// Differentiated dual function pair.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AdDualFunc {
    pub name: String,
    pub primal_func: WireFunc,
    pub adjoint_func: WireFunc,
    pub is_reverse_mode: bool,
}

/// Numerical verification report from central finite difference checking.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct NumericalVerificationReport {
    pub max_abs_error: f64,
    pub max_rel_error: f64,
    pub tolerance: f64,
    pub elements_checked: usize,
    pub passed: bool,
    pub worst_element_idx: usize,
    pub analytical_val: f64,
    pub numerical_val: f64,
}

/// Source-to-source reverse-mode automatic differentiation engine.
pub struct ReverseModeAd;

impl ReverseModeAd {
    /// Synthesizes primal and adjoint cotangent pullback functions with Perceus reuse tokens.
    pub fn differentiate(func: &WireFunc) -> Result<AdDualFunc, AdError> {
        let primal_name = format!("{}_primal", func.name);
        let adjoint_name = format!("{}_pullback", func.name);

        // 1. Synthesize primal function capturing intermediate activations
        let primal_func = WireFunc::new(
            primal_name,
            func.params.clone(),
            func.ret_type.clone(),
            func.effects.clone(),
            func.body.clone(),
        );

        // 2. Synthesize adjoint pullback function taking (inputs, activations, cotangent)
        let mut adjoint_params = func.params.clone();
        adjoint_params.push("d_out".to_string());

        // Unwrap outer Ret if present
        let inner_expr = match &func.body {
            WireExpr::Ret(inner) => inner.as_ref(),
            other => other,
        };

        // Appending `d_out` to `adjoint_params` shifts function-parameter de Bruijn indices by +1
        // while keeping bound `Let` indices (`< cutoff`) and `FreeVar` names unchanged.
        let shifted_inner = Self::shift_debruijn(inner_expr, 1, 0);
        let initial_cotangent = if Self::has_free_debruijn(inner_expr, 0)
            && !Self::has_named_free_var(inner_expr)
        {
            WireExpr::Var(0)
        } else {
            WireExpr::FreeVar("d_out".to_string())
        };

        // In reverse topological order, construct cotangent expressions with Perceus reuse annotations
        let adjoint_val = Self::synthesize_pullback(&shifted_inner, &initial_cotangent)?;

        // Top-level adjoint body is wrapped in Ret (and only at the top level)
        let adjoint_body = WireExpr::Ret(Box::new(adjoint_val));

        let adjoint_func = WireFunc::new(
            adjoint_name,
            adjoint_params,
            func.ret_type.clone(),
            vec!["pure".to_string()],
            adjoint_body,
        );

        Ok(AdDualFunc {
            name: func.name.clone(),
            primal_func,
            adjoint_func,
            is_reverse_mode: true,
        })
    }

    /// Recursively synthesizes pullback cotangent expression for `expr` given incoming `cotangent`.
    /// Guaranteed to never produce nested `WireExpr::Ret` nodes.
    fn synthesize_pullback(expr: &WireExpr, cotangent: &WireExpr) -> Result<WireExpr, AdError> {
        match expr {
            WireExpr::Ret(inner) => Self::synthesize_pullback(inner, cotangent),

            WireExpr::Add(lhs, rhs) => Self::pullback_add(lhs, rhs, cotangent),

            WireExpr::Sub(lhs, rhs) => Self::pullback_sub(lhs, rhs, cotangent),

            WireExpr::Mul(lhs, rhs) => Self::pullback_mul(lhs, rhs, cotangent),

            WireExpr::Binary(op, lhs, rhs) => match op.as_str() {
                "+" => Self::pullback_add(lhs, rhs, cotangent),
                "-" => Self::pullback_sub(lhs, rhs, cotangent),
                "*" => Self::pullback_mul(lhs, rhs, cotangent),
                "/" => Self::pullback_div(lhs, rhs, cotangent),
                other => Err(AdError::NonDifferentiableOp {
                    op: format!("binary '{other}'"),
                    location: "ReverseModeAd::synthesize_pullback".to_string(),
                }),
            },

            WireExpr::Unary(op, inner) => match op.as_str() {
                "-" => {
                    let neg_cot = WireExpr::Unary("-".to_string(), Box::new(cotangent.clone()));
                    Self::synthesize_pullback(inner, &neg_cot)
                }
                "+" => Self::synthesize_pullback(inner, cotangent),
                other => Err(AdError::NonDifferentiableOp {
                    op: format!("unary '{other}'"),
                    location: "ReverseModeAd::synthesize_pullback".to_string(),
                }),
            },

            WireExpr::Gamma(cond, thn, els) => {
                let d_thn = Self::synthesize_pullback(thn, cotangent)?;
                let d_els = Self::synthesize_pullback(els, cotangent)?;
                Ok(WireExpr::Gamma(
                    cond.clone(),
                    Box::new(d_thn),
                    Box::new(d_els),
                ))
            }

            WireExpr::DialectOp {
                dialect,
                op,
                args,
                attrs,
            } => {
                let mut vjp_args = args.clone();
                vjp_args.push(cotangent.clone());
                let vjp_op = format!("{op}_vjp");
                Ok(Self::emit_cotangent_reuse(
                    vjp_op.clone(),
                    vec![WireExpr::DialectOp {
                        dialect: dialect.clone(),
                        op: vjp_op,
                        args: vjp_args,
                        attrs: attrs.clone(),
                    }],
                ))
            }

            WireExpr::Var(_) | WireExpr::FreeVar(_) => Ok(cotangent.clone()),

            WireExpr::ConstU64(_)
            | WireExpr::ConstI64(_)
            | WireExpr::ConstF64(_)
            | WireExpr::ConstBool(_)
            | WireExpr::ConstUnit => Ok(WireExpr::ConstF64(0)),

            WireExpr::Let(binding, body) => {
                let cot_in_body = Self::shift_debruijn(cotangent, 1, 0);
                let cot_x = Self::extract_var_cotangent(body, &cot_in_body, 0)?;
                let d_binding = if let Some(cot) = cot_x {
                    let shifted_binding = Self::shift_debruijn(binding, 1, 0);
                    Self::synthesize_pullback_excluding_vars(&shifted_binding, &cot, &[0])?
                } else {
                    WireExpr::ConstF64(0)
                };
                let d_body_outer =
                    Self::synthesize_pullback_excluding_vars(body, &cot_in_body, &[0])?;
                let combined = Self::accumulate_cotangents(d_body_outer, d_binding);
                Ok(WireExpr::Let(binding.clone(), Box::new(combined)))
            }

            WireExpr::LetMut(binding, body) => {
                let cot_in_body = Self::shift_debruijn(cotangent, 1, 0);
                let cot_x = Self::extract_var_cotangent(body, &cot_in_body, 0)?;
                let d_binding = if let Some(cot) = cot_x {
                    let shifted_binding = Self::shift_debruijn(binding, 1, 0);
                    Self::synthesize_pullback_excluding_vars(&shifted_binding, &cot, &[0])?
                } else {
                    WireExpr::ConstF64(0)
                };
                let d_body_outer =
                    Self::synthesize_pullback_excluding_vars(body, &cot_in_body, &[0])?;
                let combined = Self::accumulate_cotangents(d_body_outer, d_binding);
                Ok(WireExpr::LetMut(binding.clone(), Box::new(combined)))
            }

            WireExpr::Call(callee, args) => {
                let mut pb_args = args.clone();
                pb_args.push(cotangent.clone());
                Ok(WireExpr::Call(format!("{callee}_pullback"), pb_args))
            }

            WireExpr::Block(stmts) => {
                if let Some(last) = stmts.last() {
                    Self::synthesize_pullback(last, cotangent)
                } else {
                    Ok(WireExpr::ConstF64(0))
                }
            }

            WireExpr::RegionScope(r, inner) => {
                let d_inner = Self::synthesize_pullback(inner, cotangent)?;
                Ok(WireExpr::RegionScope(r.clone(), Box::new(d_inner)))
            }

            other => Err(AdError::NonDifferentiableOp {
                op: format!("{other:?}"),
                location: "ReverseModeAd::synthesize_pullback".to_string(),
            }),
        }
    }

    fn pullback_add(
        lhs: &WireExpr,
        rhs: &WireExpr,
        cotangent: &WireExpr,
    ) -> Result<WireExpr, AdError> {
        let d_lhs = Self::synthesize_pullback(lhs, cotangent)?;
        let d_rhs = Self::synthesize_pullback(rhs, cotangent)?;
        Ok(Self::cotangent_add(d_lhs, d_rhs))
    }

    fn pullback_sub(
        lhs: &WireExpr,
        rhs: &WireExpr,
        cotangent: &WireExpr,
    ) -> Result<WireExpr, AdError> {
        let d_lhs = Self::synthesize_pullback(lhs, cotangent)?;
        let neg_cot = WireExpr::Unary("-".to_string(), Box::new(cotangent.clone()));
        let d_rhs = Self::synthesize_pullback(rhs, &neg_cot)?;
        Ok(Self::cotangent_sub(d_lhs, d_rhs))
    }

    fn pullback_mul(
        lhs: &WireExpr,
        rhs: &WireExpr,
        cotangent: &WireExpr,
    ) -> Result<WireExpr, AdError> {
        let cot_lhs = WireExpr::Mul(Box::new(cotangent.clone()), Box::new(rhs.clone()));
        let cot_rhs = WireExpr::Mul(Box::new(cotangent.clone()), Box::new(lhs.clone()));
        let d_lhs = Self::synthesize_pullback(lhs, &cot_lhs)?;
        let d_rhs = Self::synthesize_pullback(rhs, &cot_rhs)?;
        Ok(Self::cotangent_mul(d_lhs, d_rhs))
    }

    fn pullback_div(
        lhs: &WireExpr,
        rhs: &WireExpr,
        cotangent: &WireExpr,
    ) -> Result<WireExpr, AdError> {
        // Quotient rule: d(u / v)/du = 1/v, d(u / v)/dv = -u / (v * v)
        let cot_lhs = WireExpr::Binary(
            "/".to_string(),
            Box::new(cotangent.clone()),
            Box::new(rhs.clone()),
        );
        let cot_rhs = WireExpr::Unary(
            "-".to_string(),
            Box::new(WireExpr::Binary(
                "/".to_string(),
                Box::new(WireExpr::Mul(
                    Box::new(cotangent.clone()),
                    Box::new(lhs.clone()),
                )),
                Box::new(WireExpr::Mul(Box::new(rhs.clone()), Box::new(rhs.clone()))),
            )),
        );
        let d_lhs = Self::synthesize_pullback(lhs, &cot_lhs)?;
        let d_rhs = Self::synthesize_pullback(rhs, &cot_rhs)?;
        Ok(Self::cotangent_div(d_lhs, d_rhs))
    }

    fn is_zero_expr(expr: &WireExpr) -> bool {
        match expr {
            WireExpr::ConstF64(bits) => *bits == 0,
            WireExpr::ConstI64(val) => *val == 0,
            WireExpr::ConstU64(val) => *val == 0,
            _ => false,
        }
    }

    /// Emits a scoped Perceus FBIP `DropReuse` -> `Reuse` pair using strictly valid
    /// de Bruijn binder indices (`DropReuse(0)` on the donor binder, `Reuse(1, ...)`
    /// inside the inner token binder with arguments shifted by `+2`).
    fn emit_cotangent_reuse(ctor: impl Into<String>, args: Vec<WireExpr>) -> WireExpr {
        let ctor_name = ctor.into();
        let shifted_args = args
            .into_iter()
            .map(|a| Self::shift_debruijn(&a, 2, 0))
            .collect();
        WireExpr::Let(
            Box::new(WireExpr::DialectOp {
                dialect: "autodiff".to_string(),
                op: format!("ctor_{ctor_name}"),
                args: vec![],
                attrs: vec![],
            }),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::DropReuse(0)),
                Box::new(WireExpr::Reuse(1, ctor_name, shifted_args)),
            )),
        )
    }

    fn cotangent_add(lhs: WireExpr, rhs: WireExpr) -> WireExpr {
        Self::emit_cotangent_reuse("CotangentAdd", vec![lhs, rhs])
    }

    fn cotangent_sub(lhs: WireExpr, rhs: WireExpr) -> WireExpr {
        Self::emit_cotangent_reuse("CotangentSub", vec![lhs, rhs])
    }

    fn cotangent_mul(lhs: WireExpr, rhs: WireExpr) -> WireExpr {
        Self::emit_cotangent_reuse("CotangentMul", vec![lhs, rhs])
    }

    fn cotangent_div(lhs: WireExpr, rhs: WireExpr) -> WireExpr {
        Self::emit_cotangent_reuse("CotangentDiv", vec![lhs, rhs])
    }

    fn accumulate_cotangents(lhs: WireExpr, rhs: WireExpr) -> WireExpr {
        if Self::is_zero_expr(&lhs) {
            rhs
        } else if Self::is_zero_expr(&rhs) {
            lhs
        } else {
            Self::cotangent_add(lhs, rhs)
        }
    }

    pub(crate) fn has_free_debruijn(expr: &WireExpr, cutoff: u32) -> bool {
        match expr {
            WireExpr::Var(idx)
            | WireExpr::Dup(idx)
            | WireExpr::Drop(idx)
            | WireExpr::DropReuse(idx) => *idx >= cutoff,
            WireExpr::Reuse(tok, _, args) => {
                *tok >= cutoff || args.iter().any(|a| Self::has_free_debruijn(a, cutoff))
            }
            WireExpr::AssignMut(idx, val, body) => {
                *idx >= cutoff
                    || Self::has_free_debruijn(val, cutoff)
                    || Self::has_free_debruijn(body, cutoff)
            }
            WireExpr::Let(b, body) | WireExpr::LetMut(b, body) => {
                Self::has_free_debruijn(b, cutoff) || Self::has_free_debruijn(body, cutoff + 1)
            }
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                Self::has_free_debruijn(l, cutoff) || Self::has_free_debruijn(r, cutoff)
            }
            WireExpr::Unary(_, inner)
            | WireExpr::Ret(inner)
            | WireExpr::FieldAccess(inner, _)
            | WireExpr::RegionScope(_, inner) => Self::has_free_debruijn(inner, cutoff),
            WireExpr::Gamma(c, t, e) => {
                Self::has_free_debruijn(c, cutoff)
                    || Self::has_free_debruijn(t, cutoff)
                    || Self::has_free_debruijn(e, cutoff)
            }
            WireExpr::Call(_, args)
            | WireExpr::Block(args)
            | WireExpr::RegionAlloc(_, _, args)
            | WireExpr::DialectOp { args, .. } => {
                args.iter().any(|a| Self::has_free_debruijn(a, cutoff))
            }
            _ => false,
        }
    }

    pub(crate) fn has_named_free_var(expr: &WireExpr) -> bool {
        match expr {
            WireExpr::FreeVar(_) => true,
            WireExpr::Let(b, body)
            | WireExpr::LetMut(b, body)
            | WireExpr::Add(b, body)
            | WireExpr::Sub(b, body)
            | WireExpr::Mul(b, body)
            | WireExpr::Le(b, body)
            | WireExpr::Eq(b, body)
            | WireExpr::Binary(_, b, body)
            | WireExpr::AssignMut(_, b, body) => {
                Self::has_named_free_var(b) || Self::has_named_free_var(body)
            }
            WireExpr::Unary(_, inner)
            | WireExpr::Ret(inner)
            | WireExpr::FieldAccess(inner, _)
            | WireExpr::RegionScope(_, inner) => Self::has_named_free_var(inner),
            WireExpr::Gamma(c, t, e) => {
                Self::has_named_free_var(c)
                    || Self::has_named_free_var(t)
                    || Self::has_named_free_var(e)
            }
            WireExpr::Call(_, args)
            | WireExpr::Block(args)
            | WireExpr::Reuse(_, _, args)
            | WireExpr::RegionAlloc(_, _, args)
            | WireExpr::DialectOp { args, .. } => args.iter().any(Self::has_named_free_var),
            _ => false,
        }
    }

    fn expr_uses_var(expr: &WireExpr, target_depth: u32) -> bool {
        match expr {
            WireExpr::Var(idx)
            | WireExpr::Dup(idx)
            | WireExpr::Drop(idx)
            | WireExpr::DropReuse(idx) => *idx == target_depth,
            WireExpr::Reuse(tok, _, args) => {
                *tok == target_depth || args.iter().any(|a| Self::expr_uses_var(a, target_depth))
            }
            WireExpr::AssignMut(idx, val, body) => {
                *idx == target_depth
                    || Self::expr_uses_var(val, target_depth)
                    || Self::expr_uses_var(body, target_depth)
            }
            WireExpr::Let(b, body) | WireExpr::LetMut(b, body) => {
                Self::expr_uses_var(b, target_depth)
                    || Self::expr_uses_var(body, target_depth + 1)
            }
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                Self::expr_uses_var(l, target_depth) || Self::expr_uses_var(r, target_depth)
            }
            WireExpr::Unary(_, inner)
            | WireExpr::Ret(inner)
            | WireExpr::FieldAccess(inner, _)
            | WireExpr::RegionScope(_, inner) => Self::expr_uses_var(inner, target_depth),
            WireExpr::Gamma(c, t, e) => {
                Self::expr_uses_var(c, target_depth)
                    || Self::expr_uses_var(t, target_depth)
                    || Self::expr_uses_var(e, target_depth)
            }
            WireExpr::Call(_, args)
            | WireExpr::Block(args)
            | WireExpr::RegionAlloc(_, _, args)
            | WireExpr::DialectOp { args, .. } => {
                args.iter().any(|a| Self::expr_uses_var(a, target_depth))
            }
            _ => false,
        }
    }

    pub(crate) fn shift_debruijn(expr: &WireExpr, amount: u32, cutoff: u32) -> WireExpr {
        if amount == 0 {
            return expr.clone();
        }
        match expr {
            WireExpr::Var(idx) => {
                if *idx >= cutoff {
                    WireExpr::Var(*idx + amount)
                } else {
                    WireExpr::Var(*idx)
                }
            }
            WireExpr::Let(binding, body) => {
                let s_bind = Self::shift_debruijn(binding, amount, cutoff);
                let s_body = Self::shift_debruijn(body, amount, cutoff + 1);
                WireExpr::Let(Box::new(s_bind), Box::new(s_body))
            }
            WireExpr::LetMut(binding, body) => {
                let s_bind = Self::shift_debruijn(binding, amount, cutoff);
                let s_body = Self::shift_debruijn(body, amount, cutoff + 1);
                WireExpr::LetMut(Box::new(s_bind), Box::new(s_body))
            }
            WireExpr::Add(lhs, rhs) => WireExpr::Add(
                Box::new(Self::shift_debruijn(lhs, amount, cutoff)),
                Box::new(Self::shift_debruijn(rhs, amount, cutoff)),
            ),
            WireExpr::Sub(lhs, rhs) => WireExpr::Sub(
                Box::new(Self::shift_debruijn(lhs, amount, cutoff)),
                Box::new(Self::shift_debruijn(rhs, amount, cutoff)),
            ),
            WireExpr::Mul(lhs, rhs) => WireExpr::Mul(
                Box::new(Self::shift_debruijn(lhs, amount, cutoff)),
                Box::new(Self::shift_debruijn(rhs, amount, cutoff)),
            ),
            WireExpr::Le(lhs, rhs) => WireExpr::Le(
                Box::new(Self::shift_debruijn(lhs, amount, cutoff)),
                Box::new(Self::shift_debruijn(rhs, amount, cutoff)),
            ),
            WireExpr::Eq(lhs, rhs) => WireExpr::Eq(
                Box::new(Self::shift_debruijn(lhs, amount, cutoff)),
                Box::new(Self::shift_debruijn(rhs, amount, cutoff)),
            ),
            WireExpr::Binary(op, lhs, rhs) => WireExpr::Binary(
                op.clone(),
                Box::new(Self::shift_debruijn(lhs, amount, cutoff)),
                Box::new(Self::shift_debruijn(rhs, amount, cutoff)),
            ),
            WireExpr::Unary(op, inner) => WireExpr::Unary(
                op.clone(),
                Box::new(Self::shift_debruijn(inner, amount, cutoff)),
            ),
            WireExpr::Ret(inner) => {
                WireExpr::Ret(Box::new(Self::shift_debruijn(inner, amount, cutoff)))
            }
            WireExpr::FieldAccess(inner, field) => WireExpr::FieldAccess(
                Box::new(Self::shift_debruijn(inner, amount, cutoff)),
                field.clone(),
            ),
            WireExpr::DropReuse(idx) => {
                if *idx >= cutoff {
                    WireExpr::DropReuse(*idx + amount)
                } else {
                    WireExpr::DropReuse(*idx)
                }
            }
            WireExpr::Reuse(tok, name, args) => {
                let shifted_tok = if *tok >= cutoff { *tok + amount } else { *tok };
                WireExpr::Reuse(
                    shifted_tok,
                    name.clone(),
                    args.iter()
                        .map(|a| Self::shift_debruijn(a, amount, cutoff))
                        .collect(),
                )
            }
            WireExpr::Call(callee, args) => WireExpr::Call(
                callee.clone(),
                args.iter()
                    .map(|a| Self::shift_debruijn(a, amount, cutoff))
                    .collect(),
            ),
            WireExpr::Block(stmts) => WireExpr::Block(
                stmts
                    .iter()
                    .map(|s| Self::shift_debruijn(s, amount, cutoff))
                    .collect(),
            ),
            WireExpr::Gamma(cond, thn, els) => WireExpr::Gamma(
                Box::new(Self::shift_debruijn(cond, amount, cutoff)),
                Box::new(Self::shift_debruijn(thn, amount, cutoff)),
                Box::new(Self::shift_debruijn(els, amount, cutoff)),
            ),
            WireExpr::DialectOp {
                dialect,
                op,
                args,
                attrs,
            } => WireExpr::DialectOp {
                dialect: dialect.clone(),
                op: op.clone(),
                args: args
                    .iter()
                    .map(|a| Self::shift_debruijn(a, amount, cutoff))
                    .collect(),
                attrs: attrs.clone(),
            },
            WireExpr::Dup(idx) => {
                if *idx >= cutoff {
                    WireExpr::Dup(*idx + amount)
                } else {
                    WireExpr::Dup(*idx)
                }
            }
            WireExpr::Drop(idx) => {
                if *idx >= cutoff {
                    WireExpr::Drop(*idx + amount)
                } else {
                    WireExpr::Drop(*idx)
                }
            }
            WireExpr::RegionScope(r, inner) => WireExpr::RegionScope(
                r.clone(),
                Box::new(Self::shift_debruijn(inner, amount, cutoff)),
            ),
            WireExpr::RegionAlloc(r, ty, args) => WireExpr::RegionAlloc(
                r.clone(),
                ty.clone(),
                args.iter()
                    .map(|a| Self::shift_debruijn(a, amount, cutoff))
                    .collect(),
            ),
            WireExpr::AssignMut(idx, lhs, rhs) => {
                let shifted_idx = if *idx >= cutoff {
                    *idx + amount
                } else {
                    *idx
                };
                WireExpr::AssignMut(
                    shifted_idx,
                    Box::new(Self::shift_debruijn(lhs, amount, cutoff)),
                    Box::new(Self::shift_debruijn(rhs, amount, cutoff)),
                )
            }
            other => other.clone(),
        }
    }

    fn combine_optional_cotangents<F>(
        lhs: Option<WireExpr>,
        rhs: Option<WireExpr>,
        combine: F,
    ) -> Option<WireExpr>
    where
        F: FnOnce(WireExpr, WireExpr) -> WireExpr,
    {
        match (lhs, rhs) {
            (Some(l), Some(r)) => Some(combine(l, r)),
            (Some(l), None) => Some(l),
            (None, Some(r)) => Some(r),
            (None, None) => None,
        }
    }

    fn extract_var_cotangent(
        expr: &WireExpr,
        cotangent: &WireExpr,
        target_depth: u32,
    ) -> Result<Option<WireExpr>, AdError> {
        match expr {
            WireExpr::Ret(inner) => Self::extract_var_cotangent(inner, cotangent, target_depth),
            WireExpr::Var(idx) => {
                if *idx == target_depth {
                    Ok(Some(cotangent.clone()))
                } else {
                    Ok(None)
                }
            }
            WireExpr::FreeVar(_)
            | WireExpr::ConstU64(_)
            | WireExpr::ConstI64(_)
            | WireExpr::ConstF64(_)
            | WireExpr::ConstBool(_)
            | WireExpr::ConstUnit => Ok(None),

            WireExpr::Add(lhs, rhs) => {
                let d_lhs = Self::extract_var_cotangent(lhs, cotangent, target_depth)?;
                let d_rhs = Self::extract_var_cotangent(rhs, cotangent, target_depth)?;
                Ok(Self::combine_optional_cotangents(
                    d_lhs,
                    d_rhs,
                    Self::cotangent_add,
                ))
            }

            WireExpr::Sub(lhs, rhs) => {
                let d_lhs = Self::extract_var_cotangent(lhs, cotangent, target_depth)?;
                let neg_cot = WireExpr::Unary("-".to_string(), Box::new(cotangent.clone()));
                let d_rhs = Self::extract_var_cotangent(rhs, &neg_cot, target_depth)?;
                Ok(Self::combine_optional_cotangents(
                    d_lhs,
                    d_rhs,
                    Self::cotangent_sub,
                ))
            }

            WireExpr::Mul(lhs, rhs) => {
                let cot_lhs =
                    WireExpr::Mul(Box::new(cotangent.clone()), Box::new((**rhs).clone()));
                let cot_rhs =
                    WireExpr::Mul(Box::new(cotangent.clone()), Box::new((**lhs).clone()));
                let d_lhs = Self::extract_var_cotangent(lhs, &cot_lhs, target_depth)?;
                let d_rhs = Self::extract_var_cotangent(rhs, &cot_rhs, target_depth)?;
                Ok(Self::combine_optional_cotangents(
                    d_lhs,
                    d_rhs,
                    Self::cotangent_mul,
                ))
            }

            WireExpr::Binary(op, lhs, rhs) => match op.as_str() {
                "+" => {
                    let d_lhs = Self::extract_var_cotangent(lhs, cotangent, target_depth)?;
                    let d_rhs = Self::extract_var_cotangent(rhs, cotangent, target_depth)?;
                    Ok(Self::combine_optional_cotangents(
                        d_lhs,
                        d_rhs,
                        Self::cotangent_add,
                    ))
                }
                "-" => {
                    let d_lhs = Self::extract_var_cotangent(lhs, cotangent, target_depth)?;
                    let neg_cot = WireExpr::Unary("-".to_string(), Box::new(cotangent.clone()));
                    let d_rhs = Self::extract_var_cotangent(rhs, &neg_cot, target_depth)?;
                    Ok(Self::combine_optional_cotangents(
                        d_lhs,
                        d_rhs,
                        Self::cotangent_sub,
                    ))
                }
                "*" => {
                    let cot_lhs =
                        WireExpr::Mul(Box::new(cotangent.clone()), Box::new((**rhs).clone()));
                    let cot_rhs =
                        WireExpr::Mul(Box::new(cotangent.clone()), Box::new((**lhs).clone()));
                    let d_lhs = Self::extract_var_cotangent(lhs, &cot_lhs, target_depth)?;
                    let d_rhs = Self::extract_var_cotangent(rhs, &cot_rhs, target_depth)?;
                    Ok(Self::combine_optional_cotangents(
                        d_lhs,
                        d_rhs,
                        Self::cotangent_mul,
                    ))
                }
                "/" => {
                    let cot_lhs = WireExpr::Binary(
                        "/".to_string(),
                        Box::new(cotangent.clone()),
                        Box::new((**rhs).clone()),
                    );
                    let cot_rhs = WireExpr::Unary(
                        "-".to_string(),
                        Box::new(WireExpr::Binary(
                            "/".to_string(),
                            Box::new(WireExpr::Mul(
                                Box::new(cotangent.clone()),
                                Box::new((**lhs).clone()),
                            )),
                            Box::new(WireExpr::Mul(
                                Box::new((**rhs).clone()),
                                Box::new((**rhs).clone()),
                            )),
                        )),
                    );
                    let d_lhs = Self::extract_var_cotangent(lhs, &cot_lhs, target_depth)?;
                    let d_rhs = Self::extract_var_cotangent(rhs, &cot_rhs, target_depth)?;
                    Ok(Self::combine_optional_cotangents(
                        d_lhs,
                        d_rhs,
                        Self::cotangent_div,
                    ))
                }
                other => Err(AdError::NonDifferentiableOp {
                    op: format!("binary '{other}'"),
                    location: "ReverseModeAd::extract_var_cotangent".to_string(),
                }),
            },

            WireExpr::Unary(op, inner) => match op.as_str() {
                "-" => {
                    let neg_cot = WireExpr::Unary("-".to_string(), Box::new(cotangent.clone()));
                    Self::extract_var_cotangent(inner, &neg_cot, target_depth)
                }
                "+" => Self::extract_var_cotangent(inner, cotangent, target_depth),
                other => Err(AdError::NonDifferentiableOp {
                    op: format!("unary '{other}'"),
                    location: "ReverseModeAd::extract_var_cotangent".to_string(),
                }),
            },

            WireExpr::Gamma(cond, thn, els) => {
                let d_thn = Self::extract_var_cotangent(thn, cotangent, target_depth)?;
                let d_els = Self::extract_var_cotangent(els, cotangent, target_depth)?;
                match (d_thn, d_els) {
                    (None, None) => Ok(None),
                    (t, e) => Ok(Some(WireExpr::Gamma(
                        cond.clone(),
                        Box::new(t.unwrap_or(WireExpr::ConstF64(0))),
                        Box::new(e.unwrap_or(WireExpr::ConstF64(0))),
                    ))),
                }
            }

            WireExpr::Let(inner_binding, inner_body) => {
                let cot_in_body = Self::shift_debruijn(cotangent, 1, 0);
                let d_body =
                    Self::extract_var_cotangent(inner_body, &cot_in_body, target_depth + 1)?;
                let cot_inner = Self::extract_var_cotangent(inner_body, &cot_in_body, 0)?;
                let d_binding = if let Some(cot_in) = cot_inner {
                    let shifted_binding = Self::shift_debruijn(inner_binding, 1, 0);
                    Self::extract_var_cotangent(&shifted_binding, &cot_in, target_depth + 1)?
                } else {
                    None
                };
                let combined =
                    Self::combine_optional_cotangents(d_body, d_binding, Self::cotangent_add);
                Ok(combined.map(|c| WireExpr::Let(inner_binding.clone(), Box::new(c))))
            }

            WireExpr::LetMut(inner_binding, inner_body) => {
                let cot_in_body = Self::shift_debruijn(cotangent, 1, 0);
                let d_body =
                    Self::extract_var_cotangent(inner_body, &cot_in_body, target_depth + 1)?;
                let cot_inner = Self::extract_var_cotangent(inner_body, &cot_in_body, 0)?;
                let d_binding = if let Some(cot_in) = cot_inner {
                    let shifted_binding = Self::shift_debruijn(inner_binding, 1, 0);
                    Self::extract_var_cotangent(&shifted_binding, &cot_in, target_depth + 1)?
                } else {
                    None
                };
                let combined =
                    Self::combine_optional_cotangents(d_body, d_binding, Self::cotangent_add);
                Ok(combined.map(|c| WireExpr::LetMut(inner_binding.clone(), Box::new(c))))
            }

            WireExpr::Block(stmts) => {
                if let Some(last) = stmts.last() {
                    Self::extract_var_cotangent(last, cotangent, target_depth)
                } else {
                    Ok(None)
                }
            }

            WireExpr::RegionScope(r, inner) => {
                let d_inner = Self::extract_var_cotangent(inner, cotangent, target_depth)?;
                Ok(d_inner.map(|d| WireExpr::RegionScope(r.clone(), Box::new(d))))
            }

            WireExpr::DialectOp {
                dialect,
                op,
                args,
                attrs,
            } => {
                let uses_var = args.iter().any(|a| Self::expr_uses_var(a, target_depth));
                if uses_var {
                    let mut vjp_args = args.clone();
                    vjp_args.push(cotangent.clone());
                    let vjp_op = format!("{op}_vjp");
                    Ok(Some(Self::emit_cotangent_reuse(
                        vjp_op.clone(),
                        vec![WireExpr::DialectOp {
                            dialect: dialect.clone(),
                            op: vjp_op,
                            args: vjp_args,
                            attrs: attrs.clone(),
                        }],
                    )))
                } else {
                    Ok(None)
                }
            }

            WireExpr::Call(callee, args) => {
                let uses_var = args.iter().any(|a| Self::expr_uses_var(a, target_depth));
                if uses_var {
                    let mut pb_args = args.clone();
                    pb_args.push(cotangent.clone());
                    Ok(Some(WireExpr::Call(format!("{callee}_pullback"), pb_args)))
                } else {
                    Ok(None)
                }
            }

            other => Err(AdError::NonDifferentiableOp {
                op: format!("{other:?}"),
                location: "ReverseModeAd::extract_var_cotangent".to_string(),
            }),
        }
    }

    fn synthesize_pullback_excluding_vars(
        expr: &WireExpr,
        cotangent: &WireExpr,
        excluded: &[u32],
    ) -> Result<WireExpr, AdError> {
        match expr {
            WireExpr::Ret(inner) => {
                Self::synthesize_pullback_excluding_vars(inner, cotangent, excluded)
            }
            WireExpr::Var(idx) => {
                if excluded.contains(idx) {
                    Ok(WireExpr::ConstF64(0))
                } else {
                    Ok(cotangent.clone())
                }
            }
            WireExpr::FreeVar(_) => Ok(cotangent.clone()),
            WireExpr::ConstU64(_)
            | WireExpr::ConstI64(_)
            | WireExpr::ConstF64(_)
            | WireExpr::ConstBool(_)
            | WireExpr::ConstUnit => Ok(WireExpr::ConstF64(0)),

            WireExpr::Add(lhs, rhs) => {
                let d_lhs = Self::synthesize_pullback_excluding_vars(lhs, cotangent, excluded)?;
                let d_rhs = Self::synthesize_pullback_excluding_vars(rhs, cotangent, excluded)?;
                Ok(Self::cotangent_add(d_lhs, d_rhs))
            }

            WireExpr::Sub(lhs, rhs) => {
                let d_lhs = Self::synthesize_pullback_excluding_vars(lhs, cotangent, excluded)?;
                let neg_cot = WireExpr::Unary("-".to_string(), Box::new(cotangent.clone()));
                let d_rhs = Self::synthesize_pullback_excluding_vars(rhs, &neg_cot, excluded)?;
                Ok(Self::cotangent_sub(d_lhs, d_rhs))
            }

            WireExpr::Mul(lhs, rhs) => {
                let cot_lhs =
                    WireExpr::Mul(Box::new(cotangent.clone()), Box::new((**rhs).clone()));
                let cot_rhs =
                    WireExpr::Mul(Box::new(cotangent.clone()), Box::new((**lhs).clone()));
                let d_lhs = Self::synthesize_pullback_excluding_vars(lhs, &cot_lhs, excluded)?;
                let d_rhs = Self::synthesize_pullback_excluding_vars(rhs, &cot_rhs, excluded)?;
                Ok(Self::cotangent_mul(d_lhs, d_rhs))
            }

            WireExpr::Binary(op, lhs, rhs) => match op.as_str() {
                "+" => {
                    let d_lhs =
                        Self::synthesize_pullback_excluding_vars(lhs, cotangent, excluded)?;
                    let d_rhs =
                        Self::synthesize_pullback_excluding_vars(rhs, cotangent, excluded)?;
                    Ok(Self::cotangent_add(d_lhs, d_rhs))
                }
                "-" => {
                    let d_lhs =
                        Self::synthesize_pullback_excluding_vars(lhs, cotangent, excluded)?;
                    let neg_cot = WireExpr::Unary("-".to_string(), Box::new(cotangent.clone()));
                    let d_rhs =
                        Self::synthesize_pullback_excluding_vars(rhs, &neg_cot, excluded)?;
                    Ok(Self::cotangent_sub(d_lhs, d_rhs))
                }
                "*" => {
                    let cot_lhs =
                        WireExpr::Mul(Box::new(cotangent.clone()), Box::new((**rhs).clone()));
                    let cot_rhs =
                        WireExpr::Mul(Box::new(cotangent.clone()), Box::new((**lhs).clone()));
                    let d_lhs =
                        Self::synthesize_pullback_excluding_vars(lhs, &cot_lhs, excluded)?;
                    let d_rhs =
                        Self::synthesize_pullback_excluding_vars(rhs, &cot_rhs, excluded)?;
                    Ok(Self::cotangent_mul(d_lhs, d_rhs))
                }
                "/" => {
                    let cot_lhs = WireExpr::Binary(
                        "/".to_string(),
                        Box::new(cotangent.clone()),
                        Box::new((**rhs).clone()),
                    );
                    let cot_rhs = WireExpr::Unary(
                        "-".to_string(),
                        Box::new(WireExpr::Binary(
                            "/".to_string(),
                            Box::new(WireExpr::Mul(
                                Box::new(cotangent.clone()),
                                Box::new((**lhs).clone()),
                            )),
                            Box::new(WireExpr::Mul(
                                Box::new((**rhs).clone()),
                                Box::new((**rhs).clone()),
                            )),
                        )),
                    );
                    let d_lhs =
                        Self::synthesize_pullback_excluding_vars(lhs, &cot_lhs, excluded)?;
                    let d_rhs =
                        Self::synthesize_pullback_excluding_vars(rhs, &cot_rhs, excluded)?;
                    Ok(Self::cotangent_div(d_lhs, d_rhs))
                }
                other => Err(AdError::NonDifferentiableOp {
                    op: format!("binary '{other}'"),
                    location: "ReverseModeAd::synthesize_pullback_excluding_vars".to_string(),
                }),
            },

            WireExpr::Unary(op, inner) => match op.as_str() {
                "-" => {
                    let neg_cot = WireExpr::Unary("-".to_string(), Box::new(cotangent.clone()));
                    Self::synthesize_pullback_excluding_vars(inner, &neg_cot, excluded)
                }
                "+" => Self::synthesize_pullback_excluding_vars(inner, cotangent, excluded),
                other => Err(AdError::NonDifferentiableOp {
                    op: format!("unary '{other}'"),
                    location: "ReverseModeAd::synthesize_pullback_excluding_vars".to_string(),
                }),
            },

            WireExpr::Gamma(cond, thn, els) => {
                let d_thn = Self::synthesize_pullback_excluding_vars(thn, cotangent, excluded)?;
                let d_els = Self::synthesize_pullback_excluding_vars(els, cotangent, excluded)?;
                Ok(WireExpr::Gamma(
                    cond.clone(),
                    Box::new(d_thn),
                    Box::new(d_els),
                ))
            }

            WireExpr::Let(binding, body) => {
                let cot_in_body = Self::shift_debruijn(cotangent, 1, 0);
                let cot_inner = Self::extract_var_cotangent(body, &cot_in_body, 0)?;
                let d_binding = if let Some(cot_in) = cot_inner {
                    let shifted_binding = Self::shift_debruijn(binding, 1, 0);
                    let shifted_excluded: Vec<u32> = excluded.iter().map(|d| d + 1).collect();
                    Self::synthesize_pullback_excluding_vars(
                        &shifted_binding,
                        &cot_in,
                        &shifted_excluded,
                    )?
                } else {
                    WireExpr::ConstF64(0)
                };
                let mut inner_excluded: Vec<u32> = excluded.iter().map(|d| d + 1).collect();
                inner_excluded.push(0);
                let d_body_outer = Self::synthesize_pullback_excluding_vars(
                    body,
                    &cot_in_body,
                    &inner_excluded,
                )?;
                let combined = Self::accumulate_cotangents(d_body_outer, d_binding);
                Ok(WireExpr::Let(binding.clone(), Box::new(combined)))
            }

            WireExpr::LetMut(binding, body) => {
                let cot_in_body = Self::shift_debruijn(cotangent, 1, 0);
                let cot_inner = Self::extract_var_cotangent(body, &cot_in_body, 0)?;
                let d_binding = if let Some(cot_in) = cot_inner {
                    let shifted_binding = Self::shift_debruijn(binding, 1, 0);
                    let shifted_excluded: Vec<u32> = excluded.iter().map(|d| d + 1).collect();
                    Self::synthesize_pullback_excluding_vars(
                        &shifted_binding,
                        &cot_in,
                        &shifted_excluded,
                    )?
                } else {
                    WireExpr::ConstF64(0)
                };
                let mut inner_excluded: Vec<u32> = excluded.iter().map(|d| d + 1).collect();
                inner_excluded.push(0);
                let d_body_outer = Self::synthesize_pullback_excluding_vars(
                    body,
                    &cot_in_body,
                    &inner_excluded,
                )?;
                let combined = Self::accumulate_cotangents(d_body_outer, d_binding);
                Ok(WireExpr::LetMut(binding.clone(), Box::new(combined)))
            }

            WireExpr::DialectOp {
                dialect,
                op,
                args,
                attrs,
            } => {
                let has_non_excluded = args.iter().any(|a| match a {
                    WireExpr::Var(idx) => !excluded.contains(idx),
                    _ => true,
                });
                if !has_non_excluded {
                    return Ok(WireExpr::ConstF64(0));
                }
                let mut vjp_args = args.clone();
                vjp_args.push(cotangent.clone());
                let vjp_op = format!("{op}_vjp");
                Ok(Self::emit_cotangent_reuse(
                    vjp_op.clone(),
                    vec![WireExpr::DialectOp {
                        dialect: dialect.clone(),
                        op: vjp_op,
                        args: vjp_args,
                        attrs: attrs.clone(),
                    }],
                ))
            }

            WireExpr::Call(callee, args) => {
                let mut pb_args = args.clone();
                pb_args.push(cotangent.clone());
                Ok(WireExpr::Call(format!("{callee}_pullback"), pb_args))
            }

            WireExpr::Block(stmts) => {
                if let Some(last) = stmts.last() {
                    Self::synthesize_pullback_excluding_vars(last, cotangent, excluded)
                } else {
                    Ok(WireExpr::ConstF64(0))
                }
            }

            WireExpr::RegionScope(r, inner) => {
                let d_inner =
                    Self::synthesize_pullback_excluding_vars(inner, cotangent, excluded)?;
                Ok(WireExpr::RegionScope(r.clone(), Box::new(d_inner)))
            }

            other => Err(AdError::NonDifferentiableOp {
                op: format!("{other:?}"),
                location: "ReverseModeAd::synthesize_pullback_excluding_vars".to_string(),
            }),
        }
    }

    /// Synthesizes a clean, standalone scalar partial VJP `WireFunc` named
    /// `format!("{}__grad_{wrt_param_idx}", func.name)` with signature
    /// `(p_0, ..., p_{k-1}, d_out: ret_type) -> ret_type`, computing
    /// `d_out * (df / dp_{wrt_param_idx})` using pure de Bruijn `Var`/`Let`/`Gamma`/arithmetic
    /// nodes without `DropReuse`/`Reuse`/`Pair` wrappers (ready for `wire_to_surface`,
    /// `cuda_ptx`, and Tier 1 `QF_ABVFP` verification).
    pub fn synthesize_clean_vjp_func(
        func: &WireFunc,
        wrt_param_idx: usize,
    ) -> Result<WireFunc, AdError> {
        let k = func.params.len();
        if wrt_param_idx >= k {
            return Err(AdError::ShapeMismatch {
                expected: vec![k],
                actual: vec![wrt_param_idx],
            });
        }

        let ret_ty = func.ret_type.trim();
        if ret_ty != "f64" && ret_ty != "f32" {
            return Err(AdError::NonDifferentiableOp {
                op: format!("return type '{}'", func.ret_type),
                location: "ReverseModeAd::synthesize_clean_vjp_func".to_string(),
            });
        }

        for eff in &func.effects {
            let trimmed = eff.trim();
            if !trimmed.is_empty() && trimmed != "pure" && trimmed != "div" {
                return Err(AdError::NonDifferentiableOp {
                    op: format!("effect '{trimmed}'"),
                    location: "ReverseModeAd::synthesize_clean_vjp_func".to_string(),
                });
            }
        }

        // Normalize parameter types (preserving primitive types like "f64"/"f32", while mapping
        // legacy hand-constructed parameter names like "x" to `func.ret_type`).
        let mut vjp_params: Vec<String> = func
            .params
            .iter()
            .map(|p| {
                if Self::is_known_wire_type(p) {
                    p.clone()
                } else {
                    func.ret_type.clone()
                }
            })
            .collect();
        vjp_params.push(func.ret_type.clone());

        let mut vjp_borrows = if func.param_borrows.len() == k {
            func.param_borrows.clone()
        } else {
            vec![false; k]
        };
        vjp_borrows.push(false);

        let inner_raw = match &func.body {
            WireExpr::Ret(inner) => inner.as_ref(),
            other => other,
        };

        // Lower any legacy FreeVar(param_name) references to canonical de Bruijn indices,
        // then shift by +1 for the appended `d_out` parameter (`Var(0)`).
        let lowered_inner = Self::lower_named_params_in_expr(inner_raw, &func.params, 0);
        Self::validate_clean_scalar_expr(&lowered_inner)?;
        let shifted_inner = Self::shift_debruijn(&lowered_inner, 1, 0);

        // In the (k + 1)-parameter frame `[p_0, ..., p_{k-1}, d_out]`:
        // `d_out` is `Var(0)`, and `p_j` (`0 <= j < k`) is `Var((k - j) as u32)`.
        let target_root_idx = (k - wrt_param_idx) as u32;
        let initial_cotangent = WireExpr::Var(0);
        let vjp_body = Self::clean_pullback_wrt(&shifted_inner, &initial_cotangent, target_root_idx)?
            .unwrap_or_else(|| WireExpr::ConstF64(0.0f64.to_bits()));

        let mut vjp_requires: Vec<WireExpr> = func
            .requires
            .iter()
            .map(|req| {
                let lowered_req = Self::lower_named_params_in_expr(req, &func.params, 0);
                Self::shift_debruijn(&lowered_req, 1, 0)
            })
            .collect();
        if !func.requires.is_empty() {
            let bound_hi = WireExpr::ConstF64(1000.0f64.to_bits());
            let bound_lo = WireExpr::Unary("-".to_string(), Box::new(bound_hi.clone()));
            let d_out_ge = WireExpr::Binary(
                ">=".to_string(),
                Box::new(WireExpr::Var(0)),
                Box::new(bound_lo),
            );
            let d_out_le = WireExpr::Le(Box::new(WireExpr::Var(0)), Box::new(bound_hi));
            vjp_requires.push(WireExpr::Binary(
                "&&".to_string(),
                Box::new(d_out_ge),
                Box::new(d_out_le),
            ));
        }

        let needs_div_effect = Self::expr_uses_div(&vjp_body)
            || func.effects.iter().any(|e| e.trim() == "div");
        let vjp_effects = if needs_div_effect {
            vec!["div".to_string()]
        } else {
            vec!["pure".to_string()]
        };

        Ok(WireFunc {
            name: format!("{}__grad_{wrt_param_idx}", func.name),
            params: vjp_params,
            param_borrows: vjp_borrows,
            ret_type: func.ret_type.clone(),
            effects: vjp_effects,
            requires: vjp_requires,
            ensures: Vec::new(),
            body: vjp_body,
        })
    }

    /// Convenience wrapper synthesizing the 1-input scalar pullback named
    /// `format!("{}__vjp", func.name)` with `params = [param_ty, ret_type]` (e.g. `["f64", "f64"]`).
    pub fn synthesize_unary_vjp_func(func: &WireFunc) -> Result<WireFunc, AdError> {
        if func.params.len() != 1 {
            return Err(AdError::ShapeMismatch {
                expected: vec![1],
                actual: vec![func.params.len()],
            });
        }
        let mut vjp = Self::synthesize_clean_vjp_func(func, 0)?;
        vjp.name = format!("{}__vjp", func.name);
        Ok(vjp)
    }

    fn is_known_wire_type(raw: &str) -> bool {
        let base = raw
            .split('@')
            .next()
            .unwrap_or(raw)
            .trim()
            .trim_start_matches("mut ")
            .trim_start_matches('&')
            .trim();
        matches!(
            base,
            "f32"
                | "f64"
                | "i8"
                | "i16"
                | "i32"
                | "i64"
                | "isize"
                | "u8"
                | "u16"
                | "u32"
                | "u64"
                | "usize"
                | "bool"
                | "unit"
                | "string"
        )
    }

    fn lower_named_params_in_expr(
        expr: &WireExpr,
        raw_params: &[String],
        let_depth: u32,
    ) -> WireExpr {
        let k = raw_params.len();
        match expr {
            WireExpr::FreeVar(name) => {
                if let Some(pos) = raw_params
                    .iter()
                    .rposition(|p| !Self::is_known_wire_type(p) && p == name)
                {
                    let root_idx = (k - 1 - pos) as u32;
                    WireExpr::Var(let_depth + root_idx)
                } else {
                    WireExpr::FreeVar(name.clone())
                }
            }
            WireExpr::Let(b, body) => WireExpr::Let(
                Box::new(Self::lower_named_params_in_expr(b, raw_params, let_depth)),
                Box::new(Self::lower_named_params_in_expr(
                    body,
                    raw_params,
                    let_depth + 1,
                )),
            ),
            WireExpr::LetMut(b, body) => WireExpr::LetMut(
                Box::new(Self::lower_named_params_in_expr(b, raw_params, let_depth)),
                Box::new(Self::lower_named_params_in_expr(
                    body,
                    raw_params,
                    let_depth + 1,
                )),
            ),
            WireExpr::Add(l, r) => WireExpr::Add(
                Box::new(Self::lower_named_params_in_expr(l, raw_params, let_depth)),
                Box::new(Self::lower_named_params_in_expr(r, raw_params, let_depth)),
            ),
            WireExpr::Sub(l, r) => WireExpr::Sub(
                Box::new(Self::lower_named_params_in_expr(l, raw_params, let_depth)),
                Box::new(Self::lower_named_params_in_expr(r, raw_params, let_depth)),
            ),
            WireExpr::Mul(l, r) => WireExpr::Mul(
                Box::new(Self::lower_named_params_in_expr(l, raw_params, let_depth)),
                Box::new(Self::lower_named_params_in_expr(r, raw_params, let_depth)),
            ),
            WireExpr::Le(l, r) => WireExpr::Le(
                Box::new(Self::lower_named_params_in_expr(l, raw_params, let_depth)),
                Box::new(Self::lower_named_params_in_expr(r, raw_params, let_depth)),
            ),
            WireExpr::Eq(l, r) => WireExpr::Eq(
                Box::new(Self::lower_named_params_in_expr(l, raw_params, let_depth)),
                Box::new(Self::lower_named_params_in_expr(r, raw_params, let_depth)),
            ),
            WireExpr::Binary(op, l, r) => WireExpr::Binary(
                op.clone(),
                Box::new(Self::lower_named_params_in_expr(l, raw_params, let_depth)),
                Box::new(Self::lower_named_params_in_expr(r, raw_params, let_depth)),
            ),
            WireExpr::Unary(op, inner) => WireExpr::Unary(
                op.clone(),
                Box::new(Self::lower_named_params_in_expr(inner, raw_params, let_depth)),
            ),
            WireExpr::Gamma(c, t, e) => WireExpr::Gamma(
                Box::new(Self::lower_named_params_in_expr(c, raw_params, let_depth)),
                Box::new(Self::lower_named_params_in_expr(t, raw_params, let_depth)),
                Box::new(Self::lower_named_params_in_expr(e, raw_params, let_depth)),
            ),
            WireExpr::Ret(inner) => WireExpr::Ret(Box::new(Self::lower_named_params_in_expr(
                inner, raw_params, let_depth,
            ))),
            WireExpr::RegionScope(r, inner) => WireExpr::RegionScope(
                r.clone(),
                Box::new(Self::lower_named_params_in_expr(inner, raw_params, let_depth)),
            ),
            WireExpr::Block(stmts) => WireExpr::Block(
                stmts
                    .iter()
                    .map(|s| Self::lower_named_params_in_expr(s, raw_params, let_depth))
                    .collect(),
            ),
            WireExpr::Call(callee, args) => WireExpr::Call(
                callee.clone(),
                args.iter()
                    .map(|a| Self::lower_named_params_in_expr(a, raw_params, let_depth))
                    .collect(),
            ),
            other => other.clone(),
        }
    }

    fn validate_clean_cond_expr(expr: &WireExpr) -> Result<(), AdError> {
        match expr {
            WireExpr::Var(_)
            | WireExpr::ConstF64(_)
            | WireExpr::ConstI64(_)
            | WireExpr::ConstU64(_)
            | WireExpr::ConstBool(_) => Ok(()),
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r) => {
                Self::validate_clean_cond_expr(l)?;
                Self::validate_clean_cond_expr(r)
            }
            WireExpr::Binary(op, l, r) => match op.as_str() {
                "&&" | "||" | "<" | "<=" | ">" | ">=" | "==" | "!=" | "+" | "-" | "*" | "/" => {
                    Self::validate_clean_cond_expr(l)?;
                    Self::validate_clean_cond_expr(r)
                }
                other => Err(AdError::NonDifferentiableOp {
                    op: format!("condition binary '{other}'"),
                    location: "ReverseModeAd::synthesize_clean_vjp_func".to_string(),
                }),
            },
            WireExpr::Unary(op, inner) => match op.as_str() {
                "!" | "not" | "-" | "+" => Self::validate_clean_cond_expr(inner),
                other => Err(AdError::NonDifferentiableOp {
                    op: format!("condition unary '{other}'"),
                    location: "ReverseModeAd::synthesize_clean_vjp_func".to_string(),
                }),
            },
            WireExpr::Gamma(c, t, e) => {
                Self::validate_clean_cond_expr(c)?;
                Self::validate_clean_cond_expr(t)?;
                Self::validate_clean_cond_expr(e)
            }
            WireExpr::Let(b, body) | WireExpr::LetMut(b, body) => {
                Self::validate_clean_scalar_expr(b)?;
                Self::validate_clean_cond_expr(body)
            }
            other => Err(AdError::NonDifferentiableOp {
                op: format!("condition '{other:?}'"),
                location: "ReverseModeAd::synthesize_clean_vjp_func".to_string(),
            }),
        }
    }

    fn validate_clean_scalar_expr(expr: &WireExpr) -> Result<(), AdError> {
        match expr {
            WireExpr::Var(_)
            | WireExpr::ConstF64(_)
            | WireExpr::ConstI64(_)
            | WireExpr::ConstU64(_) => Ok(()),
            WireExpr::Ret(inner) | WireExpr::RegionScope(_, inner) => {
                Self::validate_clean_scalar_expr(inner)
            }
            WireExpr::Add(l, r) | WireExpr::Sub(l, r) | WireExpr::Mul(l, r) => {
                Self::validate_clean_scalar_expr(l)?;
                Self::validate_clean_scalar_expr(r)
            }
            WireExpr::Binary(op, l, r) => match op.as_str() {
                "+" | "-" | "*" | "/" => {
                    Self::validate_clean_scalar_expr(l)?;
                    Self::validate_clean_scalar_expr(r)
                }
                other => Err(AdError::NonDifferentiableOp {
                    op: format!("binary '{other}'"),
                    location: "ReverseModeAd::synthesize_clean_vjp_func".to_string(),
                }),
            },
            WireExpr::Unary(op, inner) => match op.as_str() {
                "-" | "+" => Self::validate_clean_scalar_expr(inner),
                other => Err(AdError::NonDifferentiableOp {
                    op: format!("unary '{other}'"),
                    location: "ReverseModeAd::synthesize_clean_vjp_func".to_string(),
                }),
            },
            WireExpr::Gamma(c, t, e) => {
                Self::validate_clean_cond_expr(c)?;
                Self::validate_clean_scalar_expr(t)?;
                Self::validate_clean_scalar_expr(e)
            }
            WireExpr::Let(b, body) | WireExpr::LetMut(b, body) => {
                Self::validate_clean_scalar_expr(b)?;
                Self::validate_clean_scalar_expr(body)
            }
            WireExpr::Block(stmts) => {
                if stmts.is_empty() {
                    return Err(AdError::NonDifferentiableOp {
                        op: "empty Block".to_string(),
                        location: "ReverseModeAd::synthesize_clean_vjp_func".to_string(),
                    });
                }
                for s in stmts {
                    Self::validate_clean_scalar_expr(s)?;
                }
                Ok(())
            }
            WireExpr::Call(_, args) => {
                for a in args {
                    Self::validate_clean_scalar_expr(a)?;
                }
                Ok(())
            }
            other => Err(AdError::NonDifferentiableOp {
                op: format!("{other:?}"),
                location: "ReverseModeAd::synthesize_clean_vjp_func".to_string(),
            }),
        }
    }

    fn expr_uses_div(expr: &WireExpr) -> bool {
        match expr {
            WireExpr::Binary(op, l, r) => {
                op == "/" || op == "div" || Self::expr_uses_div(l) || Self::expr_uses_div(r)
            }
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Let(l, r)
            | WireExpr::LetMut(l, r) => Self::expr_uses_div(l) || Self::expr_uses_div(r),
            WireExpr::Unary(_, inner)
            | WireExpr::Ret(inner)
            | WireExpr::RegionScope(_, inner) => Self::expr_uses_div(inner),
            WireExpr::Gamma(c, t, e) => {
                Self::expr_uses_div(c) || Self::expr_uses_div(t) || Self::expr_uses_div(e)
            }
            WireExpr::Block(items) | WireExpr::Call(_, items) => {
                items.iter().any(Self::expr_uses_div)
            }
            _ => false,
        }
    }

    fn expr_node_count(expr: &WireExpr) -> usize {
        match expr {
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r)
            | WireExpr::Let(l, r)
            | WireExpr::LetMut(l, r) => {
                1 + Self::expr_node_count(l) + Self::expr_node_count(r)
            }
            WireExpr::Unary(_, inner)
            | WireExpr::Ret(inner)
            | WireExpr::RegionScope(_, inner) => 1 + Self::expr_node_count(inner),
            WireExpr::Gamma(c, t, e) => {
                1 + Self::expr_node_count(c)
                    + Self::expr_node_count(t)
                    + Self::expr_node_count(e)
            }
            WireExpr::Block(items) | WireExpr::Call(_, items) => {
                1 + items.iter().map(Self::expr_node_count).sum::<usize>()
            }
            _ => 1,
        }
    }

    /// Keep moderate scalar expressions inline (`<= 64` AST nodes) so Z3's `QF_ABVFP`
    /// algebraic interval certifier sees `x * x >= 0` and `1.0 + x * x >= 1.0` directly
    /// without opaque SSA `Let` indirection, while still binding huge DAGs via `Let`.
    fn is_inlineable_cotangent(expr: &WireExpr) -> bool {
        !matches!(expr, WireExpr::Let(..) | WireExpr::LetMut(..))
            && Self::expr_node_count(expr) <= 64
    }

    fn mk_clean_let(val: WireExpr, body: WireExpr) -> WireExpr {
        match val {
            WireExpr::Let(inner_b, inner_val) | WireExpr::LetMut(inner_b, inner_val) => {
                let body_shifted = Self::shift_debruijn(&body, 1, 1);
                WireExpr::Let(
                    inner_b,
                    Box::new(Self::mk_clean_let(*inner_val, body_shifted)),
                )
            }
            clean_val => WireExpr::Let(Box::new(clean_val), Box::new(body)),
        }
    }

    fn float_lets_unary(op: &str, inner: WireExpr) -> WireExpr {
        match inner {
            WireExpr::Let(b, body) | WireExpr::LetMut(b, body) => {
                WireExpr::Let(b, Box::new(Self::float_lets_unary(op, *body)))
            }
            WireExpr::Unary(inner_op, sub) if op == "-" && inner_op == "-" => *sub,
            other => WireExpr::Unary(op.to_string(), Box::new(other)),
        }
    }

    fn float_lets_binary<F>(lhs: WireExpr, rhs: WireExpr, make: F) -> WireExpr
    where
        F: Fn(Box<WireExpr>, Box<WireExpr>) -> WireExpr + Copy,
    {
        match lhs {
            WireExpr::Let(b, l_body) | WireExpr::LetMut(b, l_body) => {
                let rhs_shifted = Self::shift_debruijn(&rhs, 1, 0);
                WireExpr::Let(
                    b,
                    Box::new(Self::float_lets_binary(*l_body, rhs_shifted, make)),
                )
            }
            other_lhs => match rhs {
                WireExpr::Let(b, r_body) | WireExpr::LetMut(b, r_body) => {
                    let lhs_shifted = Self::shift_debruijn(&other_lhs, 1, 0);
                    WireExpr::Let(
                        b,
                        Box::new(Self::float_lets_binary(lhs_shifted, *r_body, make)),
                    )
                }
                other_rhs => make(Box::new(other_lhs), Box::new(other_rhs)),
            },
        }
    }

    fn clean_pullback_add(
        lhs: &WireExpr,
        rhs: &WireExpr,
        cotangent: &WireExpr,
        target_idx: u32,
    ) -> Result<Option<WireExpr>, AdError> {
        let l_uses = Self::expr_uses_var(lhs, target_idx);
        let r_uses = Self::expr_uses_var(rhs, target_idx);
        match (l_uses, r_uses) {
            (false, false) => Ok(None),
            (true, false) => Self::clean_pullback_wrt(lhs, cotangent, target_idx),
            (false, true) => Self::clean_pullback_wrt(rhs, cotangent, target_idx),
            (true, true) => {
                if Self::is_inlineable_cotangent(cotangent) {
                    let dl = Self::clean_pullback_wrt(lhs, cotangent, target_idx)?;
                    let dr = Self::clean_pullback_wrt(rhs, cotangent, target_idx)?;
                    Ok(Self::combine_optional_cotangents(dl, dr, |a, b| {
                        Self::float_lets_binary(a, b, WireExpr::Add)
                    }))
                } else {
                    let lhs_s1 = Self::shift_debruijn(lhs, 1, 0);
                    let rhs_s1 = Self::shift_debruijn(rhs, 1, 0);
                    let c_var = WireExpr::Var(0);
                    let dl = Self::clean_pullback_wrt(&lhs_s1, &c_var, target_idx + 1)?;
                    let dr = Self::clean_pullback_wrt(&rhs_s1, &c_var, target_idx + 1)?;
                    let comb = Self::combine_optional_cotangents(dl, dr, |a, b| {
                        Self::float_lets_binary(a, b, WireExpr::Add)
                    });
                    Ok(comb.map(|body| Self::mk_clean_let(cotangent.clone(), body)))
                }
            }
        }
    }

    fn clean_pullback_sub(
        lhs: &WireExpr,
        rhs: &WireExpr,
        cotangent: &WireExpr,
        target_idx: u32,
    ) -> Result<Option<WireExpr>, AdError> {
        let l_uses = Self::expr_uses_var(lhs, target_idx);
        let r_uses = Self::expr_uses_var(rhs, target_idx);
        match (l_uses, r_uses) {
            (false, false) => Ok(None),
            (true, false) => Self::clean_pullback_wrt(lhs, cotangent, target_idx),
            (false, true) => {
                let dr = Self::clean_pullback_wrt(rhs, cotangent, target_idx)?;
                Ok(dr.map(|r| Self::float_lets_unary("-", r)))
            }
            (true, true) => {
                if Self::is_inlineable_cotangent(cotangent) {
                    let dl = Self::clean_pullback_wrt(lhs, cotangent, target_idx)?;
                    let dr = Self::clean_pullback_wrt(rhs, cotangent, target_idx)?;
                    Ok(match (dl, dr) {
                        (Some(l), Some(r)) => Some(Self::float_lets_binary(l, r, WireExpr::Sub)),
                        (Some(l), None) => Some(l),
                        (None, Some(r)) => Some(Self::float_lets_unary("-", r)),
                        (None, None) => None,
                    })
                } else {
                    let lhs_s1 = Self::shift_debruijn(lhs, 1, 0);
                    let rhs_s1 = Self::shift_debruijn(rhs, 1, 0);
                    let c_var = WireExpr::Var(0);
                    let dl = Self::clean_pullback_wrt(&lhs_s1, &c_var, target_idx + 1)?;
                    let dr = Self::clean_pullback_wrt(&rhs_s1, &c_var, target_idx + 1)?;
                    let comb = match (dl, dr) {
                        (Some(l), Some(r)) => Some(Self::float_lets_binary(l, r, WireExpr::Sub)),
                        (Some(l), None) => Some(l),
                        (None, Some(r)) => Some(Self::float_lets_unary("-", r)),
                        (None, None) => None,
                    };
                    Ok(comb.map(|body| Self::mk_clean_let(cotangent.clone(), body)))
                }
            }
        }
    }

    fn clean_pullback_mul(
        lhs: &WireExpr,
        rhs: &WireExpr,
        cotangent: &WireExpr,
        target_idx: u32,
    ) -> Result<Option<WireExpr>, AdError> {
        let l_uses = Self::expr_uses_var(lhs, target_idx);
        let r_uses = Self::expr_uses_var(rhs, target_idx);
        match (l_uses, r_uses) {
            (false, false) => Ok(None),
            (true, false) => {
                let cot_l = Self::float_lets_binary(cotangent.clone(), rhs.clone(), WireExpr::Mul);
                if matches!(cot_l, WireExpr::Let(..)) {
                    let lhs_s1 = Self::shift_debruijn(lhs, 1, 0);
                    let dl =
                        Self::clean_pullback_wrt(&lhs_s1, &WireExpr::Var(0), target_idx + 1)?;
                    Ok(dl.map(|body| Self::mk_clean_let(cot_l, body)))
                } else {
                    Self::clean_pullback_wrt(lhs, &cot_l, target_idx)
                }
            }
            (false, true) => {
                let cot_r = Self::float_lets_binary(cotangent.clone(), lhs.clone(), WireExpr::Mul);
                if matches!(cot_r, WireExpr::Let(..)) {
                    let rhs_s1 = Self::shift_debruijn(rhs, 1, 0);
                    let dr =
                        Self::clean_pullback_wrt(&rhs_s1, &WireExpr::Var(0), target_idx + 1)?;
                    Ok(dr.map(|body| Self::mk_clean_let(cot_r, body)))
                } else {
                    Self::clean_pullback_wrt(rhs, &cot_r, target_idx)
                }
            }
            (true, true) => {
                if Self::is_inlineable_cotangent(cotangent) {
                    let cot_l =
                        Self::float_lets_binary(cotangent.clone(), rhs.clone(), WireExpr::Mul);
                    let cot_r =
                        Self::float_lets_binary(cotangent.clone(), lhs.clone(), WireExpr::Mul);
                    let dl = if matches!(cot_l, WireExpr::Let(..)) {
                        let lhs_s1 = Self::shift_debruijn(lhs, 1, 0);
                        Self::clean_pullback_wrt(&lhs_s1, &WireExpr::Var(0), target_idx + 1)?
                            .map(|body| Self::mk_clean_let(cot_l, body))
                    } else {
                        Self::clean_pullback_wrt(lhs, &cot_l, target_idx)?
                    };
                    let dr = if matches!(cot_r, WireExpr::Let(..)) {
                        let rhs_s1 = Self::shift_debruijn(rhs, 1, 0);
                        Self::clean_pullback_wrt(&rhs_s1, &WireExpr::Var(0), target_idx + 1)?
                            .map(|body| Self::mk_clean_let(cot_r, body))
                    } else {
                        Self::clean_pullback_wrt(rhs, &cot_r, target_idx)?
                    };
                    Ok(Self::combine_optional_cotangents(dl, dr, |a, b| {
                        Self::float_lets_binary(a, b, WireExpr::Add)
                    }))
                } else {
                    let lhs_s1 = Self::shift_debruijn(lhs, 1, 0);
                    let rhs_s1 = Self::shift_debruijn(rhs, 1, 0);
                    let c_var = WireExpr::Var(0);
                    let cot_l =
                        Self::float_lets_binary(c_var.clone(), rhs_s1.clone(), WireExpr::Mul);
                    let cot_r =
                        Self::float_lets_binary(c_var, lhs_s1.clone(), WireExpr::Mul);
                    let dl = if matches!(cot_l, WireExpr::Let(..)) {
                        let lhs_s2 = Self::shift_debruijn(&lhs_s1, 1, 0);
                        Self::clean_pullback_wrt(&lhs_s2, &WireExpr::Var(0), target_idx + 2)?
                            .map(|body| Self::mk_clean_let(cot_l, body))
                    } else {
                        Self::clean_pullback_wrt(&lhs_s1, &cot_l, target_idx + 1)?
                    };
                    let dr = if matches!(cot_r, WireExpr::Let(..)) {
                        let rhs_s2 = Self::shift_debruijn(&rhs_s1, 1, 0);
                        Self::clean_pullback_wrt(&rhs_s2, &WireExpr::Var(0), target_idx + 2)?
                            .map(|body| Self::mk_clean_let(cot_r, body))
                    } else {
                        Self::clean_pullback_wrt(&rhs_s1, &cot_r, target_idx + 1)?
                    };
                    let comb = Self::combine_optional_cotangents(dl, dr, |a, b| {
                        Self::float_lets_binary(a, b, WireExpr::Add)
                    });
                    Ok(comb.map(|body| Self::mk_clean_let(cotangent.clone(), body)))
                }
            }
        }
    }

    fn clean_pullback_div(
        lhs: &WireExpr,
        rhs: &WireExpr,
        cotangent: &WireExpr,
        target_idx: u32,
    ) -> Result<Option<WireExpr>, AdError> {
        let u_uses = Self::expr_uses_var(lhs, target_idx);
        let v_uses = Self::expr_uses_var(rhs, target_idx);
        if !u_uses && !v_uses {
            return Ok(None);
        }
        if u_uses && !v_uses {
            let cot_u = Self::float_lets_binary(cotangent.clone(), rhs.clone(), |l, r| {
                WireExpr::Binary("/".to_string(), l, r)
            });
            if matches!(cot_u, WireExpr::Let(..)) {
                let lhs_s1 = Self::shift_debruijn(lhs, 1, 0);
                let du = Self::clean_pullback_wrt(&lhs_s1, &WireExpr::Var(0), target_idx + 1)?;
                return Ok(du.map(|body| Self::mk_clean_let(cot_u, body)));
            }
            return Self::clean_pullback_wrt(lhs, &cot_u, target_idx);
        }

        if Self::is_inlineable_cotangent(cotangent) && Self::is_inlineable_cotangent(rhs) {
            let d_u = if u_uses {
                let cot_u = Self::float_lets_binary(cotangent.clone(), rhs.clone(), |l, r| {
                    WireExpr::Binary("/".to_string(), l, r)
                });
                Self::clean_pullback_wrt(lhs, &cot_u, target_idx)?
            } else {
                None
            };

            let num = Self::float_lets_binary(cotangent.clone(), lhs.clone(), WireExpr::Mul);
            let den = Self::float_lets_binary(rhs.clone(), rhs.clone(), WireExpr::Mul);
            let cot_v_pos = Self::float_lets_binary(num, den, |l, r| {
                WireExpr::Binary("/".to_string(), l, r)
            });
            let d_v_pos = if matches!(cot_v_pos, WireExpr::Let(..)) {
                let rhs_s1 = Self::shift_debruijn(rhs, 1, 0);
                Self::clean_pullback_wrt(&rhs_s1, &WireExpr::Var(0), target_idx + 1)?
                    .map(|body| Self::mk_clean_let(cot_v_pos, body))
            } else {
                Self::clean_pullback_wrt(rhs, &cot_v_pos, target_idx)?
            };

            return Ok(match (d_u, d_v_pos) {
                (Some(du), Some(dv)) => Some(Self::float_lets_binary(du, dv, WireExpr::Sub)),
                (Some(du), None) => Some(du),
                (None, Some(dv)) => Some(Self::float_lets_unary("-", dv)),
                (None, None) => None,
            });
        }

        // Fallback for large (> 64-node) denominator DAGs: bind `v_val` and `cot_v` via `Let`
        let cot_s1 = Self::shift_debruijn(cotangent, 1, 0);
        let u_s1 = Self::shift_debruijn(lhs, 1, 0);

        let d_u = if u_uses {
            let cot_u = Self::float_lets_binary(cot_s1.clone(), WireExpr::Var(0), |l, r| {
                WireExpr::Binary("/".to_string(), l, r)
            });
            if matches!(cot_u, WireExpr::Let(..)) {
                let u_s2 = Self::shift_debruijn(&u_s1, 1, 0);
                Self::clean_pullback_wrt(&u_s2, &WireExpr::Var(0), target_idx + 2)?
                    .map(|body| Self::mk_clean_let(cot_u, body))
            } else {
                Self::clean_pullback_wrt(&u_s1, &cot_u, target_idx + 1)?
            }
        } else {
            None
        };

        let num = Self::float_lets_binary(cot_s1, u_s1, WireExpr::Mul);
        let den = WireExpr::Mul(Box::new(WireExpr::Var(0)), Box::new(WireExpr::Var(0)));
        let cot_v_expr = Self::float_lets_binary(num, den, |l, r| {
            WireExpr::Binary("/".to_string(), l, r)
        });

        let v_s2 = Self::shift_debruijn(rhs, 2, 0);
        let d_v_pos = Self::clean_pullback_wrt(&v_s2, &WireExpr::Var(0), target_idx + 2)?;
        let d_u_s1 = d_u.map(|du| Self::shift_debruijn(&du, 1, 0));

        let combined = match (d_u_s1, d_v_pos) {
            (Some(du), Some(dv)) => Some(Self::float_lets_binary(du, dv, WireExpr::Sub)),
            (Some(du), None) => Some(du),
            (None, Some(dv)) => Some(Self::float_lets_unary("-", dv)),
            (None, None) => None,
        };

        Ok(combined.map(|comb| {
            Self::mk_clean_let(rhs.clone(), Self::mk_clean_let(cot_v_expr, comb))
        }))
    }

    fn clean_pullback_wrt(
        expr: &WireExpr,
        cotangent: &WireExpr,
        target_idx: u32,
    ) -> Result<Option<WireExpr>, AdError> {
        match expr {
            WireExpr::Ret(inner) => Self::clean_pullback_wrt(inner, cotangent, target_idx),

            WireExpr::Var(idx) => {
                if *idx == target_idx {
                    Ok(Some(cotangent.clone()))
                } else {
                    Ok(None)
                }
            }

            WireExpr::ConstF64(_)
            | WireExpr::ConstI64(_)
            | WireExpr::ConstU64(_)
            | WireExpr::ConstBool(_)
            | WireExpr::ConstUnit => Ok(None),

            WireExpr::Add(lhs, rhs) => Self::clean_pullback_add(lhs, rhs, cotangent, target_idx),

            WireExpr::Sub(lhs, rhs) => Self::clean_pullback_sub(lhs, rhs, cotangent, target_idx),

            WireExpr::Mul(lhs, rhs) => Self::clean_pullback_mul(lhs, rhs, cotangent, target_idx),

            WireExpr::Binary(op, lhs, rhs) => match op.as_str() {
                "+" => Self::clean_pullback_add(lhs, rhs, cotangent, target_idx),
                "-" => Self::clean_pullback_sub(lhs, rhs, cotangent, target_idx),
                "*" => Self::clean_pullback_mul(lhs, rhs, cotangent, target_idx),
                "/" => Self::clean_pullback_div(lhs, rhs, cotangent, target_idx),
                other => Err(AdError::NonDifferentiableOp {
                    op: format!("binary '{other}'"),
                    location: "ReverseModeAd::synthesize_clean_vjp_func".to_string(),
                }),
            },

            WireExpr::Unary(op, inner) => match op.as_str() {
                "-" => {
                    let d_inner = Self::clean_pullback_wrt(inner, cotangent, target_idx)?;
                    Ok(d_inner.map(|e| Self::float_lets_unary("-", e)))
                }
                "+" => Self::clean_pullback_wrt(inner, cotangent, target_idx),
                other => Err(AdError::NonDifferentiableOp {
                    op: format!("unary '{other}'"),
                    location: "ReverseModeAd::synthesize_clean_vjp_func".to_string(),
                }),
            },

            WireExpr::Gamma(cond, thn, els) => {
                let d_thn = Self::clean_pullback_wrt(thn, cotangent, target_idx)?;
                let d_els = Self::clean_pullback_wrt(els, cotangent, target_idx)?;
                match (d_thn, d_els) {
                    (None, None) => Ok(None),
                    (t, e) => {
                        let zero = WireExpr::ConstF64(0.0f64.to_bits());
                        Ok(Some(WireExpr::Gamma(
                            cond.clone(),
                            Box::new(t.unwrap_or_else(|| zero.clone())),
                            Box::new(e.unwrap_or(zero)),
                        )))
                    }
                }
            }

            WireExpr::Let(binding, body) | WireExpr::LetMut(binding, body) => {
                let cot_in_body = Self::shift_debruijn(cotangent, 1, 0);
                let d_body_direct = Self::clean_pullback_wrt(body, &cot_in_body, target_idx + 1)?;

                if Self::expr_uses_var(binding, target_idx) {
                    if let Some(cot_y) = Self::clean_pullback_wrt(body, &cot_in_body, 0)? {
                        let binding_s2 = Self::shift_debruijn(binding, 2, 0);
                        let d_via_y =
                            Self::clean_pullback_wrt(&binding_s2, &WireExpr::Var(0), target_idx + 2)?;
                        let d_body_s1 =
                            d_body_direct.map(|db| Self::shift_debruijn(&db, 1, 0));
                        let combined =
                            Self::combine_optional_cotangents(d_body_s1, d_via_y, |a, b| {
                                Self::float_lets_binary(a, b, WireExpr::Add)
                            });
                        return Ok(combined.map(|comb| {
                            Self::mk_clean_let(
                                (**binding).clone(),
                                Self::mk_clean_let(cot_y, comb),
                            )
                        }));
                    }
                }

                Ok(d_body_direct.map(|db| Self::mk_clean_let((**binding).clone(), db)))
            }

            WireExpr::Block(stmts) => {
                if let Some(last) = stmts.last() {
                    Self::clean_pullback_wrt(last, cotangent, target_idx)
                } else {
                    Ok(None)
                }
            }

            WireExpr::RegionScope(r, inner) => {
                let d_inner = Self::clean_pullback_wrt(inner, cotangent, target_idx)?;
                Ok(d_inner.map(|d| WireExpr::RegionScope(r.clone(), Box::new(d))))
            }

            WireExpr::Call(callee, args) => {
                let mut total: Option<WireExpr> = None;
                for (i, arg) in args.iter().enumerate() {
                    if Self::expr_uses_var(arg, target_idx) {
                        let mut pb_args = args.clone();
                        pb_args.push(cotangent.clone());
                        let grad_callee = if args.len() == 1 {
                            format!("{callee}__vjp")
                        } else {
                            format!("{callee}__grad_{i}")
                        };
                        let call_cot = WireExpr::Call(grad_callee, pb_args);
                        let d_arg = if matches!(arg, WireExpr::Var(_)) {
                            Self::clean_pullback_wrt(arg, &call_cot, target_idx)?
                        } else {
                            let arg_s1 = Self::shift_debruijn(arg, 1, 0);
                            Self::clean_pullback_wrt(&arg_s1, &WireExpr::Var(0), target_idx + 1)?
                                .map(|body| Self::mk_clean_let(call_cot, body))
                        };
                        if let Some(da) = d_arg {
                            total = Some(match total {
                                None => da,
                                Some(acc) => Self::float_lets_binary(acc, da, WireExpr::Add),
                            });
                        }
                    }
                }
                Ok(total)
            }

            other => Err(AdError::NonDifferentiableOp {
                op: format!("{other:?}"),
                location: "ReverseModeAd::synthesize_clean_vjp_func".to_string(),
            }),
        }
    }
}

/// Source-to-source forward-mode automatic differentiation engine.
pub struct ForwardModeAd;

impl ForwardModeAd {
    /// Synthesizes dual function propagating tangent perturbations alongside primal values.
    pub fn differentiate(func: &WireFunc) -> Result<AdDualFunc, AdError> {
        let primal_func = func.clone();
        let tangent_name = format!("{}_forward_jvp", func.name);

        let mut jvp_params = Vec::new();
        for p in &func.params {
            jvp_params.push(format!("{p}_val"));
            jvp_params.push(format!("{p}_tan"));
        }

        let inner_expr = match &func.body {
            WireExpr::Ret(inner) => inner.as_ref(),
            other => other,
        };

        let (primal_expr, tangent_expr) = Self::synthesize_dual(inner_expr)?;

        // Package dual return as (primal, tangent) pair inside a top-level Ret
        let jvp_body = WireExpr::Ret(Box::new(WireExpr::Call(
            "Pair".to_string(),
            vec![primal_expr, tangent_expr],
        )));

        let adjoint_func = WireFunc::new(
            tangent_name,
            jvp_params,
            format!("({}, {})", func.ret_type, func.ret_type),
            vec!["pure".to_string()],
            jvp_body,
        );

        Ok(AdDualFunc {
            name: func.name.clone(),
            primal_func,
            adjoint_func,
            is_reverse_mode: false,
        })
    }

    /// Rewrites a boolean condition expression into the dual `[p_val, p_tan]` binder scope
    /// without attempting to differentiate discrete predicates (`<=`, `==`, `<`, `&&`, etc.).
    fn rewrite_primal_cond(expr: &WireExpr) -> Result<WireExpr, AdError> {
        match expr {
            WireExpr::Ret(inner) => Self::rewrite_primal_cond(inner),
            WireExpr::FreeVar(name) => Ok(WireExpr::FreeVar(format!("{name}_val"))),
            WireExpr::Var(idx) => Ok(WireExpr::Var(*idx * 2 + 1)),
            WireExpr::ConstF64(_)
            | WireExpr::ConstI64(_)
            | WireExpr::ConstU64(_)
            | WireExpr::ConstBool(_)
            | WireExpr::ConstUnit
            | WireExpr::StringLit(_) => Ok(expr.clone()),
            WireExpr::Add(l, r) => Ok(WireExpr::Add(
                Box::new(Self::rewrite_primal_cond(l)?),
                Box::new(Self::rewrite_primal_cond(r)?),
            )),
            WireExpr::Sub(l, r) => Ok(WireExpr::Sub(
                Box::new(Self::rewrite_primal_cond(l)?),
                Box::new(Self::rewrite_primal_cond(r)?),
            )),
            WireExpr::Mul(l, r) => Ok(WireExpr::Mul(
                Box::new(Self::rewrite_primal_cond(l)?),
                Box::new(Self::rewrite_primal_cond(r)?),
            )),
            WireExpr::Le(l, r) => Ok(WireExpr::Le(
                Box::new(Self::rewrite_primal_cond(l)?),
                Box::new(Self::rewrite_primal_cond(r)?),
            )),
            WireExpr::Eq(l, r) => Ok(WireExpr::Eq(
                Box::new(Self::rewrite_primal_cond(l)?),
                Box::new(Self::rewrite_primal_cond(r)?),
            )),
            WireExpr::Binary(op, l, r) => Ok(WireExpr::Binary(
                op.clone(),
                Box::new(Self::rewrite_primal_cond(l)?),
                Box::new(Self::rewrite_primal_cond(r)?),
            )),
            WireExpr::Unary(op, inner) => Ok(WireExpr::Unary(
                op.clone(),
                Box::new(Self::rewrite_primal_cond(inner)?),
            )),
            WireExpr::Gamma(c, t, e) => Ok(WireExpr::Gamma(
                Box::new(Self::rewrite_primal_cond(c)?),
                Box::new(Self::rewrite_primal_cond(t)?),
                Box::new(Self::rewrite_primal_cond(e)?),
            )),
            WireExpr::Let(binding, body) => {
                let (p_bind, t_bind) = Self::synthesize_dual(binding)?;
                let t_bind_shifted = ReverseModeAd::shift_debruijn(&t_bind, 1, 0);
                let p_body = Self::rewrite_primal_cond(body)?;
                Ok(WireExpr::Let(
                    Box::new(p_bind),
                    Box::new(WireExpr::Let(Box::new(t_bind_shifted), Box::new(p_body))),
                ))
            }
            WireExpr::LetMut(binding, body) => {
                let (p_bind, t_bind) = Self::synthesize_dual(binding)?;
                let t_bind_shifted = ReverseModeAd::shift_debruijn(&t_bind, 1, 0);
                let p_body = Self::rewrite_primal_cond(body)?;
                Ok(WireExpr::LetMut(
                    Box::new(p_bind),
                    Box::new(WireExpr::LetMut(Box::new(t_bind_shifted), Box::new(p_body))),
                ))
            }
            WireExpr::Call(callee, args) => {
                let mut rewritten = Vec::with_capacity(args.len());
                for a in args {
                    rewritten.push(Self::rewrite_primal_cond(a)?);
                }
                Ok(WireExpr::Call(callee.clone(), rewritten))
            }
            WireExpr::FieldAccess(inner, field) => Ok(WireExpr::FieldAccess(
                Box::new(Self::rewrite_primal_cond(inner)?),
                field.clone(),
            )),
            WireExpr::Block(stmts) => {
                let mut rewritten = Vec::with_capacity(stmts.len());
                for s in stmts {
                    rewritten.push(Self::rewrite_primal_cond(s)?);
                }
                Ok(WireExpr::Block(rewritten))
            }
            other => Err(AdError::NonDifferentiableOp {
                op: format!("{other:?}"),
                location: "ForwardModeAd::rewrite_primal_cond".to_string(),
            }),
        }
    }

    /// Synthesizes dual (primal, tangent) expression pair for `expr`.
    /// Guaranteed to never produce nested `WireExpr::Ret` nodes.
    fn synthesize_dual(expr: &WireExpr) -> Result<(WireExpr, WireExpr), AdError> {
        match expr {
            WireExpr::Ret(inner) => Self::synthesize_dual(inner),

            WireExpr::FreeVar(name) => {
                let primal = WireExpr::FreeVar(format!("{name}_val"));
                let tangent = WireExpr::FreeVar(format!("{name}_tan"));
                Ok((primal, tangent))
            }

            WireExpr::Var(idx) => {
                // Parameters `[p_val, p_tan]` and interleaved `Let(p_bind, Let(t_bind, ...))`
                // place `p_tan` at inner index `idx * 2` and `p_val` at outer index `idx * 2 + 1`.
                let primal = WireExpr::Var(*idx * 2 + 1);
                let tangent = WireExpr::Var(*idx * 2);
                Ok((primal, tangent))
            }

            WireExpr::ConstF64(bits) => {
                let primal = WireExpr::ConstF64(*bits);
                let tangent = WireExpr::ConstF64(0);
                Ok((primal, tangent))
            }

            WireExpr::ConstI64(val) => {
                let primal = WireExpr::ConstI64(*val);
                let tangent = WireExpr::ConstI64(0);
                Ok((primal, tangent))
            }

            WireExpr::ConstU64(val) => {
                let primal = WireExpr::ConstU64(*val);
                let tangent = WireExpr::ConstU64(0);
                Ok((primal, tangent))
            }

            WireExpr::ConstBool(b) => {
                let primal = WireExpr::ConstBool(*b);
                let tangent = WireExpr::ConstBool(false);
                Ok((primal, tangent))
            }

            WireExpr::ConstUnit => Ok((WireExpr::ConstUnit, WireExpr::ConstUnit)),

            WireExpr::Add(lhs, rhs) => Self::dual_add(lhs, rhs),

            WireExpr::Sub(lhs, rhs) => Self::dual_sub(lhs, rhs),

            WireExpr::Mul(lhs, rhs) => Self::dual_mul(lhs, rhs),

            WireExpr::Binary(op, lhs, rhs) => match op.as_str() {
                "+" => Self::dual_add(lhs, rhs),
                "-" => Self::dual_sub(lhs, rhs),
                "*" => Self::dual_mul(lhs, rhs),
                "/" => Self::dual_div(lhs, rhs),
                other => Err(AdError::NonDifferentiableOp {
                    op: format!("binary '{other}'"),
                    location: "ForwardModeAd::synthesize_dual".to_string(),
                }),
            },

            WireExpr::Unary(op, inner) => match op.as_str() {
                "-" => {
                    let (u, u_tan) = Self::synthesize_dual(inner)?;
                    Ok((
                        WireExpr::Unary("-".to_string(), Box::new(u)),
                        WireExpr::Unary("-".to_string(), Box::new(u_tan)),
                    ))
                }
                "+" => Self::synthesize_dual(inner),
                other => Err(AdError::NonDifferentiableOp {
                    op: format!("unary '{other}'"),
                    location: "ForwardModeAd::synthesize_dual".to_string(),
                }),
            },

            WireExpr::Gamma(cond, thn, els) => {
                let p_cond = Self::rewrite_primal_cond(cond)?;
                let (p_thn, t_thn) = Self::synthesize_dual(thn)?;
                let (p_els, t_els) = Self::synthesize_dual(els)?;
                let primal = WireExpr::Gamma(
                    Box::new(p_cond.clone()),
                    Box::new(p_thn),
                    Box::new(p_els),
                );
                let tangent = WireExpr::Gamma(Box::new(p_cond), Box::new(t_thn), Box::new(t_els));
                Ok((primal, tangent))
            }

            WireExpr::DialectOp {
                dialect,
                op,
                args,
                attrs,
            } => {
                let mut primal_args = Vec::with_capacity(args.len());
                let mut tangent_args = Vec::with_capacity(args.len());
                for a in args {
                    let (p, t) = Self::synthesize_dual(a)?;
                    primal_args.push(p);
                    tangent_args.push(t);
                }

                let primal = WireExpr::DialectOp {
                    dialect: dialect.clone(),
                    op: op.clone(),
                    args: primal_args.clone(),
                    attrs: attrs.clone(),
                };

                let mut jvp_args = primal_args;
                jvp_args.extend(tangent_args);

                let tangent = WireExpr::DialectOp {
                    dialect: dialect.clone(),
                    op: format!("{op}_jvp"),
                    args: jvp_args,
                    attrs: attrs.clone(),
                };

                Ok((primal, tangent))
            }

            WireExpr::Let(binding, body) => {
                let (p_bind, t_bind) = Self::synthesize_dual(binding)?;
                let (p_body, t_body) = Self::synthesize_dual(body)?;
                let t_bind_shifted = ReverseModeAd::shift_debruijn(&t_bind, 1, 0);
                let primal = WireExpr::Let(
                    Box::new(p_bind.clone()),
                    Box::new(WireExpr::Let(
                        Box::new(t_bind_shifted.clone()),
                        Box::new(p_body),
                    )),
                );
                let tangent = WireExpr::Let(
                    Box::new(p_bind),
                    Box::new(WireExpr::Let(Box::new(t_bind_shifted), Box::new(t_body))),
                );
                Ok((primal, tangent))
            }

            WireExpr::LetMut(binding, body) => {
                let (p_bind, t_bind) = Self::synthesize_dual(binding)?;
                let (p_body, t_body) = Self::synthesize_dual(body)?;
                let t_bind_shifted = ReverseModeAd::shift_debruijn(&t_bind, 1, 0);
                let primal = WireExpr::LetMut(
                    Box::new(p_bind.clone()),
                    Box::new(WireExpr::LetMut(
                        Box::new(t_bind_shifted.clone()),
                        Box::new(p_body),
                    )),
                );
                let tangent = WireExpr::LetMut(
                    Box::new(p_bind),
                    Box::new(WireExpr::LetMut(Box::new(t_bind_shifted), Box::new(t_body))),
                );
                Ok((primal, tangent))
            }

            WireExpr::Call(callee, args) => {
                let mut primal_args = Vec::with_capacity(args.len());
                let mut tangent_args = Vec::with_capacity(args.len());
                for a in args {
                    let (p, t) = Self::synthesize_dual(a)?;
                    primal_args.push(p);
                    tangent_args.push(t);
                }
                let primal = WireExpr::Call(callee.clone(), primal_args.clone());
                let mut jvp_args = primal_args;
                jvp_args.extend(tangent_args);
                let tangent = WireExpr::Call(format!("{callee}_forward_jvp"), jvp_args);
                Ok((primal, tangent))
            }

            WireExpr::Block(stmts) => {
                if let Some(last) = stmts.last() {
                    Self::synthesize_dual(last)
                } else {
                    Ok((WireExpr::ConstUnit, WireExpr::ConstUnit))
                }
            }

            WireExpr::RegionScope(r, inner) => {
                let (p_inner, t_inner) = Self::synthesize_dual(inner)?;
                Ok((
                    WireExpr::RegionScope(r.clone(), Box::new(p_inner)),
                    WireExpr::RegionScope(r.clone(), Box::new(t_inner)),
                ))
            }

            other => Err(AdError::NonDifferentiableOp {
                op: format!("{other:?}"),
                location: "ForwardModeAd::synthesize_dual".to_string(),
            }),
        }
    }

    fn dual_add(lhs: &WireExpr, rhs: &WireExpr) -> Result<(WireExpr, WireExpr), AdError> {
        let (u, u_tan) = Self::synthesize_dual(lhs)?;
        let (v, v_tan) = Self::synthesize_dual(rhs)?;
        let primal = WireExpr::Add(Box::new(u), Box::new(v));
        let tangent = WireExpr::Add(Box::new(u_tan), Box::new(v_tan));
        Ok((primal, tangent))
    }

    fn dual_sub(lhs: &WireExpr, rhs: &WireExpr) -> Result<(WireExpr, WireExpr), AdError> {
        let (u, u_tan) = Self::synthesize_dual(lhs)?;
        let (v, v_tan) = Self::synthesize_dual(rhs)?;
        let primal = WireExpr::Sub(Box::new(u), Box::new(v));
        let tangent = WireExpr::Sub(Box::new(u_tan), Box::new(v_tan));
        Ok((primal, tangent))
    }

    fn dual_mul(lhs: &WireExpr, rhs: &WireExpr) -> Result<(WireExpr, WireExpr), AdError> {
        let (u, u_tan) = Self::synthesize_dual(lhs)?;
        let (v, v_tan) = Self::synthesize_dual(rhs)?;
        let primal = WireExpr::Mul(Box::new(u.clone()), Box::new(v.clone()));
        // Product rule: d(u * v) = u * v_tan + u_tan * v
        let tangent = WireExpr::Add(
            Box::new(WireExpr::Mul(Box::new(u), Box::new(v_tan))),
            Box::new(WireExpr::Mul(Box::new(u_tan), Box::new(v))),
        );
        Ok((primal, tangent))
    }

    fn dual_div(lhs: &WireExpr, rhs: &WireExpr) -> Result<(WireExpr, WireExpr), AdError> {
        let (u, u_tan) = Self::synthesize_dual(lhs)?;
        let (v, v_tan) = Self::synthesize_dual(rhs)?;
        let primal = WireExpr::Binary("/".to_string(), Box::new(u.clone()), Box::new(v.clone()));
        // Quotient rule: d(u / v) = (u_tan * v - u * v_tan) / (v * v)
        let numer = WireExpr::Sub(
            Box::new(WireExpr::Mul(Box::new(u_tan), Box::new(v.clone()))),
            Box::new(WireExpr::Mul(Box::new(u), Box::new(v_tan))),
        );
        let denom = WireExpr::Mul(Box::new(v.clone()), Box::new(v));
        let tangent = WireExpr::Binary("/".to_string(), Box::new(numer), Box::new(denom));
        Ok((primal, tangent))
    }
}

/// Evaluates a scalar arithmetic WireExpr under a variable environment.
pub fn eval_scalar_wire_expr(
    expr: &WireExpr,
    env: &BTreeMap<String, f64>,
) -> Result<f64, AdError> {
    let mut stack = Vec::new();
    if ReverseModeAd::has_free_debruijn(expr, 0) && env.contains_key("d_out") {
        for (k, v) in env {
            if k != "d_out" {
                stack.push(*v);
            }
        }
        if let Some(d_out) = env.get("d_out") {
            stack.push(*d_out);
        }
    }
    eval_scalar_wire_expr_with_stack(expr, env, &mut stack)
}

/// Evaluates a scalar `WireFunc` given positional argument values in declaration order.
pub fn eval_scalar_wire_func(func: &WireFunc, args: &[f64]) -> Result<f64, AdError> {
    if args.len() != func.params.len() {
        return Err(AdError::ShapeMismatch {
            expected: vec![func.params.len()],
            actual: vec![args.len()],
        });
    }
    let mut env = BTreeMap::new();
    let mut stack = Vec::with_capacity(args.len());
    for (p, &v) in func.params.iter().zip(args.iter()) {
        env.insert(p.clone(), v);
        stack.push(v);
    }
    eval_scalar_wire_expr_with_stack(&func.body, &env, &mut stack)
}

fn eval_bool_wire_expr_with_stack(
    expr: &WireExpr,
    env: &BTreeMap<String, f64>,
    stack: &mut Vec<f64>,
) -> Result<bool, AdError> {
    match expr {
        WireExpr::ConstBool(b) => Ok(*b),
        WireExpr::Le(l, r) => {
            let lv = eval_scalar_wire_expr_with_stack(l, env, stack)?;
            let rv = eval_scalar_wire_expr_with_stack(r, env, stack)?;
            Ok(lv <= rv)
        }
        WireExpr::Eq(l, r) => {
            let lv = eval_scalar_wire_expr_with_stack(l, env, stack)?;
            let rv = eval_scalar_wire_expr_with_stack(r, env, stack)?;
            Ok(lv == rv)
        }
        WireExpr::Binary(op, l, r) => match op.as_str() {
            "&&" => Ok(eval_bool_wire_expr_with_stack(l, env, stack)?
                && eval_bool_wire_expr_with_stack(r, env, stack)?),
            "||" => Ok(eval_bool_wire_expr_with_stack(l, env, stack)?
                || eval_bool_wire_expr_with_stack(r, env, stack)?),
            "<" => {
                let lv = eval_scalar_wire_expr_with_stack(l, env, stack)?;
                let rv = eval_scalar_wire_expr_with_stack(r, env, stack)?;
                Ok(lv < rv)
            }
            "<=" => {
                let lv = eval_scalar_wire_expr_with_stack(l, env, stack)?;
                let rv = eval_scalar_wire_expr_with_stack(r, env, stack)?;
                Ok(lv <= rv)
            }
            ">" => {
                let lv = eval_scalar_wire_expr_with_stack(l, env, stack)?;
                let rv = eval_scalar_wire_expr_with_stack(r, env, stack)?;
                Ok(lv > rv)
            }
            ">=" => {
                let lv = eval_scalar_wire_expr_with_stack(l, env, stack)?;
                let rv = eval_scalar_wire_expr_with_stack(r, env, stack)?;
                Ok(lv >= rv)
            }
            "==" => {
                let lv = eval_scalar_wire_expr_with_stack(l, env, stack)?;
                let rv = eval_scalar_wire_expr_with_stack(r, env, stack)?;
                Ok(lv == rv)
            }
            "!=" => {
                let lv = eval_scalar_wire_expr_with_stack(l, env, stack)?;
                let rv = eval_scalar_wire_expr_with_stack(r, env, stack)?;
                Ok(lv != rv)
            }
            other => Err(AdError::NonDifferentiableOp {
                op: format!("boolean binary '{other}'"),
                location: "eval_bool_wire_expr".to_string(),
            }),
        },
        WireExpr::Unary(op, inner) if op == "!" || op == "not" => {
            Ok(!eval_bool_wire_expr_with_stack(inner, env, stack)?)
        }
        WireExpr::Let(binding, body) | WireExpr::LetMut(binding, body) => {
            let val = eval_scalar_wire_expr_with_stack(binding, env, stack)?;
            stack.push(val);
            let res = eval_bool_wire_expr_with_stack(body, env, stack);
            stack.pop();
            res
        }
        WireExpr::Gamma(c, t, e) => {
            if eval_bool_wire_expr_with_stack(c, env, stack)? {
                eval_bool_wire_expr_with_stack(t, env, stack)
            } else {
                eval_bool_wire_expr_with_stack(e, env, stack)
            }
        }
        other => {
            let v = eval_scalar_wire_expr_with_stack(other, env, stack)?;
            Ok(v != 0.0)
        }
    }
}

fn eval_scalar_wire_expr_with_stack(
    expr: &WireExpr,
    env: &BTreeMap<String, f64>,
    stack: &mut Vec<f64>,
) -> Result<f64, AdError> {
    match expr {
        WireExpr::ConstF64(bits) => Ok(f64::from_bits(*bits)),
        WireExpr::ConstI64(val) => Ok(*val as f64),
        WireExpr::ConstU64(val) => Ok(*val as f64),
        WireExpr::FreeVar(name) => env.get(name).copied().ok_or_else(|| {
            AdError::FunctionNotFound(format!("Unbound variable '{name}' in expression"))
        }),
        WireExpr::Var(idx) => stack
            .iter()
            .rev()
            .nth(*idx as usize)
            .copied()
            .ok_or_else(|| {
                AdError::FunctionNotFound(format!("Unbound de Bruijn variable Var({idx})"))
            }),
        WireExpr::Add(lhs, rhs) => {
            let l = eval_scalar_wire_expr_with_stack(lhs, env, stack)?;
            let r = eval_scalar_wire_expr_with_stack(rhs, env, stack)?;
            Ok(l + r)
        }
        WireExpr::Sub(lhs, rhs) => {
            let l = eval_scalar_wire_expr_with_stack(lhs, env, stack)?;
            let r = eval_scalar_wire_expr_with_stack(rhs, env, stack)?;
            Ok(l - r)
        }
        WireExpr::Mul(lhs, rhs) => {
            let l = eval_scalar_wire_expr_with_stack(lhs, env, stack)?;
            let r = eval_scalar_wire_expr_with_stack(rhs, env, stack)?;
            Ok(l * r)
        }
        WireExpr::Binary(op, lhs, rhs) => {
            let l = eval_scalar_wire_expr_with_stack(lhs, env, stack)?;
            let r = eval_scalar_wire_expr_with_stack(rhs, env, stack)?;
            match op.as_str() {
                "+" => Ok(l + r),
                "-" => Ok(l - r),
                "*" => Ok(l * r),
                "/" => {
                    if r == 0.0 {
                        return Err(AdError::Singularity {
                            op: "division by zero".to_string(),
                        });
                    }
                    let q = l / r;
                    if !q.is_finite() {
                        return Err(AdError::Singularity {
                            op: "non-finite quotient".to_string(),
                        });
                    }
                    Ok(q)
                }
                other => Err(AdError::NonDifferentiableOp {
                    op: format!("binary '{other}'"),
                    location: "eval_scalar_wire_expr".to_string(),
                }),
            }
        }
        WireExpr::Unary(op, inner) => {
            let v = eval_scalar_wire_expr_with_stack(inner, env, stack)?;
            match op.as_str() {
                "-" => Ok(-v),
                "+" => Ok(v),
                other => Err(AdError::NonDifferentiableOp {
                    op: format!("unary '{other}'"),
                    location: "eval_scalar_wire_expr".to_string(),
                }),
            }
        }
        WireExpr::Gamma(cond, thn, els) => {
            if eval_bool_wire_expr_with_stack(cond, env, stack)? {
                eval_scalar_wire_expr_with_stack(thn, env, stack)
            } else {
                eval_scalar_wire_expr_with_stack(els, env, stack)
            }
        }
        WireExpr::Ret(inner) => eval_scalar_wire_expr_with_stack(inner, env, stack),
        WireExpr::Let(binding, body) | WireExpr::LetMut(binding, body) => {
            let val = eval_scalar_wire_expr_with_stack(binding, env, stack)?;
            stack.push(val);
            let res = eval_scalar_wire_expr_with_stack(body, env, stack);
            stack.pop();
            res
        }
        WireExpr::DropReuse(idx) => {
            if (*idx as usize) >= stack.len() {
                return Err(AdError::FunctionNotFound(format!(
                    "Unbound de Bruijn variable DropReuse({idx})"
                )));
            }
            Ok(0.0)
        }
        WireExpr::Reuse(tok_idx, _, args) => {
            if (*tok_idx as usize) >= stack.len() {
                return Err(AdError::FunctionNotFound(format!(
                    "Unbound de Bruijn variable Reuse({tok_idx})"
                )));
            }
            if args.is_empty() {
                Ok(0.0)
            } else if args.len() == 1 {
                eval_scalar_wire_expr_with_stack(&args[0], env, stack)
            } else {
                let mut sum = 0.0;
                for a in args {
                    sum += eval_scalar_wire_expr_with_stack(a, env, stack)?;
                }
                Ok(sum)
            }
        }
        WireExpr::DialectOp { dialect, op, .. }
            if dialect == "autodiff" && op.starts_with("ctor_") =>
        {
            Ok(0.0)
        }
        WireExpr::Call(callee, args) => {
            if callee == "Pair" && args.len() >= 2 {
                eval_scalar_wire_expr_with_stack(&args[1], env, stack)
            } else if !args.is_empty() {
                eval_scalar_wire_expr_with_stack(&args[0], env, stack)
            } else {
                Ok(0.0)
            }
        }
        WireExpr::Block(stmts) => {
            let mut last = 0.0;
            for s in stmts {
                last = eval_scalar_wire_expr_with_stack(s, env, stack)?;
            }
            Ok(last)
        }
        WireExpr::RegionScope(_, inner) => eval_scalar_wire_expr_with_stack(inner, env, stack),
        other => Err(AdError::NonDifferentiableOp {
            op: format!("{other:?}"),
            location: "eval_scalar_wire_expr".to_string(),
        }),
    }
}

/// Evaluates a dual number WireExpr returning (primal, tangent).
pub fn eval_dual_wire_expr(
    expr: &WireExpr,
    env: &BTreeMap<String, f64>,
) -> Result<(f64, f64), AdError> {
    let mut base_stack = Vec::new();
    if ReverseModeAd::has_free_debruijn(expr, 0) && !env.is_empty() {
        for (k, p_val) in env {
            if let Some(stem) = k.strip_suffix("_val") {
                if let Some(&t_val) = env.get(&format!("{stem}_tan")) {
                    base_stack.push(*p_val);
                    base_stack.push(t_val);
                }
            }
        }
    }
    eval_dual_wire_expr_with_stack(expr, env, &mut base_stack)
}

/// Evaluates a forward-mode dual `WireFunc` given positional `[p0_val, p0_tan, ...]` arguments.
pub fn eval_dual_wire_func(func: &WireFunc, args: &[f64]) -> Result<(f64, f64), AdError> {
    if args.len() != func.params.len() {
        return Err(AdError::ShapeMismatch {
            expected: vec![func.params.len()],
            actual: vec![args.len()],
        });
    }
    let mut env = BTreeMap::new();
    let mut stack = Vec::with_capacity(args.len());
    for (p, &v) in func.params.iter().zip(args.iter()) {
        env.insert(p.clone(), v);
        stack.push(v);
    }
    eval_dual_wire_expr_with_stack(&func.body, &env, &mut stack)
}

fn eval_dual_wire_expr_with_stack(
    expr: &WireExpr,
    env: &BTreeMap<String, f64>,
    stack: &mut Vec<f64>,
) -> Result<(f64, f64), AdError> {
    match expr {
        WireExpr::Ret(inner) => eval_dual_wire_expr_with_stack(inner, env, stack),
        WireExpr::Call(callee, args) if callee == "Pair" && args.len() >= 2 => {
            let mut s0 = stack.clone();
            let mut s1 = stack.clone();
            let primal = eval_scalar_wire_expr_with_stack(&args[0], env, &mut s0)?;
            let tangent = eval_scalar_wire_expr_with_stack(&args[1], env, &mut s1)?;
            Ok((primal, tangent))
        }
        other => {
            let val = eval_scalar_wire_expr_with_stack(other, env, stack)?;
            Ok((val, 0.0))
        }
    }
}

/// Central finite difference gradient verifier.
pub struct FiniteDifferenceVerifier;

impl FiniteDifferenceVerifier {
    pub const DEFAULT_EPSILON: f64 = 1e-5;
    pub const DEFAULT_TOLERANCE_F64: f64 = 1e-6;
    pub const DEFAULT_TOLERANCE_F32: f64 = 1e-4;

    /// Verifies analytical gradient of a scalar-valued function f: R^N -> R against central differences.
    pub fn verify_scalar_function<F>(
        f: F,
        x: &[f64],
        analytical_grad: &[f64],
        epsilon: f64,
        tolerance: f64,
    ) -> Result<NumericalVerificationReport, AdError>
    where
        F: Fn(&[f64]) -> f64,
    {
        if x.len() != analytical_grad.len() {
            return Err(AdError::ShapeMismatch {
                expected: vec![x.len()],
                actual: vec![analytical_grad.len()],
            });
        }

        let n = x.len();
        let mut x_mut = x.to_vec();
        let mut max_abs_error = 0.0;
        let mut max_rel_error = 0.0;
        let mut worst_idx = 0;
        let mut worst_ana = 0.0;
        let mut worst_num = 0.0;

        for i in 0..n {
            let orig = x_mut[i];

            // f(x + eps)
            x_mut[i] = orig + epsilon;
            let f_plus = f(&x_mut);

            // f(x - eps)
            x_mut[i] = orig - epsilon;
            let f_minus = f(&x_mut);

            // Restore
            x_mut[i] = orig;

            let numerical_grad = (f_plus - f_minus) / (2.0 * epsilon);
            let ana_grad = analytical_grad[i];

            let abs_err = (ana_grad - numerical_grad).abs();
            let denom = ana_grad.abs().max(numerical_grad.abs()).max(1.0);
            let rel_err = abs_err / denom;

            if rel_err > max_rel_error {
                max_rel_error = rel_err;
                max_abs_error = abs_err;
                worst_idx = i;
                worst_ana = ana_grad;
                worst_num = numerical_grad;
            }
        }

        let passed = max_rel_error <= tolerance;
        let report = NumericalVerificationReport {
            max_abs_error,
            max_rel_error,
            tolerance,
            elements_checked: n,
            passed,
            worst_element_idx: worst_idx,
            analytical_val: worst_ana,
            numerical_val: worst_num,
        };

        if !passed {
            return Err(AdError::GradientMismatch {
                max_error: max_rel_error,
                tolerance,
                index: worst_idx,
                analytical: worst_ana,
                numerical: worst_num,
            });
        }

        Ok(report)
    }

    /// Verifies analytical gradient of a tensor operation under directional projection v^T f(x).
    pub fn verify_tensor_function<F>(
        f: F,
        x: &DenseTensor<f64>,
        analytical_grad: &DenseTensor<f64>,
        epsilon: f64,
        tolerance: f64,
    ) -> Result<NumericalVerificationReport, AdError>
    where
        F: Fn(&DenseTensor<f64>) -> f64,
    {
        Self::verify_scalar_function(
            |flat_x| {
                let tensor_x = DenseTensor {
                    shape: x.shape.clone(),
                    strides: x.strides.clone(),
                    data: flat_x.to_vec(),
                };
                f(&tensor_x)
            },
            &x.data,
            &analytical_grad.data,
            epsilon,
            tolerance,
        )
    }
}

/// Analytical VJP for 2D Matrix Multiplication: Z = X Y.
/// Given cotangent bar_Z, returns (bar_X, bar_Y) where:
/// bar_X = bar_Z Y^T
/// bar_Y = X^T bar_Z
pub fn vjp_matmul_2d(
    x: &DenseTensor<f64>,
    y: &DenseTensor<f64>,
    cotangent: &DenseTensor<f64>,
) -> Result<(DenseTensor<f64>, DenseTensor<f64>), AdError> {
    if x.rank() != 2 || y.rank() != 2 || cotangent.rank() != 2 {
        return Err(AdError::ShapeMismatch {
            expected: vec![2, 2, 2],
            actual: vec![x.rank(), y.rank(), cotangent.rank()],
        });
    }

    // Y^T
    let y_t = y.transpose(&[1, 0]).map_err(|_| AdError::ShapeMismatch {
        expected: vec![y.shape[1], y.shape[0]],
        actual: y.shape.clone(),
    })?;
    let bar_x = cotangent.matmul(&y_t).map_err(|_| AdError::ShapeMismatch {
        expected: x.shape.clone(),
        actual: cotangent.shape.clone(),
    })?;

    // X^T
    let x_t = x.transpose(&[1, 0]).map_err(|_| AdError::ShapeMismatch {
        expected: vec![x.shape[1], x.shape[0]],
        actual: x.shape.clone(),
    })?;
    let bar_y = x_t.matmul(cotangent).map_err(|_| AdError::ShapeMismatch {
        expected: y.shape.clone(),
        actual: cotangent.shape.clone(),
    })?;

    Ok((bar_x, bar_y))
}

/// Analytical VJP for Softmax along the last dimension:
/// For each row: bar_x_i = s_i (bar_s_i - sum_k bar_s_k s_k)
pub fn vjp_softmax_last_dim(
    softmax_out: &DenseTensor<f64>,
    cotangent: &DenseTensor<f64>,
) -> Result<DenseTensor<f64>, AdError> {
    if softmax_out.shape != cotangent.shape {
        return Err(AdError::ShapeMismatch {
            expected: softmax_out.shape.clone(),
            actual: cotangent.shape.clone(),
        });
    }

    let rank = softmax_out.rank();
    if rank == 0 {
        return Err(AdError::ShapeMismatch {
            expected: vec![1],
            actual: vec![0],
        });
    }

    let d = softmax_out.shape[rank - 1];
    let num_rows = softmax_out.data.len() / d;
    let mut bar_in = vec![0.0f64; softmax_out.data.len()];

    for r in 0..num_rows {
        let offset = r * d;
        let s_row = &softmax_out.data[offset..offset + d];
        let bar_s_row = &cotangent.data[offset..offset + d];

        // sum_k bar_s_k * s_k
        let dot: f64 = s_row.iter().zip(bar_s_row.iter()).map(|(&s, &bs)| s * bs).sum();

        for i in 0..d {
            bar_in[offset + i] = s_row[i] * (bar_s_row[i] - dot);
        }
    }

    DenseTensor::from_vec(softmax_out.shape.clone(), bar_in).map_err(|_| AdError::ShapeMismatch {
        expected: softmax_out.shape.clone(),
        actual: vec![],
    })
}

/// Gradients (bar_Q, bar_K, bar_V) returned from attention VJP.
pub type AttentionGradients = (DenseTensor<f64>, DenseTensor<f64>, DenseTensor<f64>);

/// Analytical VJP for Scaled Dot-Product Attention:
/// Attention(Q, K, V) = Softmax(Q K^T * scale) V
/// Given Q, K, V [B, S, D] and cotangent bar_O [B, S, D]:
/// Returns (bar_Q, bar_K, bar_V).
pub fn vjp_scaled_dot_product_attention(
    q: &DenseTensor<f64>,
    k: &DenseTensor<f64>,
    v: &DenseTensor<f64>,
    scale: f64,
    cotangent: &DenseTensor<f64>,
) -> Result<AttentionGradients, AdError> {
    if q.rank() != 3 || k.rank() != 3 || v.rank() != 3 || cotangent.rank() != 3 {
        return Err(AdError::ShapeMismatch {
            expected: vec![3, 3, 3, 3],
            actual: vec![q.rank(), k.rank(), v.rank(), cotangent.rank()],
        });
    }

    // 1. Forward activations
    let k_t = k.transpose(&[0, 2, 1]).map_err(|_| AdError::Singularity {
        op: "transpose_k".into(),
    })?;
    let scores = q.matmul(&k_t).map_err(|_| AdError::Singularity {
        op: "scores_matmul".into(),
    })?;
    let scaled_scores = scores.scale(scale);
    let weights = scaled_scores.softmax(2).map_err(|_| AdError::Singularity {
        op: "softmax_weights".into(),
    })?;

    // 2. bar_V = W^T * bar_O
    let weights_t = weights.transpose(&[0, 2, 1]).map_err(|_| AdError::Singularity {
        op: "transpose_w".into(),
    })?;
    let bar_v = weights_t.matmul(cotangent).map_err(|_| AdError::Singularity {
        op: "matmul_bar_v".into(),
    })?;

    // 3. bar_W = bar_O * V^T
    let v_t = v.transpose(&[0, 2, 1]).map_err(|_| AdError::Singularity {
        op: "transpose_v".into(),
    })?;
    let bar_w = cotangent.matmul(&v_t).map_err(|_| AdError::Singularity {
        op: "matmul_bar_w".into(),
    })?;

    // 4. bar_A = Softmax VJP on bar_W
    let bar_a = vjp_softmax_last_dim(&weights, &bar_w)?;

    // 5. bar_Scores = bar_A * scale
    let bar_scores = bar_a.scale(scale);

    // 6. bar_Q = bar_Scores * K
    let bar_q = bar_scores.matmul(k).map_err(|_| AdError::Singularity {
        op: "matmul_bar_q".into(),
    })?;

    // 7. bar_K = (bar_Scores)^T * Q
    let bar_scores_t = bar_scores.transpose(&[0, 2, 1]).map_err(|_| AdError::Singularity {
        op: "transpose_bar_scores".into(),
    })?;
    let bar_k = bar_scores_t.matmul(q).map_err(|_| AdError::Singularity {
        op: "matmul_bar_k".into(),
    })?;

    Ok((bar_q, bar_k, bar_v))
}

/// Analytical VJP for RMSNorm over the last dimension:
/// `y_i = (x_i / sqrt(mean(x^2) + eps)) * weight_i`.
/// Returns `(d_x, d_weight)`.
pub fn vjp_rms_norm_last_dim(
    x: &DenseTensor<f64>,
    weight: &DenseTensor<f64>,
    d_out: &DenseTensor<f64>,
    eps: f64,
) -> Result<(DenseTensor<f64>, DenseTensor<f64>), AdError> {
    if x.rank() == 0 {
        return Err(AdError::ShapeMismatch {
            expected: vec![1],
            actual: vec![0],
        });
    }
    if x.shape != d_out.shape {
        return Err(AdError::InvalidCotangentShape {
            expected: x.shape.clone(),
            actual: d_out.shape.clone(),
        });
    }
    if weight.rank() != 1 {
        return Err(AdError::ShapeMismatch {
            expected: vec![x.shape[x.rank() - 1]],
            actual: weight.shape.clone(),
        });
    }
    let d = x.shape[x.rank() - 1];
    if weight.shape[0] != d {
        return Err(AdError::ShapeMismatch {
            expected: vec![d],
            actual: weight.shape.clone(),
        });
    }
    if !eps.is_finite() || eps <= 0.0 {
        return Err(AdError::Singularity {
            op: format!("vjp_rms_norm_last_dim: invalid epsilon {eps:?}"),
        });
    }

    let x_flat = x.to_contiguous_vec().map_err(|_| AdError::ShapeMismatch {
        expected: x.shape.clone(),
        actual: vec![x.data.len()],
    })?;
    let w_flat = weight
        .to_contiguous_vec()
        .map_err(|_| AdError::ShapeMismatch {
            expected: weight.shape.clone(),
            actual: vec![weight.data.len()],
        })?;
    let g_flat = d_out
        .to_contiguous_vec()
        .map_err(|_| AdError::InvalidCotangentShape {
            expected: x.shape.clone(),
            actual: vec![d_out.data.len()],
        })?;

    if x_flat.is_empty() || d == 0 {
        let dx = DenseTensor::from_vec(x.shape.clone(), Vec::new()).map_err(|_| {
            AdError::ShapeMismatch {
                expected: x.shape.clone(),
                actual: vec![],
            }
        })?;
        let dw = DenseTensor::zeros(weight.shape.clone());
        return Ok((dx, dw));
    }

    let num_rows = x_flat.len() / d;
    let d_f64 = d as f64;
    let mut d_x_data = vec![0.0f64; x_flat.len()];
    let mut d_w_data = vec![0.0f64; d];
    let mut x_hat_buf = vec![0.0f64; d];

    for r in 0..num_rows {
        let base = r * d;
        let row = &x_flat[base..base + d];
        let g_row = &g_flat[base..base + d];

        let max_abs = row.iter().fold(0.0f64, |acc, &v| acc.max(v.abs()));
        let rrms = if max_abs > 1e150 && max_abs.is_finite() {
            let inv_m = 1.0 / max_abs;
            let mut sum_sq_scaled = 0.0f64;
            for &val in row {
                let s = val * inv_m;
                sum_sq_scaled += s * s;
            }
            let denom_scaled = (sum_sq_scaled / d_f64 + eps * inv_m * inv_m).sqrt();
            for (i, &val) in row.iter().enumerate() {
                x_hat_buf[i] = (val * inv_m) / denom_scaled;
            }
            inv_m / denom_scaled
        } else {
            let mut sum_sq = 0.0f64;
            for &val in row {
                sum_sq += val * val;
            }
            let inv_rms = (sum_sq / d_f64 + eps).sqrt().recip();
            for (i, &val) in row.iter().enumerate() {
                x_hat_buf[i] = val * inv_rms;
            }
            inv_rms
        };

        let mut dot_u_xhat = 0.0f64;
        for i in 0..d {
            let x_hat = x_hat_buf[i];
            let g_i = g_row[i];
            d_w_data[i] += g_i * x_hat;
            dot_u_xhat += (g_i * w_flat[i]) * x_hat;
        }
        let mean_u_xhat = dot_u_xhat / d_f64;

        for i in 0..d {
            let u_i = g_row[i] * w_flat[i];
            d_x_data[base + i] = rrms * (u_i - x_hat_buf[i] * mean_u_xhat);
        }
    }

    let d_x = DenseTensor::from_vec(x.shape.clone(), d_x_data).map_err(|_| {
        AdError::ShapeMismatch {
            expected: x.shape.clone(),
            actual: vec![],
        }
    })?;
    let d_w = DenseTensor::from_vec(vec![d], d_w_data).map_err(|_| AdError::ShapeMismatch {
        expected: vec![d],
        actual: vec![],
    })?;

    Ok((d_x, d_w))
}

/// Analytical VJP for SwiGLU: `y = (gate * sigmoid(gate)) * up`.
/// Returns `(d_gate, d_up)` using branch-guarded overflow-safe sigmoid.
pub fn vjp_swiglu(
    gate: &DenseTensor<f64>,
    up: &DenseTensor<f64>,
    d_out: &DenseTensor<f64>,
) -> Result<(DenseTensor<f64>, DenseTensor<f64>), AdError> {
    if gate.shape != up.shape {
        return Err(AdError::ShapeMismatch {
            expected: gate.shape.clone(),
            actual: up.shape.clone(),
        });
    }
    if d_out.shape != gate.shape {
        return Err(AdError::InvalidCotangentShape {
            expected: gate.shape.clone(),
            actual: d_out.shape.clone(),
        });
    }

    let g_flat = gate
        .to_contiguous_vec()
        .map_err(|_| AdError::ShapeMismatch {
            expected: gate.shape.clone(),
            actual: vec![gate.data.len()],
        })?;
    let u_flat = up.to_contiguous_vec().map_err(|_| AdError::ShapeMismatch {
        expected: up.shape.clone(),
        actual: vec![up.data.len()],
    })?;
    let dy_flat = d_out
        .to_contiguous_vec()
        .map_err(|_| AdError::InvalidCotangentShape {
            expected: gate.shape.clone(),
            actual: vec![d_out.data.len()],
        })?;

    let mut d_gate_data = Vec::with_capacity(g_flat.len());
    let mut d_up_data = Vec::with_capacity(g_flat.len());

    for ((&g, &u), &dy) in g_flat.iter().zip(u_flat.iter()).zip(dy_flat.iter()) {
        let sig = stable_sigmoid_f64(g);
        let silu = g * sig;
        let d_silu = if sig == 0.0 {
            0.0
        } else if sig == 1.0 {
            1.0
        } else {
            sig * (1.0 + g * (1.0 - sig))
        };
        d_up_data.push(dy * silu);
        d_gate_data.push(dy * u * d_silu);
    }

    let d_gate = DenseTensor::from_vec(gate.shape.clone(), d_gate_data).map_err(|_| {
        AdError::ShapeMismatch {
            expected: gate.shape.clone(),
            actual: vec![],
        }
    })?;
    let d_up = DenseTensor::from_vec(up.shape.clone(), d_up_data).map_err(|_| {
        AdError::ShapeMismatch {
            expected: up.shape.clone(),
            actual: vec![],
        }
    })?;

    Ok((d_gate, d_up))
}

/// Gradients `(d_x, d_weight, d_bias)` returned from 2D `nn.Linear` VJP.
pub type LinearGradients = (
    DenseTensor<f64>,
    DenseTensor<f64>,
    Option<DenseTensor<f64>>,
);

/// Analytical VJP for 2D PyTorch-layout `nn.Linear`:
/// `x [M, K]`, `weight [N, K]`, `d_out [M, N]` -> `(d_x [M, K], d_weight [N, K], d_bias Option<[N]>)`.
pub fn vjp_linear_2d(
    x: &DenseTensor<f64>,
    weight: &DenseTensor<f64>,
    d_out: &DenseTensor<f64>,
    has_bias: bool,
) -> Result<LinearGradients, AdError> {
    if x.rank() != 2 || weight.rank() != 2 || d_out.rank() != 2 {
        return Err(AdError::ShapeMismatch {
            expected: vec![2, 2, 2],
            actual: vec![x.rank(), weight.rank(), d_out.rank()],
        });
    }
    let m = x.shape[0];
    let k = x.shape[1];
    let n = weight.shape[0];
    if weight.shape[1] != k {
        return Err(AdError::ShapeMismatch {
            expected: vec![n, k],
            actual: weight.shape.clone(),
        });
    }
    if d_out.shape != vec![m, n] {
        return Err(AdError::InvalidCotangentShape {
            expected: vec![m, n],
            actual: d_out.shape.clone(),
        });
    }

    // d_x = d_out [M, N] * weight [N, K] -> [M, K]
    let d_x = d_out.matmul(weight).map_err(|_| AdError::ShapeMismatch {
        expected: vec![m, k],
        actual: d_out.shape.clone(),
    })?;

    // d_weight = d_out^T [N, M] * x [M, K] -> [N, K]
    let d_out_t = d_out
        .transpose(&[1, 0])
        .map_err(|_| AdError::ShapeMismatch {
            expected: vec![n, m],
            actual: d_out.shape.clone(),
        })?;
    let d_weight = d_out_t.matmul(x).map_err(|_| AdError::ShapeMismatch {
        expected: vec![n, k],
        actual: x.shape.clone(),
    })?;

    let d_bias = if has_bias {
        let dy_flat = d_out
            .to_contiguous_vec()
            .map_err(|_| AdError::InvalidCotangentShape {
                expected: vec![m, n],
                actual: vec![d_out.data.len()],
            })?;
        let mut b_grad = vec![0.0f64; n];
        for r in 0..m {
            let row = &dy_flat[r * n..(r + 1) * n];
            for (o, &val) in row.iter().enumerate() {
                b_grad[o] += val;
            }
        }
        let bt = DenseTensor::from_vec(vec![n], b_grad).map_err(|_| AdError::ShapeMismatch {
            expected: vec![n],
            actual: vec![],
        })?;
        Some(bt)
    } else {
        None
    };

    Ok((d_x, d_weight, d_bias))
}
