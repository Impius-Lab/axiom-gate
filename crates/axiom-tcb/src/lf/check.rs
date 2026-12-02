#![forbid(unsafe_code)]

use std::borrow::Cow;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

use super::norm::{
    is_beta_eta_convertible_cached, whnf_type_fueled, MAX_LF_RECURSION_DEPTH, MAX_LF_REDUCTION_FUEL,
};
use super::subst::{
    shift_type_fueled, step_guard, subst_kind_fueled, subst_type_env_cached,
};
use super::syntax::{Kind, PtrPair, Signature, Term, Type};
use crate::TcbError;

#[derive(Default)]
pub struct CheckState {
    synth_closed: HashMap<PtrPair, (Type, u32)>,
    pure_closed: HashSet<PtrPair>,
    lam_free: HashSet<PtrPair>,
}

/// Checks that `ty` is a well-formed LF type of kind `Type` under `(sig, ctx)`.
pub fn check_kind(sig: &Signature, ctx: &[Type], ty: &Type) -> Result<(), TcbError> {
    let mut fuel = MAX_LF_REDUCTION_FUEL;
    let mut st = CheckState::default();
    check_kind_fueled(sig, ctx, ty, 0, &mut fuel, &mut st)
}

pub fn check_kind_fueled(sig: &Signature, ctx: &[Type], ty: &Type, depth: u32, fuel: &mut u32, st: &mut CheckState) -> Result<(), TcbError> {
    let kind = synthesize_kind_fueled(sig, ctx, ty, depth, fuel, st)?;
    if kind == Kind::Type {
        Ok(())
    } else {
        Err(TcbError::TypeMismatch { expected: "Type".into(), found: format!("{kind:?}") })
    }
}

pub fn synthesize_kind_fueled(sig: &Signature, ctx: &[Type], ty: &Type, depth: u32, fuel: &mut u32, st: &mut CheckState) -> Result<Kind, TcbError> {
    step_guard(depth, MAX_LF_RECURSION_DEPTH, fuel)?;
    match ty {
        Type::Const(name) => sig.lookup_family(name).cloned().ok_or_else(|| TcbError::UnknownConstant(name.clone())),
        Type::App { func, arg } => match synthesize_kind_fueled(sig, ctx, func, depth + 1, fuel, st)? {
            Kind::Pi { param_type, body } => {
                check_type_fueled(sig, ctx, arg, &param_type, depth + 1, fuel, st)?;
                subst_kind_fueled(&body, 0, arg, depth + 1, fuel)
            }
            Kind::Type => Err(TcbError::NonFunctionApplication(format!("{func:?}"))),
        },
        Type::Pi { param_type, body } => {
            check_kind_fueled(sig, ctx, param_type, depth + 1, fuel, st)?;
            let mut new_ctx = ctx.to_vec();
            new_ctx.push((**param_type).clone());
            check_kind_fueled(sig, &new_ctx, body, depth + 1, fuel, st)?;
            Ok(Kind::Type)
        }
    }
}

/// Algorithm 3.1: Minimal LF Proof Certificate Bidirectional Typechecker
pub fn check_type(sig: &Signature, ctx: &[Type], term: &Term, expected: &Type) -> Result<(), TcbError> {
    let mut st = CheckState::default();
    check_type_with_state(sig, ctx, term, expected, &mut st)
}

pub fn check_type_with_state(sig: &Signature, ctx: &[Type], term: &Term, expected: &Type, st: &mut CheckState) -> Result<(), TcbError> {
    let mut fuel = MAX_LF_REDUCTION_FUEL;
    check_kind_fueled(sig, ctx, expected, 0, &mut fuel, st)?;
    check_type_fueled(sig, ctx, term, expected, 0, &mut fuel, st)
}

pub fn check_type_depth(sig: &Signature, ctx: &[Type], term: &Term, expected: &Type, depth: u32) -> Result<(), TcbError> {
    let mut fuel = MAX_LF_REDUCTION_FUEL;
    let mut st = CheckState::default();
    check_type_fueled(sig, ctx, term, expected, depth, &mut fuel, &mut st)
}

pub fn check_type_fueled(sig: &Signature, ctx: &[Type], term: &Term, expected: &Type, depth: u32, fuel: &mut u32, st: &mut CheckState) -> Result<(), TcbError> {
    step_guard(depth, MAX_LF_RECURSION_DEPTH, fuel)?;
    match (term, expected) {
        (Term::Lam { param_type, body }, Type::Pi { param_type: exp_param, body: exp_body }) => {
            check_kind_fueled(sig, ctx, param_type, depth + 1, fuel, st)?;
            if !is_beta_eta_convertible_cached(param_type, exp_param, depth + 1, fuel, &mut st.lam_free, &mut st.pure_closed)? {
                return Err(TcbError::TypeMismatch { expected: format!("{exp_param:?}"), found: format!("{param_type:?}") });
            }
            let mut new_ctx = ctx.to_vec();
            new_ctx.push((**param_type).clone());
            check_type_fueled(sig, &new_ctx, body, exp_body, depth + 1, fuel, st)
        }
        _ => {
            let (inferred, _, _) = synthesize_type_cow(sig, ctx, term, depth + 1, fuel, st)?;
            if is_beta_eta_convertible_cached(&inferred, expected, depth + 1, fuel, &mut st.lam_free, &mut st.pure_closed)? {
                Ok(())
            } else {
                Err(TcbError::TypeMismatch { expected: format!("{expected:?}"), found: format!("{inferred:?}") })
            }
        }
    }
}

pub fn synthesize_type(sig: &Signature, ctx: &[Type], term: &Term) -> Result<Type, TcbError> {
    let mut fuel = MAX_LF_REDUCTION_FUEL;
    let mut st = CheckState::default();
    synthesize_type_cow(sig, ctx, term, 0, &mut fuel, &mut st).map(|(t, _, _)| t.into_owned())
}

pub fn synthesize_type_depth(sig: &Signature, ctx: &[Type], term: &Term, depth: u32) -> Result<Type, TcbError> {
    let mut fuel = MAX_LF_REDUCTION_FUEL;
    let mut st = CheckState::default();
    synthesize_type_cow(sig, ctx, term, depth, &mut fuel, &mut st).map(|(t, _, _)| t.into_owned())
}

fn synthesize_type_cow<'a>(sig: &'a Signature, ctx: &[Type], term: &'a Term, depth: u32, fuel: &mut u32, st: &mut CheckState) -> Result<(Cow<'a, Type>, u32, bool), TcbError> {
    step_guard(depth, MAX_LF_RECURSION_DEPTH, fuel)?;
    match term {
        Term::Const(c) => sig.lookup_term(c).map(|t| (Cow::Borrowed(t), 0, true)).ok_or_else(|| TcbError::UnknownConstant(c.clone())),
        Term::Var(idx) => {
            let i = *idx as usize;
            if i < ctx.len() {
                let delta = i32::try_from(idx + 1).map_err(|_| TcbError::RecursionLimitExceeded)?;
                shift_type_fueled(&ctx[ctx.len() - 1 - i], 0, delta, depth + 1, fuel).map(|t| (Cow::Owned(t), 0, false))
            } else {
                Err(TcbError::UnboundVariable(*idx))
            }
        }
        Term::App { func: root_f, arg: root_a } => {
            let cache_key = PtrPair(root_f.clone(), root_a.clone());
            if let Some((cached_ty, h)) = st.synth_closed.get(&cache_key) {
                if depth + *h > MAX_LF_RECURSION_DEPTH {
                    return Err(TcbError::RecursionLimitExceeded);
                }
                return Ok((Cow::Owned(cached_ty.clone()), *h, true));
            }
            let mut args: Vec<&Term> = Vec::new();
            let mut head = term;
            let mut spine_len = 0u32;
            while let Term::App { func, arg } = head {
                spine_len += 1;
                step_guard(depth + spine_len, MAX_LF_RECURSION_DEPTH, fuel)?;
                args.push(arg);
                head = func;
            }
            args.reverse();
            let (head_cow, head_h, mut all_closed) = synthesize_type_cow(sig, ctx, head, depth + spine_len, fuel, st)?;
            let mut max_h = spine_len + head_h;
            let mut owned_cur: Option<Type> = None;
            let mut cur_ref: &Type = &head_cow;
            let mut env: Vec<&Term> = Vec::with_capacity(args.len());
            for (idx_a, &arg_t) in args.iter().enumerate() {
                let arg_depth = depth + (args.len() - idx_a) as u32;
                let (param_ty, body_ty) = match cur_ref {
                    Type::Pi { param_type, body } => (param_type.as_ref(), body.as_ref()),
                    other => {
                        let materialized = subst_type_env_cached(other, &env, 0, arg_depth, fuel, &mut st.pure_closed)?.0.unwrap_or_else(|| other.clone());
                        env.clear();
                        owned_cur = Some(whnf_type_fueled(&materialized, arg_depth, fuel)?);
                        cur_ref = owned_cur.as_ref().unwrap();
                        match cur_ref {
                            Type::Pi { param_type, body } => (param_type.as_ref(), body.as_ref()),
                            bad => return Err(TcbError::NonFunctionApplication(format!("{bad:?}"))),
                        }
                    }
                };
                let exp_arg_ty = if env.is_empty() {
                    None
                } else {
                    subst_type_env_cached(param_ty, &env, 0, arg_depth, fuel, &mut st.pure_closed)?.0
                };
                check_type_fueled(sig, ctx, arg_t, exp_arg_ty.as_ref().unwrap_or(param_ty), arg_depth, fuel, st)?;
                let arg_closed = match arg_t {
                    Term::Const(_) => true,
                    Term::App { func: af, arg: aa } => {
                        let ak = PtrPair(af.clone(), aa.clone());
                        if let Some((_, ah)) = st.synth_closed.get(&ak) {
                            max_h = max_h.max((args.len() - idx_a) as u32 + 1 + *ah);
                        }
                        st.pure_closed.contains(&ak)
                    }
                    _ => false,
                };
                all_closed &= arg_closed;
                env.push(arg_t);
                cur_ref = body_ty;
            }
            let inst_ret = if env.is_empty() {
                None
            } else {
                subst_type_env_cached(cur_ref, &env, 0, depth + 1, fuel, &mut st.pure_closed)?.0
            };
            let res_cow = match inst_ret {
                Some(t) => Cow::Owned(t),
                None => match head_cow {
                    Cow::Borrowed(mut b_ref) if owned_cur.is_none() => {
                        for _ in 0..args.len() {
                            if let Type::Pi { body, .. } = b_ref {
                                b_ref = body;
                            }
                        }
                        Cow::Borrowed(b_ref)
                    }
                    _ => Cow::Owned(cur_ref.clone()),
                },
            };
            if all_closed {
                st.synth_closed.insert(cache_key.clone(), (res_cow.as_ref().clone(), max_h));
                st.pure_closed.insert(cache_key);
            } else if ctx.is_empty() {
                st.synth_closed.insert(cache_key, (res_cow.as_ref().clone(), max_h));
            }
            Ok((res_cow, max_h, all_closed))
        }
        Term::Lam { param_type, body } => {
            check_kind_fueled(sig, ctx, param_type, depth + 1, fuel, st)?;
            let mut new_ctx = ctx.to_vec();
            new_ctx.push((**param_type).clone());
            let (body_type, bh, _) = synthesize_type_cow(sig, &new_ctx, body, depth + 1, fuel, st)?;
            Ok((Cow::Owned(Type::Pi { param_type: param_type.clone(), body: Arc::new(body_type.into_owned()) }), bh + 1, false))
        }
    }
}
