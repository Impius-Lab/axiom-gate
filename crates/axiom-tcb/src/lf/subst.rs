#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::sync::Arc;

use super::syntax::{Kind, PtrPair, Term, Type};
use crate::TcbError;

pub const MAX_LF_SUBST_DEPTH: u32 = 256;

#[inline]
pub(crate) fn step_guard(depth: u32, max_depth: u32, fuel: &mut u32) -> Result<(), TcbError> {
    if depth > max_depth || *fuel == 0 {
        return Err(TcbError::RecursionLimitExceeded);
    }
    *fuel -= 1;
    Ok(())
}

fn shift_term_opt(term: &Term, cutoff: u32, delta: i32, depth: u32, fuel: &mut u32, closed: &mut HashSet<PtrPair>) -> Result<(Option<Term>, bool), TcbError> {
    step_guard(depth, MAX_LF_SUBST_DEPTH, fuel)?;
    match term {
        Term::Const(_) => Ok((None, true)),
        Term::Var(idx) if *idx >= cutoff => {
            let shifted = i64::from(*idx) + i64::from(delta);
            debug_assert!(shifted >= 0 || delta < 0, "de Bruijn shift check");
            let next = u32::try_from(shifted).map(Term::Var).map_err(|_| TcbError::UnboundVariable(*idx))?;
            Ok((Some(next), false))
        }
        Term::Var(_) => Ok((None, false)),
        Term::Lam { param_type, body } => {
            let (p2, _) = shift_type_opt(param_type, cutoff, delta, depth + 1, fuel, closed)?;
            let (b2, _) = shift_term_opt(body, cutoff + 1, delta, depth + 1, fuel, closed)?;
            if p2.is_none() && b2.is_none() {
                Ok((None, false))
            } else {
                Ok((Some(Term::Lam {
                    param_type: p2.map(Arc::new).unwrap_or_else(|| param_type.clone()),
                    body: b2.map(Arc::new).unwrap_or_else(|| body.clone()),
                }), false))
            }
        }
        Term::App { func, arg } => {
            let key = PtrPair(func.clone(), arg.clone());
            if closed.contains(&key) {
                return Ok((None, true));
            }
            let (f2, fc) = shift_term_opt(func, cutoff, delta, depth + 1, fuel, closed)?;
            let (a2, ac) = shift_term_opt(arg, cutoff, delta, depth + 1, fuel, closed)?;
            let both_closed = fc && ac;
            if both_closed {
                closed.insert(key);
            }
            if f2.is_none() && a2.is_none() {
                Ok((None, both_closed))
            } else {
                Ok((Some(Term::App {
                    func: f2.map(Arc::new).unwrap_or_else(|| func.clone()),
                    arg: a2.map(Arc::new).unwrap_or_else(|| arg.clone()),
                }), false))
            }
        }
    }
}

fn shift_type_opt(ty: &Type, cutoff: u32, delta: i32, depth: u32, fuel: &mut u32, closed: &mut HashSet<PtrPair>) -> Result<(Option<Type>, bool), TcbError> {
    step_guard(depth, MAX_LF_SUBST_DEPTH, fuel)?;
    match ty {
        Type::Const(_) => Ok((None, true)),
        Type::App { func, arg } => {
            let (f2, fc) = shift_type_opt(func, cutoff, delta, depth + 1, fuel, closed)?;
            let (a2, ac) = shift_term_opt(arg, cutoff, delta, depth + 1, fuel, closed)?;
            if f2.is_none() && a2.is_none() {
                Ok((None, fc && ac))
            } else {
                Ok((Some(Type::App {
                    func: f2.map(Arc::new).unwrap_or_else(|| func.clone()),
                    arg: a2.map(Arc::new).unwrap_or_else(|| arg.clone()),
                }), false))
            }
        }
        Type::Pi { param_type, body } => {
            let (p2, _) = shift_type_opt(param_type, cutoff, delta, depth + 1, fuel, closed)?;
            let (b2, _) = shift_type_opt(body, cutoff + 1, delta, depth + 1, fuel, closed)?;
            if p2.is_none() && b2.is_none() {
                Ok((None, false))
            } else {
                Ok((Some(Type::Pi {
                    param_type: p2.map(Arc::new).unwrap_or_else(|| param_type.clone()),
                    body: b2.map(Arc::new).unwrap_or_else(|| body.clone()),
                }), false))
            }
        }
    }
}

pub fn shift_term_fueled(term: &Term, cutoff: u32, delta: i32, depth: u32, fuel: &mut u32) -> Result<Term, TcbError> {
    if delta == 0 {
        step_guard(depth, MAX_LF_SUBST_DEPTH, fuel)?;
        return Ok(term.clone());
    }
    let mut closed = HashSet::new();
    Ok(shift_term_opt(term, cutoff, delta, depth, fuel, &mut closed)?.0.unwrap_or_else(|| term.clone()))
}

pub fn shift_type_fueled(ty: &Type, cutoff: u32, delta: i32, depth: u32, fuel: &mut u32) -> Result<Type, TcbError> {
    if delta == 0 {
        step_guard(depth, MAX_LF_SUBST_DEPTH, fuel)?;
        return Ok(ty.clone());
    }
    let mut closed = HashSet::new();
    Ok(shift_type_opt(ty, cutoff, delta, depth, fuel, &mut closed)?.0.unwrap_or_else(|| ty.clone()))
}

pub fn subst_term_env_cached(term: &Term, env: &[&Term], b: u32, depth: u32, fuel: &mut u32, closed: &mut HashSet<PtrPair>) -> Result<(Option<Term>, bool), TcbError> {
    step_guard(depth, MAX_LF_SUBST_DEPTH, fuel)?;
    let n = env.len() as u32;
    match term {
        Term::Const(_) => Ok((None, true)),
        Term::Var(idx) if *idx < b => Ok((None, false)),
        Term::Var(idx) if *idx < b + n => {
            let k = (*idx - b) as usize;
            let chosen = env[env.len() - 1 - k];
            if b == 0 {
                Ok((Some(chosen.clone()), false))
            } else {
                let delta = i32::try_from(b).map_err(|_| TcbError::RecursionLimitExceeded)?;
                let sh = shift_term_opt(chosen, 0, delta, depth + 1, fuel, closed)?.0.unwrap_or_else(|| chosen.clone());
                Ok((Some(sh), false))
            }
        }
        Term::Var(idx) => Ok((Some(Term::Var(*idx - n)), false)),
        Term::Lam { param_type, body } => {
            let (p2, _) = subst_type_env_cached(param_type, env, b, depth + 1, fuel, closed)?;
            let (b2, _) = subst_term_env_cached(body, env, b + 1, depth + 1, fuel, closed)?;
            if p2.is_none() && b2.is_none() {
                Ok((None, false))
            } else {
                Ok((Some(Term::Lam {
                    param_type: p2.map(Arc::new).unwrap_or_else(|| param_type.clone()),
                    body: b2.map(Arc::new).unwrap_or_else(|| body.clone()),
                }), false))
            }
        }
        Term::App { func, arg } => {
            let key = PtrPair(func.clone(), arg.clone());
            if closed.contains(&key) {
                return Ok((None, true));
            }
            let (f2, fc) = subst_term_env_cached(func, env, b, depth + 1, fuel, closed)?;
            let (a2, ac) = subst_term_env_cached(arg, env, b, depth + 1, fuel, closed)?;
            let both_closed = fc && ac;
            if both_closed {
                closed.insert(key);
            }
            if f2.is_none() && a2.is_none() {
                Ok((None, both_closed))
            } else {
                Ok((Some(Term::App {
                    func: f2.map(Arc::new).unwrap_or_else(|| func.clone()),
                    arg: a2.map(Arc::new).unwrap_or_else(|| arg.clone()),
                }), false))
            }
        }
    }
}

pub fn subst_type_env_cached(ty: &Type, env: &[&Term], b: u32, depth: u32, fuel: &mut u32, closed: &mut HashSet<PtrPair>) -> Result<(Option<Type>, bool), TcbError> {
    step_guard(depth, MAX_LF_SUBST_DEPTH, fuel)?;
    match ty {
        Type::Const(_) => Ok((None, true)),
        Type::App { func, arg } => {
            let (f2, fc) = subst_type_env_cached(func, env, b, depth + 1, fuel, closed)?;
            let (a2, ac) = subst_term_env_cached(arg, env, b, depth + 1, fuel, closed)?;
            if f2.is_none() && a2.is_none() {
                Ok((None, fc && ac))
            } else {
                Ok((Some(Type::App {
                    func: f2.map(Arc::new).unwrap_or_else(|| func.clone()),
                    arg: a2.map(Arc::new).unwrap_or_else(|| arg.clone()),
                }), false))
            }
        }
        Type::Pi { param_type, body } => {
            let (p2, _) = subst_type_env_cached(param_type, env, b, depth + 1, fuel, closed)?;
            let (b2, _) = subst_type_env_cached(body, env, b + 1, depth + 1, fuel, closed)?;
            if p2.is_none() && b2.is_none() {
                Ok((None, false))
            } else {
                Ok((Some(Type::Pi {
                    param_type: p2.map(Arc::new).unwrap_or_else(|| param_type.clone()),
                    body: b2.map(Arc::new).unwrap_or_else(|| body.clone()),
                }), false))
            }
        }
    }
}

pub fn subst_term_fueled(term: &Term, target_idx: u32, replacement: &Term, depth: u32, fuel: &mut u32) -> Result<Term, TcbError> {
    let mut closed = HashSet::new();
    Ok(subst_term_env_cached(term, &[replacement], target_idx, depth, fuel, &mut closed)?.0.unwrap_or_else(|| term.clone()))
}

pub fn subst_type_fueled(ty: &Type, target_idx: u32, replacement: &Term, depth: u32, fuel: &mut u32) -> Result<Type, TcbError> {
    let mut closed = HashSet::new();
    Ok(subst_type_env_cached(ty, &[replacement], target_idx, depth, fuel, &mut closed)?.0.unwrap_or_else(|| ty.clone()))
}

pub fn subst_kind_fueled(kind: &Kind, target_idx: u32, replacement: &Term, depth: u32, fuel: &mut u32) -> Result<Kind, TcbError> {
    step_guard(depth, MAX_LF_SUBST_DEPTH, fuel)?;
    match kind {
        Kind::Type => Ok(Kind::Type),
        Kind::Pi { param_type, body } => Ok(Kind::Pi {
            param_type: Arc::new(subst_type_fueled(param_type, target_idx, replacement, depth + 1, fuel)?),
            body: Arc::new(subst_kind_fueled(body, target_idx + 1, replacement, depth + 1, fuel)?),
        }),
    }
}

pub fn shift_term(term: &Term, cutoff: u32, delta: i32) -> Term {
    let mut fuel = u32::MAX;
    shift_term_fueled(term, cutoff, delta, 0, &mut fuel).expect("LF term shift exceeded bounds")
}
pub fn shift_type(ty: &Type, cutoff: u32, delta: i32) -> Type {
    let mut fuel = u32::MAX;
    shift_type_fueled(ty, cutoff, delta, 0, &mut fuel).expect("LF type shift exceeded bounds")
}
pub fn subst_term(term: &Term, target_idx: u32, replacement: &Term) -> Term {
    let mut fuel = u32::MAX;
    subst_term_fueled(term, target_idx, replacement, 0, &mut fuel).expect("LF term subst exceeded bounds")
}
pub fn subst_type(ty: &Type, target_idx: u32, replacement: &Term) -> Type {
    let mut fuel = u32::MAX;
    subst_type_fueled(ty, target_idx, replacement, 0, &mut fuel).expect("LF type subst exceeded bounds")
}
