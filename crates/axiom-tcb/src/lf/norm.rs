#![forbid(unsafe_code)]

use std::collections::HashSet;
use std::sync::Arc;

use super::subst::{shift_term_fueled, step_guard, subst_term_env_cached};
use super::syntax::{PtrPair, Term, Type};
use crate::TcbError;

pub const MAX_LF_RECURSION_DEPTH: u32 = 256;
pub const MAX_LF_REDUCTION_FUEL: u32 = 500_000;

pub fn occurs_free_type_fueled(ty: &Type, target_idx: u32, depth: u32, fuel: &mut u32) -> Result<bool, TcbError> {
    step_guard(depth, MAX_LF_RECURSION_DEPTH, fuel)?;
    match ty {
        Type::Const(_) => Ok(false),
        Type::App { func, arg } => Ok(occurs_free_type_fueled(func, target_idx, depth + 1, fuel)? || occurs_free_fueled(arg, target_idx, depth + 1, fuel)?),
        Type::Pi { param_type, body } => Ok(occurs_free_type_fueled(param_type, target_idx, depth + 1, fuel)? || occurs_free_type_fueled(body, target_idx + 1, depth + 1, fuel)?),
    }
}

pub fn occurs_free_fueled(term: &Term, target_idx: u32, depth: u32, fuel: &mut u32) -> Result<bool, TcbError> {
    step_guard(depth, MAX_LF_RECURSION_DEPTH, fuel)?;
    match term {
        Term::Const(_) => Ok(false),
        Term::Var(idx) => Ok(*idx == target_idx),
        Term::Lam { param_type, body } => Ok(occurs_free_type_fueled(param_type, target_idx, depth + 1, fuel)? || occurs_free_fueled(body, target_idx + 1, depth + 1, fuel)?),
        Term::App { func, arg } => Ok(occurs_free_fueled(func, target_idx, depth + 1, fuel)? || occurs_free_fueled(arg, target_idx, depth + 1, fuel)?),
    }
}

pub fn occurs_free_type(ty: &Type, target_idx: u32) -> bool {
    let mut fuel = MAX_LF_REDUCTION_FUEL;
    occurs_free_type_fueled(ty, target_idx, 0, &mut fuel).unwrap_or(true)
}

pub fn occurs_free(term: &Term, target_idx: u32) -> bool {
    let mut fuel = MAX_LF_REDUCTION_FUEL;
    if let Term::Lam { param_type, body } = term {
        return occurs_free_type(param_type, target_idx) || occurs_free_fueled(body, target_idx.saturating_add(1), 1, &mut fuel).unwrap_or(true);
    }
    occurs_free_fueled(term, target_idx, 0, &mut fuel).unwrap_or(true)
}

#[inline]
fn head_is_lam(mut cur: &Term) -> bool {
    while let Term::App { func, .. } = cur {
        cur = func;
    }
    matches!(cur, Term::Lam { .. })
}

pub fn whnf_term_cached(term: &Term, depth: u32, fuel: &mut u32, closed: &mut HashSet<PtrPair>) -> Result<Term, TcbError> {
    step_guard(depth, MAX_LF_RECURSION_DEPTH, fuel)?;
    if !head_is_lam(term) {
        return Ok(term.clone());
    }
    match term {
        Term::App { func, arg } => match whnf_term_cached(func, depth + 1, fuel, closed)? {
            Term::Lam { body, .. } => {
                let reduced = subst_term_env_cached(&body, &[arg], 0, depth + 1, fuel, closed)?.0.unwrap_or_else(|| (*body).clone());
                whnf_term_cached(&reduced, depth + 1, fuel, closed)
            }
            other => Ok(Term::App { func: Arc::new(other), arg: arg.clone() }),
        },
        _ => Ok(term.clone()),
    }
}

pub fn whnf_term_fueled(term: &Term, depth: u32, fuel: &mut u32) -> Result<Term, TcbError> {
    let mut closed = HashSet::new();
    whnf_term_cached(term, depth, fuel, &mut closed)
}

pub fn whnf_type_fueled(ty: &Type, depth: u32, fuel: &mut u32) -> Result<Type, TcbError> {
    step_guard(depth, MAX_LF_RECURSION_DEPTH, fuel)?;
    Ok(ty.clone())
}

fn norm_term_opt(term: &Term, depth: u32, fuel: &mut u32, lam_free: &mut HashSet<PtrPair>, closed: &mut HashSet<PtrPair>) -> Result<(Option<Term>, bool), TcbError> {
    step_guard(depth, MAX_LF_RECURSION_DEPTH, fuel)?;
    match term {
        Term::Const(_) | Term::Var(_) => Ok((None, true)),
        Term::Lam { param_type, body } => {
            let (p2, _) = norm_type_opt(param_type, depth + 1, fuel, lam_free, closed)?;
            let (b2, _) = norm_term_opt(body, depth + 1, fuel, lam_free, closed)?;
            let nb_ref: &Term = b2.as_ref().unwrap_or(body);
            if let Term::App { ref func, ref arg } = nb_ref {
                if **arg == Term::Var(0) && !occurs_free_fueled(func, 0, depth + 1, fuel)? {
                    return Ok((Some(shift_term_fueled(func, 0, -1, depth + 1, fuel)?), false));
                }
            }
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
            if lam_free.contains(&key) {
                return Ok((None, true));
            }
            if head_is_lam(term) {
                let w = whnf_term_cached(term, depth + 1, fuel, closed)?;
                let (nw, _) = norm_term_opt(&w, depth + 1, fuel, lam_free, closed)?;
                return Ok((Some(nw.unwrap_or(w)), false));
            }
            let (f2, flf) = norm_term_opt(func, depth + 1, fuel, lam_free, closed)?;
            let (a2, alf) = norm_term_opt(arg, depth + 1, fuel, lam_free, closed)?;
            let both_lf = flf && alf && f2.is_none() && a2.is_none();
            if both_lf {
                lam_free.insert(key);
            }
            if f2.is_none() && a2.is_none() {
                Ok((None, both_lf))
            } else {
                Ok((Some(Term::App {
                    func: f2.map(Arc::new).unwrap_or_else(|| func.clone()),
                    arg: a2.map(Arc::new).unwrap_or_else(|| arg.clone()),
                }), both_lf))
            }
        }
    }
}

fn norm_type_opt(ty: &Type, depth: u32, fuel: &mut u32, lam_free: &mut HashSet<PtrPair>, closed: &mut HashSet<PtrPair>) -> Result<(Option<Type>, bool), TcbError> {
    step_guard(depth, MAX_LF_RECURSION_DEPTH, fuel)?;
    match ty {
        Type::Const(_) => Ok((None, true)),
        Type::App { func, arg } => {
            let (f2, flf) = norm_type_opt(func, depth + 1, fuel, lam_free, closed)?;
            let (a2, alf) = norm_term_opt(arg, depth + 1, fuel, lam_free, closed)?;
            if f2.is_none() && a2.is_none() {
                Ok((None, flf && alf))
            } else {
                Ok((Some(Type::App {
                    func: f2.map(Arc::new).unwrap_or_else(|| func.clone()),
                    arg: a2.map(Arc::new).unwrap_or_else(|| arg.clone()),
                }), flf && alf))
            }
        }
        Type::Pi { param_type, body } => {
            let (p2, plf) = norm_type_opt(param_type, depth + 1, fuel, lam_free, closed)?;
            let (b2, blf) = norm_type_opt(body, depth + 1, fuel, lam_free, closed)?;
            if p2.is_none() && b2.is_none() {
                Ok((None, plf && blf))
            } else {
                Ok((Some(Type::Pi {
                    param_type: p2.map(Arc::new).unwrap_or_else(|| param_type.clone()),
                    body: b2.map(Arc::new).unwrap_or_else(|| body.clone()),
                }), plf && blf))
            }
        }
    }
}

pub fn normalize_term_fueled(term: &Term, depth: u32, fuel: &mut u32) -> Result<Term, TcbError> {
    let mut lam_free = HashSet::new();
    let mut closed = HashSet::new();
    Ok(norm_term_opt(term, depth, fuel, &mut lam_free, &mut closed)?.0.unwrap_or_else(|| term.clone()))
}

pub fn normalize_type_fueled(ty: &Type, depth: u32, fuel: &mut u32) -> Result<Type, TcbError> {
    let mut lam_free = HashSet::new();
    let mut closed = HashSet::new();
    Ok(norm_type_opt(ty, depth, fuel, &mut lam_free, &mut closed)?.0.unwrap_or_else(|| ty.clone()))
}

pub fn is_beta_eta_convertible_cached(ty1: &Type, ty2: &Type, depth: u32, fuel: &mut u32, lam_free: &mut HashSet<PtrPair>, closed: &mut HashSet<PtrPair>) -> Result<bool, TcbError> {
    if ty1 == ty2 {
        return Ok(true);
    }
    let (n1, lf1) = norm_type_opt(ty1, depth, fuel, lam_free, closed)?;
    let (n2, lf2) = norm_type_opt(ty2, depth, fuel, lam_free, closed)?;
    if n1.is_none() && n2.is_none() && lf1 && lf2 {
        return Ok(false);
    }
    Ok(n1.as_ref().unwrap_or(ty1) == n2.as_ref().unwrap_or(ty2))
}

pub fn is_beta_eta_convertible_fueled(ty1: &Type, ty2: &Type, depth: u32, fuel: &mut u32) -> Result<bool, TcbError> {
    let mut lam_free = HashSet::new();
    let mut closed = HashSet::new();
    is_beta_eta_convertible_cached(ty1, ty2, depth, fuel, &mut lam_free, &mut closed)
}

pub fn whnf_term(term: &Term) -> Term {
    let mut fuel = MAX_LF_REDUCTION_FUEL;
    whnf_term_fueled(term, 0, &mut fuel).unwrap_or_else(|_| term.clone())
}
pub fn whnf_type(ty: &Type) -> Type {
    let mut fuel = MAX_LF_REDUCTION_FUEL;
    whnf_type_fueled(ty, 0, &mut fuel).unwrap_or_else(|_| ty.clone())
}
pub fn normalize_term(term: &Term) -> Term {
    let mut fuel = MAX_LF_REDUCTION_FUEL;
    normalize_term_fueled(term, 0, &mut fuel).unwrap_or_else(|_| term.clone())
}
pub fn normalize_type(ty: &Type) -> Type {
    let mut fuel = MAX_LF_REDUCTION_FUEL;
    normalize_type_fueled(ty, 0, &mut fuel).unwrap_or_else(|_| ty.clone())
}
pub fn is_beta_eta_convertible(ty1: &Type, ty2: &Type) -> bool {
    let mut fuel = MAX_LF_REDUCTION_FUEL;
    is_beta_eta_convertible_fueled(ty1, ty2, 0, &mut fuel).unwrap_or(false)
}
