#![forbid(unsafe_code)]

use super::effect::{EffectLabel, EffectRow, StandardEffectChecker};
use crate::error::VerificationError;
use axiom_codec::v70::{strip_mut_and_region, wasi_intrinsic_required_effect};
use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum CapabilityToken {
    Fs(Option<String>),
    Net(Option<String>),
    Ffi(Option<String>),
    Clock,
    Io,
    Hw,
    Custom(String),
}

impl CapabilityToken {
    pub fn parse(s: &str) -> Option<Self> {
        let trimmed = strip_mut_and_region(s)
            .trim_start_matches('&')
            .trim();
        let bracket_inner = trimmed.strip_prefix("Cap<")?.strip_suffix('>')?.trim();
        if bracket_inner.is_empty() {
            return None;
        }
        let inner = if let Some(q) = bracket_inner
            .strip_prefix('"')
            .and_then(|x| x.strip_suffix('"'))
        {
            let clean = q.trim();
            if clean.is_empty() || clean.contains('"') || clean.contains('<') || clean.contains('>')
            {
                return None;
            }
            clean
        } else {
            if bracket_inner.contains('"')
                || bracket_inner.contains('<')
                || bracket_inner.contains('>')
                || bracket_inner.contains(char::is_whitespace)
            {
                return None;
            }
            bracket_inner
        };

        if inner == "fs" {
            Some(Self::Fs(None))
        } else if let Some(sub) = inner.strip_prefix("fs.") {
            (!sub.is_empty()).then(|| Self::Fs(Some(sub.to_string())))
        } else if inner == "net" {
            Some(Self::Net(None))
        } else if let Some(sub) = inner.strip_prefix("net.") {
            (!sub.is_empty()).then(|| Self::Net(Some(sub.to_string())))
        } else if inner == "ffi" {
            Some(Self::Ffi(None))
        } else if let Some(sub) = inner.strip_prefix("ffi.") {
            (!sub.is_empty()).then(|| Self::Ffi(Some(sub.to_string())))
        } else if inner == "clock" {
            Some(Self::Clock)
        } else if inner == "io" || inner == "IO" {
            Some(Self::Io)
        } else if inner == "hw" {
            Some(Self::Hw)
        } else {
            Some(Self::Custom(inner.to_string()))
        }
    }

    pub fn authorizes(&self, effect: &EffectLabel) -> bool {
        match (self, effect) {
            (Self::Fs(None), EffectLabel::Fs(_)) => true,
            (Self::Fs(Some(s1)), EffectLabel::Fs(Some(s2))) => s1 == s2,
            (Self::Net(None), EffectLabel::Net(_)) => true,
            (Self::Net(Some(s1)), EffectLabel::Net(Some(s2))) => s1 == s2,
            (Self::Ffi(None), EffectLabel::Ffi(_)) => true,
            (Self::Ffi(Some(s1)), EffectLabel::Ffi(Some(s2))) => s1 == s2,
            (Self::Clock, EffectLabel::Clock) => true,
            (Self::Io, EffectLabel::Io) => true,
            (Self::Hw, EffectLabel::Hw) => true,
            (Self::Custom(c1), EffectLabel::Custom(c2)) => c1 == c2,
            _ => false,
        }
    }
}

impl std::fmt::Display for CapabilityToken {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Fs(None) => write!(f, "Cap<\"fs\">"),
            Self::Fs(Some(s)) => write!(f, "Cap<\"fs.{s}\">"),
            Self::Net(None) => write!(f, "Cap<\"net\">"),
            Self::Net(Some(s)) => write!(f, "Cap<\"net.{s}\">"),
            Self::Ffi(None) => write!(f, "Cap<\"ffi\">"),
            Self::Ffi(Some(s)) => write!(f, "Cap<\"ffi.{s}\">"),
            Self::Clock => write!(f, "Cap<\"clock\">"),
            Self::Io => write!(f, "Cap<\"io\">"),
            Self::Hw => write!(f, "Cap<\"hw\">"),
            Self::Custom(c) => write!(f, "Cap<\"{c}\">"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FunctionCapabilityReport {
    pub parameters_held: BTreeSet<CapabilityToken>,
    pub required_privileged_effects: BTreeSet<EffectLabel>,
    pub is_authorized: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CapabilitySummary {
    pub functions: BTreeMap<String, FunctionCapabilityReport>,
    pub manifest_allowed: Option<BTreeSet<String>>,
    pub duration_us: u64,
}

pub trait CapabilityChecker {
    fn check_capabilities(
        &self,
        module: &WireModule,
        manifest_allowed: Option<&[String]>,
    ) -> Result<CapabilitySummary, VerificationError>;
}

#[derive(Default)]
pub struct StandardCapabilityChecker;

impl StandardCapabilityChecker {
    pub fn new() -> Self {
        Self
    }

    fn resolve_expr_cap_token(
        expr: &WireExpr,
        cap_env: &[Option<CapabilityToken>],
    ) -> Option<CapabilityToken> {
        match expr {
            WireExpr::Var(idx) | WireExpr::Dup(idx) => {
                let i = *idx as usize;
                (i < cap_env.len())
                    .then(|| cap_env[cap_env.len() - 1 - i].clone())
                    .flatten()
            }
            WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
                let bound = Self::resolve_expr_cap_token(val, cap_env);
                let mut inner = cap_env.to_vec();
                inner.push(bound);
                Self::resolve_expr_cap_token(body, &inner)
            }
            WireExpr::AssignMut(_, _, body) => Self::resolve_expr_cap_token(body, cap_env),
            WireExpr::Block(stmts) => stmts
                .last()
                .and_then(|last| Self::resolve_expr_cap_token(last, cap_env)),
            WireExpr::Ret(inner) | WireExpr::RegionScope(_, inner) => {
                Self::resolve_expr_cap_token(inner, cap_env)
            }
            WireExpr::Gamma(_, t_b, e_b) => {
                let t = Self::resolve_expr_cap_token(t_b, cap_env)?;
                let e = Self::resolve_expr_cap_token(e_b, cap_env)?;
                (t == e).then_some(t)
            }
            _ => None,
        }
    }

    fn check_wasi_call_sites(
        func_name: &str,
        expr: &WireExpr,
        cap_env: &mut Vec<Option<CapabilityToken>>,
        allowed_set: Option<&HashSet<&str>>,
    ) -> Result<(), VerificationError> {
        match expr {
            WireExpr::Var(_)
            | WireExpr::FreeVar(_)
            | WireExpr::ConstU64(_)
            | WireExpr::ConstI64(_)
            | WireExpr::ConstF64(_)
            | WireExpr::ConstBool(_)
            | WireExpr::ConstUnit
            | WireExpr::StringLit(_)
            | WireExpr::Dup(_)
            | WireExpr::Drop(_)
            | WireExpr::DropReuse(_) => Ok(()),

            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                Self::check_wasi_call_sites(func_name, l, cap_env, allowed_set)?;
                Self::check_wasi_call_sites(func_name, r, cap_env, allowed_set)
            }

            WireExpr::Unary(_, inner)
            | WireExpr::Ret(inner)
            | WireExpr::FieldAccess(inner, _)
            | WireExpr::RegionScope(_, inner) => {
                Self::check_wasi_call_sites(func_name, inner, cap_env, allowed_set)
            }

            WireExpr::Block(stmts) => {
                for s in stmts {
                    Self::check_wasi_call_sites(func_name, s, cap_env, allowed_set)?;
                }
                Ok(())
            }

            WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
                Self::check_wasi_call_sites(func_name, val, cap_env, allowed_set)?;
                let bound = Self::resolve_expr_cap_token(val, cap_env);
                cap_env.push(bound);
                let res = Self::check_wasi_call_sites(func_name, body, cap_env, allowed_set);
                cap_env.pop();
                res
            }

            WireExpr::AssignMut(_, val, body) => {
                Self::check_wasi_call_sites(func_name, val, cap_env, allowed_set)?;
                Self::check_wasi_call_sites(func_name, body, cap_env, allowed_set)
            }

            WireExpr::Gamma(c, t, e) => {
                Self::check_wasi_call_sites(func_name, c, cap_env, allowed_set)?;
                Self::check_wasi_call_sites(func_name, t, cap_env, allowed_set)?;
                Self::check_wasi_call_sites(func_name, e, cap_env, allowed_set)
            }

            WireExpr::Reuse(_, _, args) | WireExpr::RegionAlloc(_, _, args) => {
                for a in args {
                    Self::check_wasi_call_sites(func_name, a, cap_env, allowed_set)?;
                }
                Ok(())
            }

            WireExpr::DialectOp {
                dialect, op, args, ..
            } => {
                if dialect == "core" && op == "theta" && args.len() >= 3 {
                    let k = args.len() - 2;
                    let mut init_caps = Vec::with_capacity(k);
                    for init in &args[..k] {
                        Self::check_wasi_call_sites(func_name, init, cap_env, allowed_set)?;
                        init_caps.push(Self::resolve_expr_cap_token(init, cap_env));
                    }
                    let base = cap_env.len();
                    cap_env.extend(init_caps);
                    let r1 = Self::check_wasi_call_sites(func_name, &args[k], cap_env, allowed_set);
                    let r2 =
                        Self::check_wasi_call_sites(func_name, &args[k + 1], cap_env, allowed_set);
                    cap_env.truncate(base);
                    r1?;
                    r2
                } else {
                    for a in args {
                        Self::check_wasi_call_sites(func_name, a, cap_env, allowed_set)?;
                    }
                    Ok(())
                }
            }

            WireExpr::Call(callee, args) => {
                for a in args {
                    Self::check_wasi_call_sites(func_name, a, cap_env, allowed_set)?;
                }
                if let Some(req_eff_str) = wasi_intrinsic_required_effect(callee) {
                    let req_label = EffectLabel::parse(req_eff_str);
                    let held_arg_tok = args
                        .first()
                        .and_then(|arg0| Self::resolve_expr_cap_token(arg0, cap_env));
                    let arg_authorizes = held_arg_tok
                        .as_ref()
                        .is_some_and(|tok| tok.authorizes(&req_label));
                    if !arg_authorizes {
                        return Err(VerificationError::MissingCapability {
                            function_name: func_name.to_string(),
                            missing_capability: req_eff_str.to_string(),
                            required_for_effect: req_eff_str.to_string(),
                            message: format!(
                                "Missing unforgeable capability token in function '{func_name}': WASI intrinsic '{callee}' requires arg[0]: Cap<\"{req_eff_str}\"> (found: {})",
                                held_arg_tok
                                    .as_ref()
                                    .map(ToString::to_string)
                                    .unwrap_or_else(|| "non-capability value".into())
                            ),
                            actionable_guidance: format!(
                                "Pass a valid 'cap: Cap<\"{req_eff_str}\">' parameter as argument 0 to '{callee}'"
                            ),
                        });
                    }
                    if let Some(allowed) = allowed_set {
                        let manifest_ok = allowed.contains(req_eff_str)
                            || allowed.contains("all")
                            || allowed
                                .iter()
                                .any(|g| EffectLabel::parse(g).subsumes(&req_label));
                        if !manifest_ok {
                            return Err(VerificationError::MissingCapability {
                                function_name: func_name.to_string(),
                                missing_capability: req_eff_str.to_string(),
                                required_for_effect: req_eff_str.to_string(),
                                message: format!(
                                    "Unauthorized WASI capability in function '{func_name}': intrinsic '{callee}' requires '{req_eff_str}' which is not granted by manifest"
                                ),
                                actionable_guidance: format!(
                                    "Add '{req_eff_str}' to Trust Manifest allowed_capabilities"
                                ),
                            });
                        }
                    }
                }
                Ok(())
            }
        }
    }
}

impl CapabilityChecker for StandardCapabilityChecker {
    fn check_capabilities(
        &self,
        module: &WireModule,
        manifest_allowed: Option<&[String]>,
    ) -> Result<CapabilitySummary, VerificationError> {
        let start = std::time::Instant::now();
        let allowed_set: Option<HashSet<&str>> =
            manifest_allowed.map(|s| s.iter().map(|x| x.as_str()).collect());

        let mut funcs: Vec<&WireFunc> = Vec::new();
        let mut module_effects: HashMap<String, EffectRow> = HashMap::new();
        for decl in &module.decls {
            if let WireDecl::Func(f) = decl {
                module_effects.insert(f.name.clone(), EffectRow::from_strings(&f.effects));
                funcs.push(f);
            }
        }

        // Propagate body effects so capability checking sees both declared and actual body effects
        for _ in 0..funcs.len().max(1) {
            let mut changed = false;
            for f in &funcs {
                let mut dummy = Vec::new();
                let obs = StandardEffectChecker::infer_expr_effects(
                    &f.body,
                    &module_effects,
                    &f.name,
                    &mut dummy,
                );
                let entry = module_effects.get_mut(&f.name).unwrap();
                let before = entry.effects.len();
                let was_pure = entry.is_pure();
                entry.union_with(&obs);
                if entry.effects.len() != before || entry.is_pure() != was_pure {
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        let mut reports = BTreeMap::new();

        for f in funcs {
            let mut tokens = BTreeSet::new();
            for param_ty in &f.params {
                if let Some(token) = CapabilityToken::parse(param_ty) {
                    tokens.insert(token);
                }
            }

            let mut priv_effects = BTreeSet::new();
            for eff_str in &f.effects {
                let label = EffectLabel::parse(eff_str);
                if label.is_privileged() {
                    priv_effects.insert(label);
                }
            }
            if let Some(inferred_row) = module_effects.get(&f.name) {
                for label in &inferred_row.effects {
                    if label.is_privileged() {
                        priv_effects.insert(label.clone());
                    }
                }
            }

            for req_eff in &priv_effects {
                let authorized_by_token = tokens.iter().any(|tok| tok.authorizes(req_eff));
                let authorized_by_manifest = match &allowed_set {
                    Some(allowed) => {
                        let eff_str = req_eff.to_string();
                        if allowed.contains(eff_str.as_str()) || allowed.contains("all") {
                            true
                        } else {
                            // Parent namespace grant: e.g. "fs" authorizes "fs.read", "ffi" authorizes "ffi.foo"
                            allowed
                                .iter()
                                .any(|g| EffectLabel::parse(g).subsumes(req_eff))
                        }
                    }
                    None => false,
                };

                if !authorized_by_token && !authorized_by_manifest {
                    return Err(VerificationError::MissingCapability {
                        function_name: f.name.clone(),
                        missing_capability: req_eff.to_string(),
                        required_for_effect: req_eff.to_string(),
                        message: format!(
                            "Missing capability in function '{}': privileged effect '{}' invoked without holding matching Cap<{}> token or manifest authorization",
                            f.name, req_eff, req_eff
                        ),
                        actionable_guidance: format!(
                            "Add parameter 'cap: Cap<\"{}\">' to function '{}' or grant capability in Trust Manifest",
                            req_eff, f.name
                        ),
                    });
                }
            }

            let mut cap_env: Vec<Option<CapabilityToken>> = f
                .params
                .iter()
                .map(|param_ty| CapabilityToken::parse(param_ty))
                .collect();
            Self::check_wasi_call_sites(&f.name, &f.body, &mut cap_env, allowed_set.as_ref())?;

            reports.insert(
                f.name.clone(),
                FunctionCapabilityReport {
                    parameters_held: tokens,
                    required_privileged_effects: priv_effects,
                    is_authorized: true,
                },
            );
        }

        Ok(CapabilitySummary {
            functions: reports,
            manifest_allowed: manifest_allowed.map(|a| a.iter().cloned().collect()),
            duration_us: start.elapsed().as_micros() as u64,
        })
    }
}
