#![forbid(unsafe_code)]

use crate::error::VerificationError;
use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};

#[derive(Debug, Clone, PartialEq, Eq, Hash, PartialOrd, Ord, Serialize, Deserialize)]
pub enum EffectLabel {
    Pure,
    Alloc(Option<String>),
    Div,
    Io,
    Net(Option<String>),
    Fs(Option<String>),
    Ffi(Option<String>),
    Clock,
    State(Option<String>),
    Prob,
    Resource,
    Hw,
    Fail,
    Custom(String),
}

impl EffectLabel {
    pub fn parse(s: &str) -> Self {
        let trimmed = s.trim();
        if trimmed == "pure" {
            Self::Pure
        } else if trimmed == "alloc" {
            Self::Alloc(None)
        } else if let Some(r) = trimmed.strip_prefix("alloc<").and_then(|x| x.strip_suffix('>')) {
            if !r.is_empty() && r.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_') {
                Self::Alloc(Some(r.to_string()))
            } else {
                Self::Custom(trimmed.to_string())
            }
        } else if trimmed == "div" {
            Self::Div
        } else if trimmed == "io" {
            Self::Io
        } else if trimmed == "net" {
            Self::Net(None)
        } else if let Some(sub) = trimmed.strip_prefix("net.") {
            Self::Net(Some(sub.to_string()))
        } else if trimmed == "fs" {
            Self::Fs(None)
        } else if let Some(sub) = trimmed.strip_prefix("fs.") {
            Self::Fs(Some(sub.to_string()))
        } else if trimmed == "ffi" {
            Self::Ffi(None)
        } else if let Some(sub) = trimmed.strip_prefix("ffi.") {
            Self::Ffi(Some(sub.to_string()))
        } else if trimmed == "clock" {
            Self::Clock
        } else if trimmed == "state" {
            Self::State(None)
        } else if let Some(st) = trimmed.strip_prefix("state<").and_then(|x| x.strip_suffix('>')) {
            Self::State(Some(st.to_string()))
        } else if trimmed == "prob" {
            Self::Prob
        } else if trimmed == "resource" {
            Self::Resource
        } else if trimmed == "hw" {
            Self::Hw
        } else if trimmed == "fail" {
            Self::Fail
        } else {
            Self::Custom(trimmed.to_string())
        }
    }

    pub fn subsumes(&self, observed: &EffectLabel) -> bool {
        match (self, observed) {
            (Self::Pure, Self::Pure) => true,
            (Self::Pure, _) => false,
            (Self::Alloc(None), Self::Alloc(_)) => true,
            (Self::Alloc(Some(r1)), Self::Alloc(Some(r2))) => r1 == r2,
            (Self::Fs(None), Self::Fs(_)) => true,
            (Self::Fs(Some(s1)), Self::Fs(Some(s2))) => s1 == s2,
            (Self::Net(None), Self::Net(_)) => true,
            (Self::Net(Some(s1)), Self::Net(Some(s2))) => s1 == s2,
            (Self::Ffi(None), Self::Ffi(_)) => true,
            (Self::Ffi(Some(s1)), Self::Ffi(Some(s2))) => s1 == s2,
            (Self::State(None), Self::State(_)) => true,
            (Self::State(Some(s1)), Self::State(Some(s2))) => s1 == s2,
            (a, b) => a == b,
        }
    }

    pub fn is_privileged(&self) -> bool {
        matches!(
            self,
            Self::Fs(_) | Self::Net(_) | Self::Ffi(_) | Self::Clock | Self::Io | Self::Hw
        )
    }
}

impl std::fmt::Display for EffectLabel {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Pure => write!(f, "pure"),
            Self::Alloc(None) => write!(f, "alloc"),
            Self::Alloc(Some(r)) => write!(f, "alloc<{r}>"),
            Self::Div => write!(f, "div"),
            Self::Io => write!(f, "io"),
            Self::Net(None) => write!(f, "net"),
            Self::Net(Some(s)) => write!(f, "net.{s}"),
            Self::Fs(None) => write!(f, "fs"),
            Self::Fs(Some(s)) => write!(f, "fs.{s}"),
            Self::Ffi(None) => write!(f, "ffi"),
            Self::Ffi(Some(s)) => write!(f, "ffi.{s}"),
            Self::Clock => write!(f, "clock"),
            Self::State(None) => write!(f, "state"),
            Self::State(Some(s)) => write!(f, "state<{s}>"),
            Self::Prob => write!(f, "prob"),
            Self::Resource => write!(f, "resource"),
            Self::Hw => write!(f, "hw"),
            Self::Fail => write!(f, "fail"),
            Self::Custom(c) => write!(f, "{c}"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct EffectRow {
    pub effects: BTreeSet<EffectLabel>,
    pub row_var: Option<String>,
}

impl EffectRow {
    pub fn empty() -> Self {
        Self {
            effects: BTreeSet::new(),
            row_var: None,
        }
    }

    pub fn pure() -> Self {
        let mut effects = BTreeSet::new();
        effects.insert(EffectLabel::Pure);
        Self {
            effects,
            row_var: None,
        }
    }

    pub fn from_strings(strings: &[String]) -> Self {
        if strings.is_empty() || strings.iter().any(|s| s.trim() == "pure") {
            return Self::pure();
        }
        let mut effects = BTreeSet::new();
        for s in strings {
            effects.insert(EffectLabel::parse(s));
        }
        Self {
            effects,
            row_var: None,
        }
    }

    pub fn is_pure(&self) -> bool {
        self.effects.is_empty()
            || (self.effects.len() == 1 && self.effects.contains(&EffectLabel::Pure))
    }

    pub fn insert(&mut self, label: EffectLabel) {
        if label != EffectLabel::Pure {
            self.effects.remove(&EffectLabel::Pure);
        } else if !self.effects.is_empty() {
            return;
        }
        self.effects.insert(label);
    }

    pub fn remove(&mut self, label: &EffectLabel) {
        self.effects.remove(label);
    }

    pub fn union_with(&mut self, other: &EffectRow) {
        for eff in &other.effects {
            if *eff != EffectLabel::Pure {
                self.insert(eff.clone());
            }
        }
    }

    pub fn contains_subsuming(&self, observed: &EffectLabel) -> bool {
        if self.is_pure() {
            return matches!(observed, EffectLabel::Pure);
        }
        self.effects.iter().any(|decl| decl.subsumes(observed))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FunctionEffectReport {
    pub declared: EffectRow,
    pub observed: EffectRow,
    pub is_pure: bool,
    pub discharged_regions: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct EffectSummary {
    pub functions: BTreeMap<String, FunctionEffectReport>,
    pub module_observed: BTreeSet<EffectLabel>,
    pub duration_us: u64,
}

pub trait EffectChecker {
    fn check_effects(&self, module: &WireModule) -> Result<EffectSummary, VerificationError>;
}

/// Returns `true` if `name` is a canonical AXIOM `[pure]` integer-to-integer bitvector cast intrinsic.
pub fn is_v40_pure_int_cast_intrinsic(name: &str) -> bool {
    matches!(
        name,
        "u32_to_u64"
            | "u64_to_u32"
            | "u32_to_i64"
            | "i32_to_i64"
            | "i64_to_i32"
            | "u64_to_i64"
            | "i64_to_u64"
    )
}

/// Returns `true` if `name` is a canonical AXIOM `v4.0` `[pure]` built-in math, cast,
/// pixel-pack, or read-only slice intrinsic.
pub fn is_v40_pure_intrinsic(name: &str) -> bool {
    is_v40_pure_int_cast_intrinsic(name)
        || matches!(
            name,
            "abs_f64"
                | "abs_f32"
                | "min_f64"
                | "min_f32"
                | "max_f64"
                | "max_f32"
                | "floor_f64"
                | "floor_f32"
                | "fma_f64"
                | "fma_f32"
                | "sqrt_f64"
                | "sqrt_f32"
                | "rsqrt_f64"
                | "rsqrt_f32"
                | "sin_f64"
                | "sin_f32"
                | "cos_f64"
                | "cos_f32"
                | "exp_f64"
                | "exp_f32"
                | "f64_to_f32"
                | "f32_to_f64"
                | "i64_to_f64"
                | "i32_to_f64"
                | "u32_to_f64"
                | "u64_to_f64"
                | "i64_to_f32"
                | "i32_to_f32"
                | "u32_to_f32"
                | "u64_to_f32"
                | "f32_to_u32_sat"
                | "f32_to_u64_sat"
                | "f32_to_i64_sat"
                | "f64_to_u32_sat"
                | "f64_to_u64_sat"
                | "f64_to_i64_sat"
                | "pack_bgra8_f32"
                | "slice_load_f32"
                | "slice_load_f64"
        )
}

/// Returns `true` if `name` is a canonical AXIOM `v5.0` `[pure]` read-only slice intrinsic.
pub fn is_v50_pure_slice_intrinsic(name: &str) -> bool {
    matches!(
        name,
        "slice_len"
            | "slice_get_u64"
            | "slice_get_i64"
            | "slice_get_f64"
            | "slice_get_f32"
            | "slice_get_u8"
    )
}

/// Returns `true` if `name` is a canonical AXIOM `v5.0` `[mem]` mutable slice intrinsic.
pub fn is_v50_mem_slice_intrinsic(name: &str) -> bool {
    matches!(
        name,
        "slice_set_u64"
            | "slice_set_i64"
            | "slice_set_f64"
            | "slice_set_f32"
            | "slice_set_u8"
    )
}

/// Returns `true` if `name` is a canonical AXIOM `v4.0` `[mem]` typed linear-memory intrinsic.
pub fn is_v40_mem_intrinsic(name: &str) -> bool {
    matches!(
        name,
        "mem_load_f64"
            | "mem_store_f64"
            | "mem_load_f32"
            | "mem_store_f32"
            | "mem_load_u8"
            | "mem_store_u8"
    )
}

/// Returns `true` if `name` is a canonical AXIOM `v7.0` owned collection intrinsic (`Vec<T>` or `Str`).
pub fn is_v70_collection_intrinsic(name: &str) -> bool {
    axiom_codec::v70::is_vec_intrinsic(name) || axiom_codec::v70::is_str_intrinsic(name)
}

/// Returns `true` if `name` is one of the 7 canonical AXIOM `v7.0` WASI 0.2 capability I/O intrinsics.
pub fn is_v70_wasi_intrinsic(name: &str) -> bool {
    axiom_codec::v70::is_wasi_io_intrinsic(name)
}

#[derive(Default)]
pub struct StandardEffectChecker;

impl StandardEffectChecker {
    pub fn new() -> Self {
        Self
    }

    /// Infers observable effects of `expr` standalone (outside intra-module call resolution).
    pub fn infer_body_effects(&self, expr: &WireExpr) -> EffectRow {
        let mut discharged = Vec::new();
        let empty = HashMap::new();
        let mut obs = Self::infer_expr_effects(expr, &empty, "", &mut discharged);
        if obs.effects.is_empty() {
            obs.insert(EffectLabel::Pure);
        }
        obs
    }

    pub(crate) fn infer_expr_effects(
        expr: &WireExpr,
        module_effects: &HashMap<String, EffectRow>,
        current_func: &str,
        discharged_regions: &mut Vec<String>,
    ) -> EffectRow {
        let mut obs = EffectRow::empty();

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
            | WireExpr::DropReuse(_) => {}

            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r) => {
                obs.union_with(&Self::infer_expr_effects(
                    l,
                    module_effects,
                    current_func,
                    discharged_regions,
                ));
                obs.union_with(&Self::infer_expr_effects(
                    r,
                    module_effects,
                    current_func,
                    discharged_regions,
                ));
            }

            WireExpr::Binary(op, l, r) => {
                obs.union_with(&Self::infer_expr_effects(
                    l,
                    module_effects,
                    current_func,
                    discharged_regions,
                ));
                obs.union_with(&Self::infer_expr_effects(
                    r,
                    module_effects,
                    current_func,
                    discharged_regions,
                ));
                if op == "div" || op == "/" || op == "mod" || op == "%" {
                    obs.insert(EffectLabel::Div);
                }
            }

            WireExpr::Unary(_, inner)
            | WireExpr::Ret(inner)
            | WireExpr::FieldAccess(inner, _) => {
                obs.union_with(&Self::infer_expr_effects(
                    inner,
                    module_effects,
                    current_func,
                    discharged_regions,
                ));
            }

            WireExpr::Block(exprs) => {
                for e in exprs {
                    obs.union_with(&Self::infer_expr_effects(
                        e,
                        module_effects,
                        current_func,
                        discharged_regions,
                    ));
                }
            }

            WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
                obs.union_with(&Self::infer_expr_effects(
                    val,
                    module_effects,
                    current_func,
                    discharged_regions,
                ));
                obs.union_with(&Self::infer_expr_effects(
                    body,
                    module_effects,
                    current_func,
                    discharged_regions,
                ));
            }

            WireExpr::AssignMut(_, val, body) => {
                obs.union_with(&Self::infer_expr_effects(
                    val,
                    module_effects,
                    current_func,
                    discharged_regions,
                ));
                obs.union_with(&Self::infer_expr_effects(
                    body,
                    module_effects,
                    current_func,
                    discharged_regions,
                ));
            }

            WireExpr::Gamma(cond, then_b, else_b) => {
                obs.union_with(&Self::infer_expr_effects(
                    cond,
                    module_effects,
                    current_func,
                    discharged_regions,
                ));
                obs.union_with(&Self::infer_expr_effects(
                    then_b,
                    module_effects,
                    current_func,
                    discharged_regions,
                ));
                obs.union_with(&Self::infer_expr_effects(
                    else_b,
                    module_effects,
                    current_func,
                    discharged_regions,
                ));
            }

            WireExpr::Call(callee, args) => {
                if callee == "extern_import" {
                    return obs;
                }
                for a in args {
                    obs.union_with(&Self::infer_expr_effects(
                        a,
                        module_effects,
                        current_func,
                        discharged_regions,
                    ));
                }
                if let Some(wasi_eff) = axiom_codec::v70::wasi_intrinsic_required_effect(callee) {
                    obs.insert(EffectLabel::parse(wasi_eff));
                    if let Some(callee_effects) = module_effects.get(callee) {
                        obs.union_with(callee_effects);
                    }
                } else if callee == "mem_load_u64"
                    || is_v40_pure_intrinsic(callee)
                    || is_v50_pure_slice_intrinsic(callee)
                    || is_v70_collection_intrinsic(callee)
                {
                    if let Some(callee_effects) = module_effects.get(callee) {
                        obs.union_with(callee_effects);
                    }
                } else if callee == "mem_store_u64"
                    || is_v40_mem_intrinsic(callee)
                    || is_v50_mem_slice_intrinsic(callee)
                {
                    obs.insert(EffectLabel::parse("mem"));
                    if let Some(callee_effects) = module_effects.get(callee) {
                        obs.union_with(callee_effects);
                    }
                } else if callee != current_func {
                    if let Some(callee_effects) = module_effects.get(callee) {
                        obs.union_with(callee_effects);
                    } else if crate::is_cross_module_callee(callee) {
                        // Unannotated `<mod>__<fn>` cross-module calls default to `[pure]`
                        // (verified at link time via `WitHost::instantiate_linked` PCC gate).
                    } else {
                        obs.insert(EffectLabel::Ffi(Some(callee.clone())));
                    }
                }
            }

            WireExpr::DialectOp {
                dialect, op, args, ..
            } => {
                for a in args {
                    obs.union_with(&Self::infer_expr_effects(
                        a,
                        module_effects,
                        current_func,
                        discharged_regions,
                    ));
                }
                match dialect.as_str() {
                    "core" | "tensor.verified" | "autodiff" | "inet.parallel" => {}
                    "io" => obs.insert(EffectLabel::Io),
                    "net" => obs.insert(EffectLabel::Net(Some(op.clone()))),
                    "fs" => obs.insert(EffectLabel::Fs(Some(op.clone()))),
                    "ffi" => obs.insert(EffectLabel::Ffi(Some(op.clone()))),
                    "clock" => obs.insert(EffectLabel::Clock),
                    "agent.prob" | "prob" => obs.insert(EffectLabel::Prob),
                    "resource" => obs.insert(EffectLabel::Resource),
                    "hw" | "hw.spatial" => obs.insert(EffectLabel::Hw),
                    "state" => obs.insert(EffectLabel::State(if op.is_empty() {
                        None
                    } else {
                        Some(op.clone())
                    })),
                    "fail" => obs.insert(EffectLabel::Fail),
                    other => {
                        let label = if op.is_empty() {
                            other.to_string()
                        } else {
                            format!("{other}.{op}")
                        };
                        obs.insert(EffectLabel::Custom(label));
                    }
                }
            }

            WireExpr::RegionAlloc(region, _, args) => {
                for a in args {
                    obs.union_with(&Self::infer_expr_effects(
                        a,
                        module_effects,
                        current_func,
                        discharged_regions,
                    ));
                }
                obs.insert(EffectLabel::Alloc(Some(region.clone())));
            }

            WireExpr::RegionScope(region, body) => {
                let mut body_effects = Self::infer_expr_effects(
                    body,
                    module_effects,
                    current_func,
                    discharged_regions,
                );
                body_effects.remove(&EffectLabel::Alloc(Some(region.clone())));
                discharged_regions.push(region.clone());
                obs.union_with(&body_effects);
            }

            WireExpr::Reuse(_, _, args) => {
                for a in args {
                    obs.union_with(&Self::infer_expr_effects(
                        a,
                        module_effects,
                        current_func,
                        discharged_regions,
                    ));
                }
            }
        }

        obs
    }
}

impl EffectChecker for StandardEffectChecker {
    fn check_effects(&self, module: &WireModule) -> Result<EffectSummary, VerificationError> {
        let start = std::time::Instant::now();
        let mut module_decl_effects = HashMap::new();
        let mut funcs: Vec<&WireFunc> = Vec::new();

        for decl in &module.decls {
            if let WireDecl::Func(f) = decl {
                module_decl_effects.insert(f.name.clone(), EffectRow::from_strings(&f.effects));
                funcs.push(f);
            }
        }

        // Propagate inferred body effects across intra-module calls to a fixed point
        let mut effective_map = module_decl_effects.clone();
        for _ in 0..funcs.len().max(1) {
            let mut changed = false;
            for f in &funcs {
                let mut dummy_discharged = Vec::new();
                let obs = Self::infer_expr_effects(
                    &f.body,
                    &effective_map,
                    &f.name,
                    &mut dummy_discharged,
                );
                let entry = effective_map.get_mut(&f.name).unwrap();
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
        let mut module_observed = BTreeSet::new();

        for f in funcs {
            let mut discharged = Vec::new();
            let mut observed =
                Self::infer_expr_effects(&f.body, &effective_map, &f.name, &mut discharged);
            if observed.effects.is_empty() {
                observed.insert(EffectLabel::Pure);
            }

            let declared = module_decl_effects.get(&f.name).unwrap();
            let is_pure = declared.is_pure();

            for obs_eff in &observed.effects {
                if *obs_eff == EffectLabel::Pure {
                    continue;
                }
                module_observed.insert(obs_eff.clone());

                if is_pure {
                    return Err(VerificationError::EffectRowViolation {
                        function_name: f.name.clone(),
                        observed_effect: obs_eff.to_string(),
                        declared_effects: vec!["pure".into()],
                        is_pure: true,
                        message: format!(
                            "Purity violation in function '{}': declared [pure] but executed effect '{}'",
                            f.name, obs_eff
                        ),
                        actionable_guidance: format!(
                            "Pure functions cannot execute side effects. Remove '{obs_eff}' or declare 'with [{obs_eff}]'"
                        ),
                    });
                }

                if !declared.contains_subsuming(obs_eff) {
                    return Err(VerificationError::EffectRowViolation {
                        function_name: f.name.clone(),
                        observed_effect: obs_eff.to_string(),
                        declared_effects: f.effects.clone(),
                        is_pure: false,
                        message: format!(
                            "Effect row violation in function '{}': undeclared effect '{}' (declared: [{}])",
                            f.name,
                            obs_eff,
                            f.effects.join(", ")
                        ),
                        actionable_guidance: format!(
                            "Add '{}' to the function effect signature: 'with [{}, {}]'",
                            obs_eff,
                            f.effects.join(", "),
                            obs_eff
                        ),
                    });
                }
            }

            reports.insert(
                f.name.clone(),
                FunctionEffectReport {
                    declared: declared.clone(),
                    observed,
                    is_pure,
                    discharged_regions: discharged,
                },
            );
        }

        Ok(EffectSummary {
            functions: reports,
            module_observed,
            duration_us: start.elapsed().as_micros() as u64,
        })
    }
}
