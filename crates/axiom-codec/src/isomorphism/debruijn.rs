#![forbid(unsafe_code)]

use crate::diagnostic::{DiagnosticGraph, SourceSpan};
use crate::parser::surface::{
    SurfaceDecl, SurfaceExpr, SurfaceFunc, SurfaceMatchArm, SurfaceModule, SurfaceParam,
    SurfacePattern, SurfaceVariant,
};
use crate::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use std::collections::{HashMap, HashSet};

pub(crate) const MUTUAL_GROUP_PREFIX: &str = "__axiom_mutual_group_";
pub(crate) const USE_MODULE_PREFIX: &str = "__axiom_use__";
pub(crate) const ENUM_TAG_FIELD: &str = "__axiom_enum_tag";
pub(crate) const VARIANT_FIELD_PREFIX: &str = "__variant__";
pub(crate) const TYPE_ARG_ATTR_KEY: &str = "__type_arg__";

#[derive(Default, Debug, Clone)]
pub struct LexicalEnv {
    pub stack: Vec<String>,
}

impl LexicalEnv {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push(&mut self, name: impl Into<String>) {
        self.stack.push(name.into());
    }

    pub fn pop(&mut self) {
        self.stack.pop();
    }

    pub fn depth(&self) -> usize {
        self.stack.len()
    }

    pub fn resolve(&self, name: &str) -> WireExpr {
        if let Some(pos) = self.stack.iter().rev().position(|s| s == name) {
            WireExpr::Var(pos as u32)
        } else {
            WireExpr::FreeVar(name.to_string())
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ScopeMode {
    /// Standalone expression lowering (`lower_expr`): keeps unbound identifiers as `FreeVar`.
    Open,
    /// Closed function `requires` / `body`: rejects all unbound identifiers (including `"ret"`).
    ClosedFunc,
    /// Closed function `ensures`: allows `"ret"` -> `FreeVar("ret")`, rejecting other unbound identifiers.
    ClosedEnsures,
}

#[derive(Default)]
pub(crate) struct LowerTypeCtx {
    type_defs: HashMap<String, Vec<String>>,
    type_defs_full: HashMap<String, Vec<(String, String)>>,
    enum_defs: HashMap<String, Vec<SurfaceVariant>>,
    generic_type_params: HashMap<String, Vec<String>>,
    generic_func_params: HashMap<String, Vec<String>>,
    variant_owners: HashMap<String, Vec<(String, usize)>>,
    func_sigs: HashMap<String, (Vec<String>, String)>,
}

#[derive(Default)]
struct LiftTypeCtx {
    type_defs: HashMap<String, Vec<String>>,
    type_defs_full: HashMap<String, Vec<(String, String)>>,
    enum_defs: HashMap<String, Vec<SurfaceVariant>>,
    generic_type_params: HashMap<String, Vec<String>>,
    func_ret_types: HashMap<String, String>,
    current_ret_type: Option<String>,
}

pub(crate) fn subst_type_vars_str(ty: &str, mapping: &HashMap<String, String>) -> String {
    if mapping.is_empty() {
        return ty.to_string();
    }
    let mut out = String::with_capacity(ty.len());
    let mut cur = String::new();
    let mut in_quotes = false;
    let mut escaped = false;
    for ch in ty.chars() {
        if in_quotes {
            out.push(ch);
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_quotes = false;
            }
            continue;
        }
        if ch == '"' {
            if !cur.is_empty() {
                if let Some(rep) = mapping.get(&cur) {
                    out.push_str(rep);
                } else {
                    out.push_str(&cur);
                }
                cur.clear();
            }
            out.push(ch);
            in_quotes = true;
            continue;
        }
        if ch.is_ascii_alphanumeric() || ch == '_' {
            cur.push(ch);
        } else {
            if !cur.is_empty() {
                if let Some(rep) = mapping.get(&cur) {
                    out.push_str(rep);
                } else {
                    out.push_str(&cur);
                }
                cur.clear();
            }
            out.push(ch);
        }
    }
    if !cur.is_empty() {
        if let Some(rep) = mapping.get(&cur) {
            out.push_str(rep);
        } else {
            out.push_str(&cur);
        }
    }
    out
}

fn build_tparam_map(tparams: &[String], targs: &[String]) -> HashMap<String, String> {
    let mut m = HashMap::new();
    if tparams.len() == targs.len() {
        for (tp, ta) in tparams.iter().zip(targs.iter()) {
            m.insert(tp.clone(), ta.clone());
        }
    }
    m
}

fn lookup_enum_variants_for_type<'a>(
    st: &str,
    ctx: &'a LowerTypeCtx,
) -> Option<(&'a str, Vec<SurfaceVariant>)> {
    let base_st = strip_region_suffix(st);
    if let Some((k, vs)) = ctx.enum_defs.get_key_value(base_st) {
        return Some((k.as_str(), vs.clone()));
    }
    let (enum_base, targs) = crate::wire::ast::split_generic_header(base_st);
    let (k, vs) = ctx.enum_defs.get_key_value(enum_base)?;
    if !targs.is_empty() {
        if let Some(tparams) = ctx.generic_type_params.get(enum_base) {
            let m = build_tparam_map(tparams, &targs);
            if !m.is_empty() {
                let subst_vs = vs
                    .iter()
                    .map(|sv| SurfaceVariant {
                        name: sv.name.clone(),
                        fields: sv
                            .fields
                            .iter()
                            .map(|(fnm, fty)| (fnm.clone(), subst_type_vars_str(fty, &m)))
                            .collect(),
                    })
                    .collect();
                return Some((k.as_str(), subst_vs));
            }
        }
    }
    Some((k.as_str(), vs.clone()))
}

/// Lowering: T_{A -> B} transforms Surface AST to de Bruijn indexed Wire AST
pub fn lower_expr(expr: &SurfaceExpr, env: &mut LexicalEnv) -> Result<WireExpr, DiagnosticGraph> {
    let mut var_types = Vec::new();
    lower_expr_ctx(expr, env, &mut var_types, None, None, ScopeMode::Open)
}

fn default_span() -> SourceSpan {
    SourceSpan {
        start_line: 1,
        start_col: 1,
        end_line: 1,
        end_col: 1,
    }
}

fn strip_region_suffix(ty: &str) -> &str {
    crate::v70::strip_mut_and_region(ty)
}

fn resolve_enum_name_for_lowering(
    raw_ret: String,
    enum_defs: &HashMap<String, Vec<SurfaceVariant>>,
) -> String {
    let (base, args) = crate::wire::ast::split_generic_header(&raw_ret);
    if !args.is_empty() {
        let mangled = crate::monomorphize::mangle_inst_name(base, &args);
        if enum_defs.contains_key(&mangled) {
            return mangled;
        }
    }
    raw_ret
}

fn infer_v70_surface_call_ret_type(
    func: &str,
    type_args: &[String],
    args: &[SurfaceExpr],
    var_types: &mut Vec<(String, Option<String>)>,
    ctx: Option<&LowerTypeCtx>,
    strict: bool,
) -> Option<String> {
    if !crate::v70::is_v70_intrinsic(func) {
        return None;
    }
    let vec_elem = if let Some(ta) = type_args.first() {
        Some(ta.clone())
    } else if crate::v70::is_vec_intrinsic(func) {
        args.first()
            .and_then(|a0| infer_surface_expr_type_mode(a0, var_types, ctx, strict))
            .and_then(|ty| crate::v70::parse_vec_type(&ty).map(|(_, elem)| elem))
    } else {
        None
    };
    let ret = crate::v70::resolve_v70_intrinsic_ret_type(func, vec_elem.as_deref())?;
    if let Some(c) = ctx {
        Some(resolve_enum_name_for_lowering(ret, &c.enum_defs))
    } else {
        Some(ret)
    }
}

fn infer_v70_wire_call_ret_type(
    func: &str,
    args: &[WireExpr],
    wire_var_types: &mut Vec<Option<String>>,
    ctx: &LiftTypeCtx,
) -> Option<String> {
    if !crate::v70::is_v70_intrinsic(func) {
        return None;
    }
    let (_, explicit_targs) = crate::wire::ast::split_generic_header(func);
    let vec_elem = if let Some(ta) = explicit_targs.first() {
        Some(ta.clone())
    } else if crate::v70::is_vec_intrinsic(func) {
        args.first()
            .and_then(|a0| infer_wire_expr_type(a0, wire_var_types, ctx))
            .and_then(|ty| crate::v70::parse_vec_type(&ty).map(|(_, elem)| elem))
    } else {
        None
    };
    let ret = crate::v70::resolve_v70_intrinsic_ret_type(func, vec_elem.as_deref())?;
    Some(resolve_enum_name_for_lowering(ret, &ctx.enum_defs))
}

pub(crate) fn enum_to_wire_fields(variants: &[SurfaceVariant]) -> Vec<(String, String)> {
    let mut fields = Vec::new();
    fields.push((ENUM_TAG_FIELD.to_string(), "u64".to_string()));
    for (v_idx, v) in variants.iter().enumerate() {
        if v.fields.is_empty() {
            fields.push((
                format!("{VARIANT_FIELD_PREFIX}{v_idx}__{}____unit", v.name),
                "u64".to_string(),
            ));
        } else {
            for (fnm, fty) in &v.fields {
                fields.push((
                    format!("{VARIANT_FIELD_PREFIX}{v_idx}__{}__{fnm}", v.name),
                    fty.clone(),
                ));
            }
        }
    }
    fields
}

pub(crate) fn parse_wire_enum_typedef(fields: &[(String, String)]) -> Option<Vec<SurfaceVariant>> {
    if fields.len() < 2 || fields[0].0 != ENUM_TAG_FIELD || fields[0].1 != "u64" {
        return None;
    }
    let mut variants: Vec<SurfaceVariant> = Vec::new();
    for (fname, fty) in &fields[1..] {
        let rest = fname.strip_prefix(VARIANT_FIELD_PREFIX)?;
        let (idx_str, rest2) = rest.split_once("__")?;
        let v_idx: usize = idx_str.parse().ok()?;
        let (v_name, payload_fname) = if let Some(vn) = rest2.strip_suffix("____unit") {
            (vn, "__unit")
        } else {
            rest2.rsplit_once("__")?
        };
        if v_name.is_empty() || payload_fname.is_empty() {
            return None;
        }
        if v_idx == variants.len() {
            let mut v_fields = Vec::new();
            if payload_fname != "__unit" {
                v_fields.push((payload_fname.to_string(), fty.clone()));
            } else if fty != "u64" {
                return None;
            }
            variants.push(SurfaceVariant {
                name: v_name.to_string(),
                fields: v_fields,
            });
        } else if v_idx + 1 == variants.len() {
            let last = variants.last_mut()?;
            if last.name != v_name || payload_fname == "__unit" {
                return None;
            }
            last.fields.push((payload_fname.to_string(), fty.clone()));
        } else {
            return None;
        }
    }
    if variants.is_empty() {
        None
    } else {
        Some(variants)
    }
}

fn default_zero_wire_expr(
    ty: &str,
    type_defs_full: &HashMap<String, Vec<(String, String)>>,
    depth: usize,
) -> WireExpr {
    if depth > 16 {
        return WireExpr::ConstU64(0);
    }
    let base = strip_region_suffix(ty);
    match base {
        "u8" | "u16" | "u32" | "u64" => WireExpr::ConstU64(0),
        "i8" | "i16" | "i32" | "i64" => WireExpr::ConstI64(0),
        "f32" | "f64" => WireExpr::ConstF64(0),
        "bool" => WireExpr::ConstBool(false),
        "unit" => WireExpr::ConstUnit,
        s if s.starts_with('&') => WireExpr::ConstU64(0),
        other => {
            if let Some(fields) = type_defs_full.get(other) {
                let args = fields
                    .iter()
                    .map(|(_, fty)| default_zero_wire_expr(fty, type_defs_full, depth + 1))
                    .collect();
                WireExpr::DialectOp {
                    dialect: "core".into(),
                    op: format!("ctor_{other}"),
                    args,
                    attrs: vec![],
                }
            } else {
                WireExpr::ConstU64(0)
            }
        }
    }
}

fn resolve_variant_owner<'a>(
    ctor: &str,
    explicit_type_args: &[String],
    provided_fields: &[(String, SurfaceExpr)],
    expected_ty: Option<&str>,
    var_types: &mut Vec<(String, Option<String>)>,
    ctx: &'a LowerTypeCtx,
) -> Option<&'a (String, usize)> {
    resolve_variant_owner_mode(
        ctor,
        explicit_type_args,
        provided_fields,
        expected_ty,
        var_types,
        ctx,
        false,
    )
}

fn resolve_variant_owner_mode<'a>(
    ctor: &str,
    explicit_type_args: &[String],
    provided_fields: &[(String, SurfaceExpr)],
    expected_ty: Option<&str>,
    var_types: &mut Vec<(String, Option<String>)>,
    ctx: &'a LowerTypeCtx,
    strict: bool,
) -> Option<&'a (String, usize)> {
    let owners = ctx.variant_owners.get(ctor)?;
    if !explicit_type_args.is_empty() {
        let gen_matches: Vec<&(String, usize)> = owners
            .iter()
            .filter(|(en, _)| {
                ctx.generic_type_params
                    .get(en.as_str())
                    .is_some_and(|tp| tp.len() == explicit_type_args.len())
            })
            .collect();
        if gen_matches.len() == 1 {
            return Some(gen_matches[0]);
        }
        if !strict {
            if let Some(&first_gen) = gen_matches.first() {
                return Some(first_gen);
            }
        }
    }
    if owners.len() == 1 && explicit_type_args.is_empty() {
        return owners.first();
    }
    if let Some(et) = expected_ty {
        let base_et = strip_region_suffix(et);
        let (et_base, et_args) = crate::wire::ast::split_generic_header(base_et);
        if !et_args.is_empty() {
            if let Some(found) = owners.iter().find(|(en, _)| {
                en == et_base
                    && ctx
                        .generic_type_params
                        .get(en.as_str())
                        .is_some_and(|tp| tp.len() == et_args.len())
            }) {
                return Some(found);
            }
        } else if let Some(found) = owners.iter().find(|(en, _)| {
            en == base_et && !ctx.generic_type_params.contains_key(en.as_str())
        }) {
            return Some(found);
        } else if let Some(found) = owners.iter().find(|(en, _)| en == et_base) {
            return Some(found);
        }
    }
    if !provided_fields.is_empty() {
        let inferred: Vec<(&str, Option<String>)> = provided_fields
            .iter()
            .map(|(fnm, ex)| {
                (
                    fnm.as_str(),
                    infer_surface_expr_type_mode(ex, var_types, Some(ctx), strict),
                )
            })
            .collect();
        let mut concrete_matches = Vec::new();
        let mut generic_matches = Vec::new();
        for owner in owners {
            if let Some(variants) = ctx.enum_defs.get(&owner.0) {
                if let Some(sv) = variants.get(owner.1) {
                    let tparams = ctx.generic_type_params.get(&owner.0);
                    if sv.fields.len() == inferred.len()
                        && inferred.iter().all(|(fnm, ity)| {
                            sv.fields.iter().any(|(decl_fnm, decl_fty)| {
                                if decl_fnm != fnm {
                                    return false;
                                }
                                let decl_base = strip_region_suffix(decl_fty);
                                if tparams.is_some_and(|tp| tp.iter().any(|p| p == decl_base)) {
                                    return true;
                                }
                                ity.as_deref()
                                    .is_none_or(|t| strip_region_suffix(t) == decl_base)
                            })
                        })
                    {
                        if tparams.is_some() {
                            generic_matches.push(owner);
                        } else {
                            concrete_matches.push(owner);
                        }
                    }
                }
            }
        }
        if concrete_matches.len() == 1 {
            return Some(concrete_matches[0]);
        }
        if concrete_matches.is_empty() && generic_matches.len() == 1 {
            return Some(generic_matches[0]);
        }
        if !strict {
            if let Some(&first_match) = concrete_matches.first().or_else(|| generic_matches.first())
            {
                return Some(first_match);
            }
        }
    }
    if strict {
        None
    } else {
        owners.first()
    }
}

fn infer_surface_expr_type(
    expr: &SurfaceExpr,
    var_types: &mut Vec<(String, Option<String>)>,
    ctx: Option<&LowerTypeCtx>,
) -> Option<String> {
    infer_surface_expr_type_mode(expr, var_types, ctx, true)
        .or_else(|| infer_surface_expr_type_mode(expr, var_types, ctx, false))
}

fn infer_surface_expr_type_mode(
    expr: &SurfaceExpr,
    var_types: &mut Vec<(String, Option<String>)>,
    ctx: Option<&LowerTypeCtx>,
    strict: bool,
) -> Option<String> {
    match expr {
        SurfaceExpr::Var(name) | SurfaceExpr::Dup(name) => {
            if let Some((_, ty)) = var_types.iter().rev().find(|(n, _)| n == name) {
                return ty.clone();
            }
            if matches!(expr, SurfaceExpr::Var(_)) {
                if let Some(c) = ctx {
                    if let Some(owners) = c.variant_owners.get(name.as_str()) {
                        if !strict || owners.len() == 1 {
                            if let Some((enum_name, v_idx)) = owners.first() {
                                if c.enum_defs
                                    .get(enum_name)
                                    .and_then(|vs| vs.get(*v_idx))
                                    .is_some_and(|sv| sv.fields.is_empty())
                                {
                                    return Some(enum_name.clone());
                                }
                            }
                        }
                    }
                }
            }
            None
        }
        SurfaceExpr::RecordConstruct {
            ctor,
            type_args,
            fields,
        } => {
            if let Some(c) = ctx {
                if c.type_defs_full.contains_key(ctor.as_str())
                    && !c.enum_defs.contains_key(ctor.as_str())
                {
                    return Some(crate::wire::ast::format_generic_header(ctor, type_args));
                }
                if c.variant_owners.contains_key(ctor.as_str()) {
                    return resolve_variant_owner_mode(
                        ctor,
                        type_args,
                        fields,
                        None,
                        var_types,
                        c,
                        strict,
                    )
                    .map(|(enum_name, _)| {
                        crate::wire::ast::format_generic_header(enum_name, type_args)
                    });
                }
            }
            Some(crate::wire::ast::format_generic_header(ctor, type_args))
        }
        SurfaceExpr::Reuse { ctor, .. } | SurfaceExpr::RegionAlloc { ctor, .. } => {
            Some(ctor.clone())
        }
        SurfaceExpr::FieldAccess { target, field } => {
            let target_ty = infer_surface_expr_type_mode(target, var_types, ctx, strict)?;
            let base = strip_region_suffix(&target_ty);
            let c = ctx?;
            if let Some(td) = c.type_defs_full.get(base) {
                return td
                    .iter()
                    .find(|(fname, _)| fname == field)
                    .map(|(_, fty)| fty.clone());
            }
            let (td_base, targs) = crate::wire::ast::split_generic_header(base);
            let td = c.type_defs_full.get(td_base)?;
            let raw_fty = td
                .iter()
                .find(|(fname, _)| fname == field)
                .map(|(_, fty)| fty.clone())?;
            if let Some(tparams) = c.generic_type_params.get(td_base) {
                let m = build_tparam_map(tparams, &targs);
                return Some(subst_type_vars_str(&raw_fty, &m));
            }
            Some(raw_fty)
        }
        SurfaceExpr::Call {
            func,
            type_args,
            args,
        } => {
            if let Some(v70_ret) = infer_v70_surface_call_ret_type(func, type_args, args, var_types, ctx, strict) {
                return Some(v70_ret);
            }
            ctx.and_then(|c| {
                let (_, ret) = c.func_sigs.get(func.as_str())?;
                if !type_args.is_empty() {
                    if let Some(tparams) = c.generic_func_params.get(func.as_str()) {
                        let m = build_tparam_map(tparams, type_args);
                        return Some(subst_type_vars_str(ret, &m));
                    }
                }
                Some(ret.clone())
            })
        }
        SurfaceExpr::ConstU64(_) => Some("u64".into()),
        SurfaceExpr::ConstI64(_) => Some("i64".into()),
        SurfaceExpr::ConstF64(_) => Some("f64".into()),
        SurfaceExpr::ConstBool(_) => Some("bool".into()),
        SurfaceExpr::ConstUnit => Some("unit".into()),
        SurfaceExpr::StringLit(_) => Some("string".into()),
        SurfaceExpr::Unary { op, expr: inner } if op == "-" => {
            infer_surface_expr_type_mode(inner, var_types, ctx, strict).or(Some("i64".into()))
        }
        SurfaceExpr::Let { name, val, body } | SurfaceExpr::LetMut { name, val, body } => {
            let v_ty = infer_surface_expr_type(val, var_types, ctx);
            var_types.push((name.clone(), v_ty));
            let b_ty = infer_surface_expr_type_mode(body, var_types, ctx, strict);
            var_types.pop();
            b_ty
        }
        SurfaceExpr::AssignMut { body, .. } => {
            infer_surface_expr_type_mode(body, var_types, ctx, strict)
        }
        SurfaceExpr::Loop { init, .. } => init
            .last()
            .and_then(|(_, e)| infer_surface_expr_type_mode(e, var_types, ctx, strict)),
        SurfaceExpr::If {
            then_branch,
            else_branch,
            ..
        } => infer_surface_expr_type_mode(then_branch, var_types, ctx, strict)
            .or_else(|| infer_surface_expr_type_mode(else_branch, var_types, ctx, strict)),
        SurfaceExpr::Match { arms, .. } => {
            for arm in arms {
                if let Some(ty) = infer_surface_expr_type_mode(&arm.body, var_types, ctx, strict) {
                    return Some(ty);
                }
            }
            None
        }
        SurfaceExpr::Block(exprs) => exprs
            .last()
            .and_then(|e| infer_surface_expr_type_mode(e, var_types, ctx, strict)),
        SurfaceExpr::Ret(inner) | SurfaceExpr::RegionScope { body: inner, .. } => {
            infer_surface_expr_type_mode(inner, var_types, ctx, strict)
        }
        _ => None,
    }
}

#[derive(Debug, Clone)]
enum ClassifiedEnumArm {
    Variant {
        v_idx: usize,
        fields: Vec<(String, String)>,
    },
    Wildcard,
    BindVar(String),
}

#[allow(clippy::too_many_arguments)]
fn lower_enum_pattern_fields(
    v_idx: usize,
    variant: &SurfaceVariant,
    fields: &[(String, String)],
    body: &SurfaceExpr,
    scrut_pos: usize,
    env: &mut LexicalEnv,
    var_types: &mut Vec<(String, Option<String>)>,
    ctx: &LowerTypeCtx,
    expected_ty: Option<&str>,
    mode: ScopeMode,
) -> Result<WireExpr, DiagnosticGraph> {
    if let Some(((fname, binding), rest)) = fields.split_first() {
        if binding == "_" {
            return lower_enum_pattern_fields(
                v_idx,
                variant,
                rest,
                body,
                scrut_pos,
                env,
                var_types,
                ctx,
                expected_ty,
                mode,
            );
        }
        let scrut_idx = (env.depth() - 1 - scrut_pos) as u32;
        let wire_field = format!("{VARIANT_FIELD_PREFIX}{v_idx}__{}__{fname}", variant.name);
        let proj = WireExpr::FieldAccess(Box::new(WireExpr::Var(scrut_idx)), wire_field);
        let field_ty = variant
            .fields
            .iter()
            .find(|(n, _)| n == fname)
            .map(|(_, t)| t.clone());
        env.push(binding.clone());
        var_types.push((binding.clone(), field_ty));
        let inner = lower_enum_pattern_fields(
            v_idx,
            variant,
            rest,
            body,
            scrut_pos,
            env,
            var_types,
            ctx,
            expected_ty,
            mode,
        );
        var_types.pop();
        env.pop();
        Ok(WireExpr::Let(Box::new(proj), Box::new(inner?)))
    } else {
        lower_expr_ctx(body, env, var_types, Some(ctx), expected_ty, mode)
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_enum_match(
    enum_name: &str,
    variants: &[SurfaceVariant],
    scrutinee: &SurfaceExpr,
    arms: &[SurfaceMatchArm],
    env: &mut LexicalEnv,
    var_types: &mut Vec<(String, Option<String>)>,
    ctx: &LowerTypeCtx,
    expected_ty: Option<&str>,
    mode: ScopeMode,
) -> Result<WireExpr, DiagnosticGraph> {
    let mut classified = Vec::with_capacity(arms.len());
    for arm in arms {
        match &arm.pattern {
            SurfacePattern::Wildcard => classified.push(ClassifiedEnumArm::Wildcard),
            SurfacePattern::Var(v) if v == "_" => classified.push(ClassifiedEnumArm::Wildcard),
            SurfacePattern::Var(v) => {
                if let Some(v_idx) = variants.iter().position(|sv| sv.name == *v) {
                    if !variants[v_idx].fields.is_empty() {
                        return Err(DiagnosticGraph::error(
                            "E0104_NON_EXHAUSTIVE_MATCH",
                            format!(
                                "Variant '{v}' of sum type '{enum_name}' has payload fields and must be matched as '{v} {{ ... }}'"
                            ),
                            default_span(),
                            Some(format!("Destructure payload fields of '{v}' in match pattern.")),
                        ));
                    }
                    classified.push(ClassifiedEnumArm::Variant {
                        v_idx,
                        fields: vec![],
                    });
                } else if ctx.variant_owners.contains_key(v.as_str()) {
                    return Err(DiagnosticGraph::error(
                        "E0104_NON_EXHAUSTIVE_MATCH",
                        format!("Variant '{v}' is not a member of sum type '{enum_name}'"),
                        default_span(),
                        None,
                    ));
                } else {
                    classified.push(ClassifiedEnumArm::BindVar(v.clone()));
                }
            }
            SurfacePattern::Record { ctor, fields } => {
                let Some(v_idx) = variants.iter().position(|sv| sv.name == *ctor) else {
                    return Err(DiagnosticGraph::error(
                        "E0104_NON_EXHAUSTIVE_MATCH",
                        format!("Unknown variant '{ctor}' in match on sum type '{enum_name}'"),
                        default_span(),
                        Some(format!(
                            "Valid variants for '{enum_name}' are: {}",
                            variants
                                .iter()
                                .map(|sv| sv.name.as_str())
                                .collect::<Vec<_>>()
                                .join(", ")
                        )),
                    ));
                };
                let sv = &variants[v_idx];
                let mut seen = HashSet::new();
                for (fname, _) in fields {
                    if !seen.insert(fname.as_str()) {
                        return Err(DiagnosticGraph::error(
                            "E0104_NON_EXHAUSTIVE_MATCH",
                            format!(
                                "Duplicate payload field '{fname}' in variant pattern '{ctor}'"
                            ),
                            default_span(),
                            None,
                        ));
                    }
                    if !sv.fields.iter().any(|(decl_f, _)| decl_f == fname) {
                        return Err(DiagnosticGraph::error(
                            "E0104_NON_EXHAUSTIVE_MATCH",
                            format!(
                                "Variant '{ctor}' of '{enum_name}' has no payload field '{fname}'"
                            ),
                            default_span(),
                            None,
                        ));
                    }
                }
                classified.push(ClassifiedEnumArm::Variant {
                    v_idx,
                    fields: fields.clone(),
                });
            }
            SurfacePattern::LitU64(_) | SurfacePattern::LitI64(_) | SurfacePattern::LitBool(_) => {
                return Err(DiagnosticGraph::error(
                    "E0104_NON_EXHAUSTIVE_MATCH",
                    format!("Scalar literal pattern cannot match sum type '{enum_name}'"),
                    default_span(),
                    Some("Match sum types using their declared variant constructors.".into()),
                ));
            }
        }
    }

    let mut covered = vec![false; variants.len()];
    let mut catch_idx = None;
    for (idx, ca) in classified.iter().enumerate() {
        match ca {
            ClassifiedEnumArm::Variant { v_idx, .. } => {
                covered[*v_idx] = true;
            }
            ClassifiedEnumArm::Wildcard | ClassifiedEnumArm::BindVar(_) => {
                catch_idx = Some(idx);
                break;
            }
        }
    }

    if catch_idx.is_none() && !covered.iter().all(|&c| c) {
        let missing: Vec<&str> = variants
            .iter()
            .enumerate()
            .filter_map(|(i, sv)| if !covered[i] { Some(sv.name.as_str()) } else { None })
            .collect();
        return Err(DiagnosticGraph::error(
            "E0104_NON_EXHAUSTIVE_MATCH",
            format!(
                "Non-exhaustive match on sum type '{enum_name}': missing variant(s) {}",
                missing.join(", ")
            ),
            default_span(),
            Some("Cover all declared variants or add a catch-all 'case _ => ...' arm.".into()),
        ));
    }

    let w_scrut = lower_expr_ctx(
        scrutinee,
        env,
        var_types,
        Some(ctx),
        Some(enum_name),
        mode,
    )?;
    env.push("\0match_scrut");
    var_types.push(("\0match_scrut".into(), Some(enum_name.to_string())));
    let scrut_pos = env.depth() - 1;
    let last_idx = catch_idx.unwrap_or(arms.len() - 1);

    let mut lowered_bodies = Vec::with_capacity(last_idx + 1);
    for i in 0..=last_idx {
        let wb = match &classified[i] {
            ClassifiedEnumArm::Wildcard => {
                lower_expr_ctx(&arms[i].body, env, var_types, Some(ctx), expected_ty, mode)?
            }
            ClassifiedEnumArm::BindVar(v) => {
                let scrut_idx = (env.depth() - 1 - scrut_pos) as u32;
                env.push(v.clone());
                var_types.push((v.clone(), Some(enum_name.to_string())));
                let inner =
                    lower_expr_ctx(&arms[i].body, env, var_types, Some(ctx), expected_ty, mode);
                var_types.pop();
                env.pop();
                WireExpr::Let(Box::new(WireExpr::Var(scrut_idx)), Box::new(inner?))
            }
            ClassifiedEnumArm::Variant { v_idx, fields } => lower_enum_pattern_fields(
                *v_idx,
                &variants[*v_idx],
                fields,
                &arms[i].body,
                scrut_pos,
                env,
                var_types,
                ctx,
                expected_ty,
                mode,
            )?,
        };
        lowered_bodies.push(wb);
    }

    let scrut_idx_at_root = (env.depth() - 1 - scrut_pos) as u32;
    var_types.pop();
    env.pop();

    if last_idx == 0 {
        if let ClassifiedEnumArm::Variant { v_idx, fields } = &classified[0] {
            if fields.is_empty() {
                let cond_expr = WireExpr::Eq(
                    Box::new(WireExpr::FieldAccess(
                        Box::new(WireExpr::Var(scrut_idx_at_root)),
                        ENUM_TAG_FIELD.into(),
                    )),
                    Box::new(WireExpr::ConstU64(*v_idx as u64)),
                );
                let b = lowered_bodies.remove(0);
                return Ok(WireExpr::Let(
                    Box::new(w_scrut),
                    Box::new(WireExpr::Gamma(
                        Box::new(cond_expr),
                        Box::new(b.clone()),
                        Box::new(b),
                    )),
                ));
            }
        }
        return Ok(WireExpr::Let(
            Box::new(w_scrut),
            Box::new(lowered_bodies.remove(0)),
        ));
    }

    let mut acc = lowered_bodies[last_idx].clone();
    for i in (0..last_idx).rev() {
        let cond_expr = match &classified[i] {
            ClassifiedEnumArm::Variant { v_idx, .. } => WireExpr::Eq(
                Box::new(WireExpr::FieldAccess(
                    Box::new(WireExpr::Var(scrut_idx_at_root)),
                    ENUM_TAG_FIELD.into(),
                )),
                Box::new(WireExpr::ConstU64(*v_idx as u64)),
            ),
            _ => WireExpr::ConstBool(true),
        };
        acc = WireExpr::Gamma(
            Box::new(cond_expr),
            Box::new(lowered_bodies[i].clone()),
            Box::new(acc),
        );
    }

    Ok(WireExpr::Let(Box::new(w_scrut), Box::new(acc)))
}

#[allow(clippy::too_many_arguments)]
fn lower_enum_variant_construct(
    enum_name: &str,
    v_idx: usize,
    variants: &[SurfaceVariant],
    explicit_type_args: &[String],
    provided_fields: &[(String, SurfaceExpr)],
    expected_ty: Option<&str>,
    env: &mut LexicalEnv,
    var_types: &mut Vec<(String, Option<String>)>,
    ctx: &LowerTypeCtx,
    mode: ScopeMode,
) -> Result<WireExpr, DiagnosticGraph> {
    let subst_map = if let Some(tparams) = ctx.generic_type_params.get(enum_name) {
        if !explicit_type_args.is_empty() {
            build_tparam_map(tparams, explicit_type_args)
        } else if let Some(et) = expected_ty {
            let (et_base, et_args) = crate::wire::ast::split_generic_header(strip_region_suffix(et));
            if et_base == enum_name {
                build_tparam_map(tparams, &et_args)
            } else {
                HashMap::new()
            }
        } else {
            HashMap::new()
        }
    } else {
        HashMap::new()
    };

    let active_v = &variants[v_idx];
    let mut seen = HashSet::new();
    for (fname, _) in provided_fields {
        if !seen.insert(fname.as_str()) {
            return Err(DiagnosticGraph::error(
                "E0103_INVALID_CONSTRUCTOR",
                format!("Duplicate field '{fname}' in variant constructor '{}'", active_v.name),
                default_span(),
                None,
            ));
        }
        if !active_v.fields.iter().any(|(df, _)| df == fname) {
            return Err(DiagnosticGraph::error(
                "E0103_INVALID_CONSTRUCTOR",
                format!(
                    "Variant '{}' of '{enum_name}' has no field '{fname}'",
                    active_v.name
                ),
                default_span(),
                None,
            ));
        }
    }
    if provided_fields.len() != active_v.fields.len() {
        let missing: Vec<&str> = active_v
            .fields
            .iter()
            .filter_map(|(df, _)| {
                if !seen.contains(df.as_str()) {
                    Some(df.as_str())
                } else {
                    None
                }
            })
            .collect();
        return Err(DiagnosticGraph::error(
            "E0103_INVALID_CONSTRUCTOR",
            format!(
                "Missing field(s) {} in variant constructor '{}'",
                missing.join(", "),
                active_v.name
            ),
            default_span(),
            None,
        ));
    }

    let mut lowered_active = Vec::with_capacity(active_v.fields.len());
    for (decl_fname, decl_fty) in &active_v.fields {
        let (_, fexpr) = provided_fields
            .iter()
            .find(|(fnm, _)| fnm == decl_fname)
            .unwrap();
        let resolved_fty = subst_type_vars_str(decl_fty, &subst_map);
        lowered_active.push(lower_expr_ctx(
            fexpr,
            env,
            var_types,
            Some(ctx),
            Some(resolved_fty.as_str()),
            mode,
        )?);
    }

    let mut w_args = Vec::new();
    w_args.push(WireExpr::ConstU64(v_idx as u64));
    for (idx, sv) in variants.iter().enumerate() {
        if idx == v_idx {
            if sv.fields.is_empty() {
                w_args.push(WireExpr::ConstU64(0));
            } else {
                w_args.append(&mut lowered_active);
            }
        } else if sv.fields.is_empty() {
            w_args.push(WireExpr::ConstU64(0));
        } else {
            for (_, fty) in &sv.fields {
                let resolved_fty = subst_type_vars_str(fty, &subst_map);
                w_args.push(default_zero_wire_expr(&resolved_fty, &ctx.type_defs_full, 0));
            }
        }
    }

    let attrs: Vec<(String, String)> = explicit_type_args
        .iter()
        .map(|ta| (TYPE_ARG_ATTR_KEY.to_string(), ta.clone()))
        .collect();

    Ok(WireExpr::DialectOp {
        dialect: "core".into(),
        op: format!("ctor_{enum_name}"),
        args: w_args,
        attrs,
    })
}

#[allow(clippy::too_many_arguments)]
fn lower_match_arm_body(
    arm: &SurfaceMatchArm,
    scrut_pos: usize,
    scrut_ty: &Option<String>,
    env: &mut LexicalEnv,
    var_types: &mut Vec<(String, Option<String>)>,
    ctx: Option<&LowerTypeCtx>,
    expected_ty: Option<&str>,
    mode: ScopeMode,
) -> Result<WireExpr, DiagnosticGraph> {
    match &arm.pattern {
        SurfacePattern::Wildcard
        | SurfacePattern::LitU64(_)
        | SurfacePattern::LitI64(_)
        | SurfacePattern::LitBool(_) => {
            lower_expr_ctx(&arm.body, env, var_types, ctx, expected_ty, mode)
        }
        SurfacePattern::Var(v) => {
            if v == "_" {
                lower_expr_ctx(&arm.body, env, var_types, ctx, expected_ty, mode)
            } else {
                let scrut_idx = (env.depth() - 1 - scrut_pos) as u32;
                env.push(v.clone());
                var_types.push((v.clone(), scrut_ty.clone()));
                let w_body = lower_expr_ctx(&arm.body, env, var_types, ctx, expected_ty, mode);
                var_types.pop();
                env.pop();
                Ok(WireExpr::Let(
                    Box::new(WireExpr::Var(scrut_idx)),
                    Box::new(w_body?),
                ))
            }
        }
        SurfacePattern::Record { ctor, fields } => lower_record_pattern_fields(
            ctor,
            fields,
            &arm.body,
            scrut_pos,
            env,
            var_types,
            ctx,
            expected_ty,
            mode,
        ),
    }
}

#[allow(clippy::too_many_arguments)]
fn lower_record_pattern_fields(
    ctor: &str,
    fields: &[(String, String)],
    body: &SurfaceExpr,
    scrut_pos: usize,
    env: &mut LexicalEnv,
    var_types: &mut Vec<(String, Option<String>)>,
    ctx: Option<&LowerTypeCtx>,
    expected_ty: Option<&str>,
    mode: ScopeMode,
) -> Result<WireExpr, DiagnosticGraph> {
    if let Some(((fname, binding), rest)) = fields.split_first() {
        if binding == "_" {
            return lower_record_pattern_fields(
                ctor,
                rest,
                body,
                scrut_pos,
                env,
                var_types,
                ctx,
                expected_ty,
                mode,
            );
        }
        let scrut_idx = (env.depth() - 1 - scrut_pos) as u32;
        let proj = WireExpr::FieldAccess(Box::new(WireExpr::Var(scrut_idx)), fname.clone());
        let field_ty = ctx
            .and_then(|c| c.type_defs_full.get(ctor))
            .and_then(|td| td.iter().find(|(n, _)| n == fname).map(|(_, t)| t.clone()));
        env.push(binding.clone());
        var_types.push((binding.clone(), field_ty));
        let inner = lower_record_pattern_fields(
            ctor,
            rest,
            body,
            scrut_pos,
            env,
            var_types,
            ctx,
            expected_ty,
            mode,
        );
        var_types.pop();
        env.pop();
        Ok(WireExpr::Let(Box::new(proj), Box::new(inner?)))
    } else {
        lower_expr_ctx(body, env, var_types, ctx, expected_ty, mode)
    }
}

fn lower_expr_ctx(
    expr: &SurfaceExpr,
    env: &mut LexicalEnv,
    var_types: &mut Vec<(String, Option<String>)>,
    ctx: Option<&LowerTypeCtx>,
    expected_ty: Option<&str>,
    mode: ScopeMode,
) -> Result<WireExpr, DiagnosticGraph> {
    match expr {
        SurfaceExpr::Var(name) => match env.resolve(name) {
            WireExpr::Var(idx) => Ok(WireExpr::Var(idx)),
            WireExpr::FreeVar(free_name) => {
                if let Some(c) = ctx {
                    if let Some((enum_name, v_idx)) =
                        resolve_variant_owner(&free_name, &[], &[], expected_ty, var_types, c)
                            .cloned()
                    {
                        if let Some(variants) = c.enum_defs.get(&enum_name) {
                            if variants[v_idx].fields.is_empty() {
                                return lower_enum_variant_construct(
                                    &enum_name,
                                    v_idx,
                                    variants,
                                    &[],
                                    &[],
                                    expected_ty,
                                    env,
                                    var_types,
                                    c,
                                    mode,
                                );
                            }
                        }
                    }
                }
                match mode {
                    ScopeMode::Open => Ok(WireExpr::FreeVar(free_name)),
                    ScopeMode::ClosedEnsures if free_name == "ret" => {
                        Ok(WireExpr::FreeVar(free_name))
                    }
                    ScopeMode::ClosedFunc | ScopeMode::ClosedEnsures => {
                        Err(DiagnosticGraph::error(
                            "E0103_UNDEFINED_IDENTIFIER",
                            format!("Undefined identifier: '{free_name}'"),
                            default_span(),
                            Some(format!(
                                "Ensure identifier '{free_name}' is bound as a parameter or local variable before use"
                            )),
                        ))
                    }
                }
            }
            other => Ok(other),
        },
        SurfaceExpr::ConstU64(n) => Ok(WireExpr::ConstU64(*n)),
        SurfaceExpr::ConstI64(n) => Ok(WireExpr::ConstI64(*n)),
        SurfaceExpr::ConstF64(b) => Ok(WireExpr::ConstF64(*b)),
        SurfaceExpr::ConstBool(b) => Ok(WireExpr::ConstBool(*b)),
        SurfaceExpr::ConstUnit => Ok(WireExpr::ConstUnit),
        SurfaceExpr::StringLit(s) => Ok(WireExpr::StringLit(s.clone())),
        SurfaceExpr::Let { name, val, body } => {
            let val_ty = infer_surface_expr_type(val, var_types, ctx);
            let w_val = lower_expr_ctx(val, env, var_types, ctx, val_ty.as_deref(), mode)?;
            env.push(name.clone());
            var_types.push((name.clone(), val_ty));
            let w_body = lower_expr_ctx(body, env, var_types, ctx, expected_ty, mode);
            var_types.pop();
            env.pop();
            Ok(WireExpr::Let(Box::new(w_val), Box::new(w_body?)))
        }
        SurfaceExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            let w_cond = lower_expr_ctx(cond, env, var_types, ctx, Some("bool"), mode)?;
            let w_then = lower_expr_ctx(then_branch, env, var_types, ctx, expected_ty, mode)?;
            let w_else = lower_expr_ctx(else_branch, env, var_types, ctx, expected_ty, mode)?;
            Ok(WireExpr::Gamma(
                Box::new(w_cond),
                Box::new(w_then),
                Box::new(w_else),
            ))
        }
        SurfaceExpr::Match { scrutinee, arms } => {
            if arms.is_empty() {
                return Err(DiagnosticGraph::error(
                    "E0104_NON_EXHAUSTIVE_MATCH",
                    "Match expression must contain at least one arm",
                    default_span(),
                    Some("Add match arms ending with an exhaustive catch-all pattern.".into()),
                ));
            }
            let scrut_ty = infer_surface_expr_type(scrutinee, var_types, ctx);

            if let Some(c) = ctx {
                let resolved_enum_info: Option<(String, Vec<SurfaceVariant>)> = scrut_ty
                    .as_deref()
                    .and_then(|st| lookup_enum_variants_for_type(st, c))
                    .map(|(_, vs)| {
                        let st_str = scrut_ty.as_deref().unwrap_or("");
                        (strip_region_suffix(st_str).to_string(), vs)
                    })
                    .or_else(|| {
                        for arm in arms {
                            match &arm.pattern {
                                SurfacePattern::Record { ctor, .. } => {
                                    if !c.type_defs_full.contains_key(ctor.as_str()) {
                                        if let Some(owners) = c.variant_owners.get(ctor.as_str()) {
                                            if let Some((en, _)) = owners.first() {
                                                if let Some(vs) = c.enum_defs.get(en) {
                                                    return Some((en.clone(), vs.clone()));
                                                }
                                            }
                                        }
                                    }
                                }
                                SurfacePattern::Var(v) if v != "_" => {
                                    if let Some(owners) = c.variant_owners.get(v.as_str()) {
                                        if let Some((en, _)) = owners.first() {
                                            if let Some(vs) = c.enum_defs.get(en) {
                                                return Some((en.clone(), vs.clone()));
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                        None
                    });

                if let Some((enum_ty_label, variants)) = resolved_enum_info {
                    return lower_enum_match(
                        &enum_ty_label,
                        &variants,
                        scrutinee,
                        arms,
                        env,
                        var_types,
                        c,
                        expected_ty,
                        mode,
                    );
                }
            }

            for arm in arms {
                if let SurfacePattern::Record { ctor, fields } = &arm.pattern {
                    if mode != ScopeMode::Open {
                        let Some(td_fields) = ctx.and_then(|c| c.type_defs.get(ctor.as_str()))
                        else {
                            return Err(DiagnosticGraph::error(
                                "E0104_NON_EXHAUSTIVE_MATCH",
                                format!("Unknown struct type '{ctor}' in match pattern"),
                                default_span(),
                                Some(format!(
                                    "Declare 'type {ctor} = {{ ... }}' before matching on it."
                                )),
                            ));
                        };
                        for (fname, _) in fields {
                            if !td_fields.iter().any(|f| f == fname) {
                                return Err(DiagnosticGraph::error(
                                    "E0104_NON_EXHAUSTIVE_MATCH",
                                    format!(
                                        "Struct '{ctor}' has no field '{fname}' in match pattern"
                                    ),
                                    default_span(),
                                    None,
                                ));
                            }
                        }
                        if let Some(ref st) = scrut_ty {
                            let base_st = strip_region_suffix(st);
                            let scrut_base = crate::wire::ast::split_generic_header(base_st).0;
                            if base_st != ctor && scrut_base != ctor {
                                return Err(DiagnosticGraph::error(
                                    "E0104_NON_EXHAUSTIVE_MATCH",
                                    format!(
                                        "Record pattern '{ctor}' does not exhaustively match scrutinee of type '{base_st}'"
                                    ),
                                    default_span(),
                                    Some("Match record patterns against a scrutinee of the same struct type.".into()),
                                ));
                            }
                        }
                    }
                }
            }

            let catch_idx = arms.iter().position(|a| {
                matches!(
                    a.pattern,
                    SurfacePattern::Wildcard
                        | SurfacePattern::Var(_)
                        | SurfacePattern::Record { .. }
                )
            });

            let bool_exhaustive = catch_idx.is_none()
                && arms
                    .iter()
                    .all(|a| matches!(a.pattern, SurfacePattern::LitBool(_)))
                && arms
                    .iter()
                    .any(|a| matches!(a.pattern, SurfacePattern::LitBool(true)))
                && arms
                    .iter()
                    .any(|a| matches!(a.pattern, SurfacePattern::LitBool(false)))
                && scrut_ty
                    .as_deref()
                    .map(strip_region_suffix)
                    .is_none_or(|t| t == "bool");

            if catch_idx.is_none() && !bool_exhaustive {
                return Err(DiagnosticGraph::error(
                    "E0104_NON_EXHAUSTIVE_MATCH",
                    "Non-exhaustive match expression: missing catch-all final arm",
                    default_span(),
                    Some("Add a catch-all final arm such as 'case _ => <default_expr>'.".into()),
                ));
            }

            let w_scrut = lower_expr_ctx(scrutinee, env, var_types, ctx, None, mode)?;
            env.push("\0match_scrut");
            var_types.push(("\0match_scrut".into(), scrut_ty.clone()));
            let scrut_pos = env.depth() - 1;

            let lowered_bodies: Result<Vec<WireExpr>, DiagnosticGraph> = arms
                .iter()
                .map(|arm| {
                    lower_match_arm_body(
                        arm,
                        scrut_pos,
                        &scrut_ty,
                        env,
                        var_types,
                        ctx,
                        expected_ty,
                        mode,
                    )
                })
                .collect();

            let scrut_idx_at_root = (env.depth() - 1 - scrut_pos) as u32;
            var_types.pop();
            env.pop();
            let lowered_bodies = lowered_bodies?;

            let last_idx = catch_idx.unwrap_or(arms.len() - 1);
            let mut acc = lowered_bodies[last_idx].clone();
            for i in (0..last_idx).rev() {
                let cond_expr = match &arms[i].pattern {
                    SurfacePattern::LitU64(n) => WireExpr::Eq(
                        Box::new(WireExpr::Var(scrut_idx_at_root)),
                        Box::new(WireExpr::ConstU64(*n)),
                    ),
                    SurfacePattern::LitI64(n) => {
                        let lit_wire = if *n < 0 {
                            WireExpr::Unary("-".into(), Box::new(WireExpr::ConstU64(n.unsigned_abs())))
                        } else {
                            WireExpr::ConstU64(*n as u64)
                        };
                        WireExpr::Eq(
                            Box::new(WireExpr::Var(scrut_idx_at_root)),
                            Box::new(lit_wire),
                        )
                    }
                    SurfacePattern::LitBool(b) => WireExpr::Eq(
                        Box::new(WireExpr::Var(scrut_idx_at_root)),
                        Box::new(WireExpr::ConstBool(*b)),
                    ),
                    _ => WireExpr::ConstBool(true),
                };
                acc = WireExpr::Gamma(
                    Box::new(cond_expr),
                    Box::new(lowered_bodies[i].clone()),
                    Box::new(acc),
                );
            }

            Ok(WireExpr::Let(Box::new(w_scrut), Box::new(acc)))
        }
        SurfaceExpr::Loop { init, cond, step } => {
            if let SurfaceExpr::DialectOp {
                dialect,
                op,
                args: step_exprs,
                attrs,
            } = &**step
            {
                if dialect == "core" && op == "tuple" && attrs.is_empty() && init.len() >= 2 {
                    if step_exprs.len() != init.len() {
                        return Err(DiagnosticGraph::error(
                            "E0102_LOOP_STEP_ARITY_MISMATCH",
                            format!(
                                "Loop initializes {} state variables but step provides {} expressions",
                                init.len(),
                                step_exprs.len()
                            ),
                            default_span(),
                            Some("Provide one step expression per loop state variable.".into()),
                        ));
                    }
                    let k = init.len();
                    let mut step_inner = SurfaceExpr::Var("\0loop_next_0".into());
                    for j in (1..k).rev() {
                        step_inner = SurfaceExpr::AssignMut {
                            target: init[j].0.clone(),
                            val: Box::new(SurfaceExpr::Var(format!("\0loop_next_{j}"))),
                            body: Box::new(step_inner),
                        };
                    }
                    for j in (0..k).rev() {
                        step_inner = SurfaceExpr::Let {
                            name: format!("\0loop_next_{j}"),
                            val: Box::new(step_exprs[j].clone()),
                            body: Box::new(step_inner),
                        };
                    }
                    let single_loop = SurfaceExpr::Loop {
                        init: vec![(init[0].0.clone(), SurfaceExpr::Var("\0loop_init_0".into()))],
                        cond: cond.clone(),
                        step: Box::new(step_inner),
                    };
                    let mut desugared = SurfaceExpr::Let {
                        name: "\0loop_done".into(),
                        val: Box::new(single_loop),
                        body: Box::new(SurfaceExpr::Var(init[k - 1].0.clone())),
                    };
                    for j in (1..k).rev() {
                        desugared = SurfaceExpr::LetMut {
                            name: init[j].0.clone(),
                            val: Box::new(SurfaceExpr::Var(format!("\0loop_init_{j}"))),
                            body: Box::new(desugared),
                        };
                    }
                    for j in (0..k).rev() {
                        desugared = SurfaceExpr::LetMut {
                            name: format!("\0loop_init_{j}"),
                            val: Box::new(init[j].1.clone()),
                            body: Box::new(desugared),
                        };
                    }
                    return lower_expr_ctx(
                        &desugared,
                        env,
                        var_types,
                        ctx,
                        expected_ty,
                        mode,
                    );
                }
            }

            // 1. Lower init expressions in the enclosing scope prior to binding loop variables
            let init_tys: Vec<Option<String>> = init
                .iter()
                .map(|(_, e)| infer_surface_expr_type(e, var_types, ctx))
                .collect();
            let w_inits = init
                .iter()
                .map(|(_, e)| lower_expr_ctx(e, env, var_types, ctx, None, mode))
                .collect::<Result<Vec<_>, _>>()?;
            // 2. Push loop state binders onto LexicalEnv for cond and step
            for ((var_name, _), ty) in init.iter().zip(init_tys) {
                env.push(var_name.clone());
                var_types.push((var_name.clone(), ty));
            }
            let w_cond = lower_expr_ctx(cond, env, var_types, ctx, Some("bool"), mode);
            let w_step = lower_expr_ctx(step, env, var_types, ctx, None, mode);
            for _ in init {
                var_types.pop();
                env.pop();
            }
            let w_cond = w_cond?;
            let w_step = w_step?;
            Ok(WireExpr::DialectOp {
                dialect: "core".into(),
                op: "theta".into(),
                args: {
                    let mut a = w_inits;
                    a.push(w_cond);
                    a.push(w_step);
                    a
                },
                attrs: vec![],
            })
        }
        SurfaceExpr::Call {
            func,
            type_args,
            args,
        } => {
            let param_tys: Option<Vec<String>> = ctx.and_then(|c| {
                let (ps, _) = c.func_sigs.get(func.as_str())?;
                if !type_args.is_empty() {
                    if let Some(tparams) = c.generic_func_params.get(func.as_str()) {
                        let m = build_tparam_map(tparams, type_args);
                        return Some(ps.iter().map(|p| subst_type_vars_str(p, &m)).collect());
                    }
                }
                Some(ps.clone())
            });
            let w_args = args
                .iter()
                .enumerate()
                .map(|(i, a)| {
                    let exp = param_tys.as_ref().and_then(|ps| ps.get(i)).map(String::as_str);
                    lower_expr_ctx(a, env, var_types, ctx, exp, mode)
                })
                .collect::<Result<Vec<_>, _>>()?;
            let wire_func_name = crate::wire::ast::format_generic_header(func, type_args);
            Ok(WireExpr::Call(wire_func_name, w_args))
        }
        SurfaceExpr::Binary { op, lhs, rhs } => {
            let w_lhs = lower_expr_ctx(lhs, env, var_types, ctx, None, mode)?;
            let w_rhs = lower_expr_ctx(rhs, env, var_types, ctx, None, mode)?;
            match op.as_str() {
                "+" => Ok(WireExpr::Add(Box::new(w_lhs), Box::new(w_rhs))),
                "-" => Ok(WireExpr::Sub(Box::new(w_lhs), Box::new(w_rhs))),
                "*" => Ok(WireExpr::Mul(Box::new(w_lhs), Box::new(w_rhs))),
                "<=" => Ok(WireExpr::Le(Box::new(w_lhs), Box::new(w_rhs))),
                "==" => Ok(WireExpr::Eq(Box::new(w_lhs), Box::new(w_rhs))),
                other => Ok(WireExpr::Binary(
                    other.into(),
                    Box::new(w_lhs),
                    Box::new(w_rhs),
                )),
            }
        }
        SurfaceExpr::Unary { op, expr } => {
            let w_inner = lower_expr_ctx(expr, env, var_types, ctx, expected_ty, mode)?;
            Ok(WireExpr::Unary(op.clone(), Box::new(w_inner)))
        }
        SurfaceExpr::Block(exprs) => {
            let len = exprs.len();
            let w_exprs = exprs
                .iter()
                .enumerate()
                .map(|(i, e)| {
                    let exp = if i + 1 == len { expected_ty } else { None };
                    lower_expr_ctx(e, env, var_types, ctx, exp, mode)
                })
                .collect::<Result<Vec<_>, _>>()?;
            Ok(WireExpr::Block(w_exprs))
        }
        SurfaceExpr::Ret(e) => {
            let w_inner = lower_expr_ctx(e, env, var_types, ctx, expected_ty, mode)?;
            Ok(WireExpr::Ret(Box::new(w_inner)))
        }
        SurfaceExpr::FieldAccess { target, field } => {
            let w_target = lower_expr_ctx(target, env, var_types, ctx, None, mode)?;
            Ok(WireExpr::FieldAccess(Box::new(w_target), field.clone()))
        }
        SurfaceExpr::RecordConstruct {
            ctor,
            type_args,
            fields,
        } => {
            if let Some(c) = ctx {
                let is_struct_typedef = c.type_defs_full.contains_key(ctor.as_str())
                    && !c.enum_defs.contains_key(ctor.as_str());
                if !is_struct_typedef {
                    if let Some((enum_name, v_idx)) = resolve_variant_owner(
                        ctor,
                        type_args,
                        fields,
                        expected_ty,
                        var_types,
                        c,
                    )
                    .cloned()
                    {
                        if let Some(variants) = c.enum_defs.get(&enum_name) {
                            return lower_enum_variant_construct(
                                &enum_name,
                                v_idx,
                                variants,
                                type_args,
                                fields,
                                expected_ty,
                                env,
                                var_types,
                                c,
                                mode,
                            );
                        }
                    }
                }
            }

            let w_args = fields
                .iter()
                .map(|(_, e)| lower_expr_ctx(e, env, var_types, ctx, None, mode))
                .collect::<Result<Vec<_>, _>>()?;

            let matches_typedef = ctx
                .and_then(|c| c.type_defs.get(ctor.as_str()))
                .is_some_and(|td_fields| {
                    td_fields.len() == fields.len()
                        && td_fields
                            .iter()
                            .zip(fields.iter())
                            .all(|(td_f, (f_name, _))| td_f == f_name)
                });

            let mut attrs: Vec<(String, String)> = type_args
                .iter()
                .map(|ta| (TYPE_ARG_ATTR_KEY.to_string(), ta.clone()))
                .collect();

            if !matches_typedef {
                if fields.is_empty() {
                    attrs.push(("__record__".to_string(), "empty".to_string()));
                } else {
                    for (fname, _) in fields {
                        attrs.push(("field".to_string(), fname.clone()));
                    }
                }
            }

            Ok(WireExpr::DialectOp {
                dialect: "core".into(),
                op: format!("ctor_{ctor}"),
                args: w_args,
                attrs,
            })
        }
        SurfaceExpr::DropReuse(name) => match env.resolve(name) {
            WireExpr::Var(idx) => Ok(WireExpr::DropReuse(idx)),
            _ => Err(DiagnosticGraph::error(
                "E0103_UNDEFINED_IDENTIFIER",
                format!("Undefined variable in drop_reuse: '{name}'"),
                default_span(),
                Some(format!(
                    "Ensure variable '{name}' is bound in scope before drop_reuse"
                )),
            )),
        },
        SurfaceExpr::Reuse { token, ctor, args } => {
            let idx = match env.resolve(token) {
                WireExpr::Var(i) => i,
                _ => {
                    return Err(DiagnosticGraph::error(
                        "E0103_UNDEFINED_IDENTIFIER",
                        format!("Undefined variable in reuse: '{token}'"),
                        default_span(),
                        Some(format!(
                            "Ensure reuse token '{token}' is bound in scope before reuse"
                        )),
                    ));
                }
            };
            let w_args = args
                .iter()
                .map(|a| lower_expr_ctx(a, env, var_types, ctx, None, mode))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(WireExpr::Reuse(idx, ctor.clone(), w_args))
        }
        SurfaceExpr::DialectOp {
            dialect,
            op,
            args,
            attrs,
        } => {
            let w_args = args
                .iter()
                .map(|a| lower_expr_ctx(a, env, var_types, ctx, None, mode))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(WireExpr::DialectOp {
                dialect: dialect.clone(),
                op: op.clone(),
                args: w_args,
                attrs: attrs.clone(),
            })
        }
        SurfaceExpr::Dup(name) => match env.resolve(name) {
            WireExpr::Var(idx) => Ok(WireExpr::Dup(idx)),
            _ => Err(DiagnosticGraph::error(
                "E0103_UNDEFINED_IDENTIFIER",
                format!("Undefined variable in dup: '{name}'"),
                default_span(),
                Some(format!("Ensure variable '{name}' is bound in scope before dup")),
            )),
        },
        SurfaceExpr::Drop(name) => match env.resolve(name) {
            WireExpr::Var(idx) => Ok(WireExpr::Drop(idx)),
            _ => Err(DiagnosticGraph::error(
                "E0103_UNDEFINED_IDENTIFIER",
                format!("Undefined variable in drop: '{name}'"),
                default_span(),
                Some(format!("Ensure variable '{name}' is bound in scope before drop")),
            )),
        },
        SurfaceExpr::RegionScope { region, body } => {
            let w_body = lower_expr_ctx(body, env, var_types, ctx, expected_ty, mode)?;
            Ok(WireExpr::RegionScope(region.clone(), Box::new(w_body)))
        }
        SurfaceExpr::RegionAlloc { region, ctor, args } => {
            let w_args = args
                .iter()
                .map(|a| lower_expr_ctx(a, env, var_types, ctx, None, mode))
                .collect::<Result<Vec<_>, _>>()?;
            Ok(WireExpr::RegionAlloc(region.clone(), ctor.clone(), w_args))
        }
        SurfaceExpr::LetMut { name, val, body } => {
            let val_ty = infer_surface_expr_type(val, var_types, ctx);
            let w_val = lower_expr_ctx(val, env, var_types, ctx, val_ty.as_deref(), mode)?;
            env.push(name.clone());
            var_types.push((name.clone(), val_ty));
            let w_body = lower_expr_ctx(body, env, var_types, ctx, expected_ty, mode);
            var_types.pop();
            env.pop();
            Ok(WireExpr::LetMut(Box::new(w_val), Box::new(w_body?)))
        }
        SurfaceExpr::AssignMut { target, val, body } => {
            let idx = match env.resolve(target) {
                WireExpr::Var(i) => i,
                _ => {
                    return Err(DiagnosticGraph::error(
                        "E0103_UNDEFINED_IDENTIFIER",
                        format!("Undefined mutable variable '{target}' in assign_mut"),
                        default_span(),
                        Some(format!(
                            "Ensure variable '{target}' is declared with 'let mut' before assignment"
                        )),
                    ));
                }
            };
            let w_val = lower_expr_ctx(val, env, var_types, ctx, None, mode)?;
            let w_body = lower_expr_ctx(body, env, var_types, ctx, expected_ty, mode)?;
            Ok(WireExpr::AssignMut(idx, Box::new(w_val), Box::new(w_body)))
        }
    }
}

fn infer_wire_expr_type(
    expr: &WireExpr,
    wire_var_types: &mut Vec<Option<String>>,
    ctx: &LiftTypeCtx,
) -> Option<String> {
    match expr {
        WireExpr::Var(idx) | WireExpr::Dup(idx) => {
            let i = *idx as usize;
            if i < wire_var_types.len() {
                wire_var_types[wire_var_types.len() - 1 - i].clone()
            } else {
                None
            }
        }
        WireExpr::FreeVar(name) if name == "ret" => ctx.current_ret_type.clone(),
        WireExpr::Call(func, args) => {
            if let Some(v70_ret) = infer_v70_wire_call_ret_type(func, args, wire_var_types, ctx) {
                return Some(v70_ret);
            }
            if let Some(ret) = ctx.func_ret_types.get(func.as_str()) {
                return Some(ret.clone());
            }
            let (f_base, _targs) = crate::wire::ast::split_generic_header(func);
            ctx.func_ret_types.get(f_base).cloned()
        }
        WireExpr::Reuse(_, ctor, _) | WireExpr::RegionAlloc(_, ctor, _) => Some(ctor.clone()),
        WireExpr::FieldAccess(target, field) => {
            let target_ty = infer_wire_expr_type(target, wire_var_types, ctx)?;
            let base = strip_region_suffix(&target_ty);
            if let Some(td) = ctx.type_defs_full.get(base) {
                return td
                    .iter()
                    .find(|(fname, _)| fname == field)
                    .map(|(_, fty)| fty.clone());
            }
            let (td_base, targs) = crate::wire::ast::split_generic_header(base);
            let td = ctx.type_defs_full.get(td_base)?;
            let raw_fty = td
                .iter()
                .find(|(fname, _)| fname == field)
                .map(|(_, fty)| fty.clone())?;
            if let Some(tparams) = ctx.generic_type_params.get(td_base) {
                let m = build_tparam_map(tparams, &targs);
                return Some(subst_type_vars_str(&raw_fty, &m));
            }
            Some(raw_fty)
        }
        WireExpr::Let(v, b) | WireExpr::LetMut(v, b) => {
            let vty = infer_wire_expr_type(v, wire_var_types, ctx);
            wire_var_types.push(vty);
            let bty = infer_wire_expr_type(b, wire_var_types, ctx);
            wire_var_types.pop();
            bty
        }
        WireExpr::AssignMut(_, _, b) => infer_wire_expr_type(b, wire_var_types, ctx),
        WireExpr::DialectOp {
            dialect, op, args, ..
        } if dialect == "core" => {
            if let Some(ctor) = op.strip_prefix("ctor_") {
                Some(ctor.to_string())
            } else if op == "theta" && args.len() >= 3 {
                let k = args.len() - 2;
                infer_wire_expr_type(&args[k - 1], wire_var_types, ctx)
            } else {
                None
            }
        }
        WireExpr::Gamma(_, t, e) => infer_wire_expr_type(t, wire_var_types, ctx)
            .or_else(|| infer_wire_expr_type(e, wire_var_types, ctx)),
        WireExpr::Block(es) => es
            .last()
            .and_then(|last| infer_wire_expr_type(last, wire_var_types, ctx)),
        WireExpr::Ret(inner) | WireExpr::RegionScope(_, inner) => {
            infer_wire_expr_type(inner, wire_var_types, ctx)
        }
        _ => None,
    }
}

fn find_unique_unit_enum_for_gamma<'a>(body: &WireExpr, ctx: &'a LiftTypeCtx) -> Option<&'a str> {
    let WireExpr::Gamma(first_cond, _, _) = body else {
        return None;
    };
    let mut max_tag = extract_tag_check_variant_idx(first_cond)?;
    let mut curr = body;
    while let WireExpr::Gamma(cond, _, next_else) = curr {
        let Some(tag) = extract_tag_check_variant_idx(cond) else {
            break;
        };
        max_tag = max_tag.max(tag);
        curr = next_else;
    }
    let candidates: Vec<&str> = ctx
        .enum_defs
        .iter()
        .filter(|(_, vs)| vs.len() > max_tag && vs.iter().all(|sv| sv.fields.is_empty()))
        .map(|(en, _)| en.as_str())
        .collect();
    if candidates.len() == 1 {
        Some(candidates[0])
    } else {
        None
    }
}

fn find_enum_from_wire_body<'a>(
    expr: &WireExpr,
    ctx: &'a LiftTypeCtx,
) -> Option<&'a str> {
    match expr {
        WireExpr::FieldAccess(_, fname) => {
            let rest = fname.strip_prefix(VARIANT_FIELD_PREFIX)?;
            let (idx_str, rest2) = rest.split_once("__")?;
            let v_idx: usize = idx_str.parse().ok()?;
            let (v_name, _) = if let Some(vn) = rest2.strip_suffix("____unit") {
                (vn, "__unit")
            } else {
                rest2.rsplit_once("__")?
            };
            for (en, variants) in &ctx.enum_defs {
                if variants
                    .get(v_idx)
                    .is_some_and(|sv| sv.name == v_name)
                {
                    return Some(en.as_str());
                }
            }
            None
        }
        WireExpr::Let(v, b) | WireExpr::LetMut(v, b) | WireExpr::AssignMut(_, v, b) => {
            find_enum_from_wire_body(v, ctx).or_else(|| find_enum_from_wire_body(b, ctx))
        }
        WireExpr::Gamma(c, t, e) => find_enum_from_wire_body(c, ctx)
            .or_else(|| find_enum_from_wire_body(t, ctx))
            .or_else(|| find_enum_from_wire_body(e, ctx)),
        _ => None,
    }
}

fn wire_expr_uses_var_at_stack_pos(
    expr: &WireExpr,
    current_depth: usize,
    target_stack_pos: usize,
) -> bool {
    match expr {
        WireExpr::Var(idx) => {
            let i = *idx as usize;
            i < current_depth && (current_depth - 1 - i) == target_stack_pos
        }
        WireExpr::Dup(idx) | WireExpr::Drop(idx) | WireExpr::DropReuse(idx) => {
            let i = *idx as usize;
            i < current_depth && (current_depth - 1 - i) == target_stack_pos
        }
        WireExpr::AssignMut(idx, v, b) => {
            let i = *idx as usize;
            (i < current_depth && (current_depth - 1 - i) == target_stack_pos)
                || wire_expr_uses_var_at_stack_pos(v, current_depth, target_stack_pos)
                || wire_expr_uses_var_at_stack_pos(b, current_depth, target_stack_pos)
        }
        WireExpr::Reuse(idx, _, args) => {
            let i = *idx as usize;
            (i < current_depth && (current_depth - 1 - i) == target_stack_pos)
                || args
                    .iter()
                    .any(|a| wire_expr_uses_var_at_stack_pos(a, current_depth, target_stack_pos))
        }
        WireExpr::Let(v, b) | WireExpr::LetMut(v, b) => {
            wire_expr_uses_var_at_stack_pos(v, current_depth, target_stack_pos)
                || wire_expr_uses_var_at_stack_pos(b, current_depth + 1, target_stack_pos)
        }
        WireExpr::Gamma(c, t, e) => {
            wire_expr_uses_var_at_stack_pos(c, current_depth, target_stack_pos)
                || wire_expr_uses_var_at_stack_pos(t, current_depth, target_stack_pos)
                || wire_expr_uses_var_at_stack_pos(e, current_depth, target_stack_pos)
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => {
            wire_expr_uses_var_at_stack_pos(l, current_depth, target_stack_pos)
                || wire_expr_uses_var_at_stack_pos(r, current_depth, target_stack_pos)
        }
        WireExpr::Unary(_, e)
        | WireExpr::Ret(e)
        | WireExpr::FieldAccess(e, _)
        | WireExpr::RegionScope(_, e) => {
            wire_expr_uses_var_at_stack_pos(e, current_depth, target_stack_pos)
        }
        WireExpr::Call(_, args) | WireExpr::Block(args) | WireExpr::RegionAlloc(_, _, args) => args
            .iter()
            .any(|a| wire_expr_uses_var_at_stack_pos(a, current_depth, target_stack_pos)),
        WireExpr::DialectOp {
            dialect, op, args, ..
        } => {
            if dialect == "core" && op == "theta" && args.len() >= 2 {
                let k = args.len() - 2;
                args[..k]
                    .iter()
                    .any(|a| wire_expr_uses_var_at_stack_pos(a, current_depth, target_stack_pos))
                    || wire_expr_uses_var_at_stack_pos(
                        &args[k],
                        current_depth + k,
                        target_stack_pos,
                    )
                    || wire_expr_uses_var_at_stack_pos(
                        &args[k + 1],
                        current_depth + k,
                        target_stack_pos,
                    )
            } else {
                args.iter().any(|a| {
                    wire_expr_uses_var_at_stack_pos(a, current_depth, target_stack_pos)
                })
            }
        }
        WireExpr::FreeVar(_)
        | WireExpr::ConstU64(_)
        | WireExpr::ConstI64(_)
        | WireExpr::ConstF64(_)
        | WireExpr::ConstBool(_)
        | WireExpr::ConstUnit
        | WireExpr::StringLit(_) => false,
    }
}

fn extract_tag_check_variant_idx(cond: &WireExpr) -> Option<usize> {
    if let WireExpr::Eq(lhs, rhs) = cond {
        if let (WireExpr::FieldAccess(target, fname), WireExpr::ConstU64(tag)) =
            (lhs.as_ref(), rhs.as_ref())
        {
            if **target == WireExpr::Var(0) && fname == ENUM_TAG_FIELD {
                return usize::try_from(*tag).ok();
            }
        }
    }
    None
}

struct PeeledVariantLets<'a> {
    pat_fields: Vec<(String, String)>,
    rem_body: &'a WireExpr,
    pushed: usize,
}

fn peel_enum_variant_lets<'a>(
    mut curr: &'a WireExpr,
    scrut_depth: usize,
    v_idx: usize,
    variant: &SurfaceVariant,
    wire_var_types: &mut Vec<Option<String>>,
) -> Option<PeeledVariantLets<'a>> {
    let prefix = format!("{VARIANT_FIELD_PREFIX}{v_idx}__{}__", variant.name);
    let mut curr_depth = scrut_depth;
    let mut pat_fields = Vec::new();
    let mut pushed = 0usize;

    while let WireExpr::Let(val_expr, next_body) = curr {
        if let WireExpr::FieldAccess(target, wire_fname) = val_expr.as_ref() {
            let expected_var = (curr_depth - scrut_depth) as u32;
            if **target == WireExpr::Var(expected_var) {
                if let Some(fname) = wire_fname.strip_prefix(&prefix) {
                    if fname != "__unit"
                        && variant.fields.iter().any(|(df, _)| df == fname)
                        && !pat_fields.iter().any(|(pf, _): &(String, String)| pf == fname)
                    {
                        curr_depth += 1;
                        let fty = variant
                            .fields
                            .iter()
                            .find(|(df, _)| df == fname)
                            .map(|(_, ft)| ft.clone());
                        wire_var_types.push(fty);
                        pushed += 1;
                        pat_fields.push((fname.to_string(), format!("v_{curr_depth}")));
                        curr = next_body;
                        continue;
                    }
                }
            }
        }
        break;
    }

    if wire_expr_uses_var_at_stack_pos(curr, curr_depth, scrut_depth - 1) {
        wire_var_types.truncate(wire_var_types.len() - pushed);
        return None;
    }

    Some(PeeledVariantLets {
        pat_fields,
        rem_body: curr,
        pushed,
    })
}

fn try_lift_enum_match(
    val: &WireExpr,
    body: &WireExpr,
    depth: usize,
    wire_var_types: &mut Vec<Option<String>>,
    ctx: &LiftTypeCtx,
) -> Option<SurfaceExpr> {
    if ctx.enum_defs.is_empty() {
        return None;
    }

    let inferred_scrut = infer_wire_expr_type(val, wire_var_types, ctx);
    let enum_name = inferred_scrut
        .as_deref()
        .map(strip_region_suffix)
        .and_then(|st| {
            if ctx.enum_defs.contains_key(st) {
                return Some(st);
            }
            let (base, _) = crate::wire::ast::split_generic_header(st);
            if ctx.enum_defs.contains_key(base) {
                Some(base)
            } else {
                None
            }
        })
        .or_else(|| find_enum_from_wire_body(body, ctx))
        .or_else(|| find_unique_unit_enum_for_gamma(body, ctx))?;

    let variants = ctx.enum_defs.get(enum_name)?;
    let scrut_depth = depth + 1;

    // Case 1: Single-variant payload enum without Gamma
    if variants.len() == 1 && !variants[0].fields.is_empty() {
        if let WireExpr::Let(first_val, _) = body {
            let prefix0 = format!("{VARIANT_FIELD_PREFIX}0__{}__", variants[0].name);
            if matches!(
                first_val.as_ref(),
                WireExpr::FieldAccess(t, fnm) if **t == WireExpr::Var(0) && fnm.starts_with(&prefix0)
            ) {
                let s_scrut = lift_expr_with_ctx(val, depth, wire_var_types, Some(ctx));
                wire_var_types.push(Some(enum_name.to_string()));
                let Some(PeeledVariantLets {
                    pat_fields,
                    rem_body,
                    pushed,
                }) = peel_enum_variant_lets(body, scrut_depth, 0, &variants[0], wire_var_types)
                else {
                    wire_var_types.pop();
                    return None;
                };
                let lifted_body = lift_expr_with_ctx(
                    rem_body,
                    scrut_depth + pushed,
                    wire_var_types,
                    Some(ctx),
                );
                wire_var_types.truncate(wire_var_types.len() - pushed - 1);
                return Some(SurfaceExpr::Match {
                    scrutinee: Box::new(s_scrut),
                    arms: vec![SurfaceMatchArm {
                        pattern: SurfacePattern::Record {
                            ctor: variants[0].name.clone(),
                            fields: pat_fields,
                        },
                        body: lifted_body,
                    }],
                });
            }
        }
    }

    // Case 2: Standard Gamma tag-dispatch chain
    let WireExpr::Gamma(first_cond, first_then, first_else) = body else {
        return None;
    };
    let first_v_idx = extract_tag_check_variant_idx(first_cond)?;
    if first_v_idx >= variants.len() {
        return None;
    }

    let s_scrut = lift_expr_with_ctx(val, depth, wire_var_types, Some(ctx));

    // Special 1-variant unit enum (`Gamma(tag == 0, b, b)`)
    if variants.len() == 1 && variants[0].fields.is_empty() && first_then == first_else {
        wire_var_types.push(Some(enum_name.to_string()));
        if wire_expr_uses_var_at_stack_pos(first_then, scrut_depth, scrut_depth - 1) {
            wire_var_types.pop();
            return None;
        }
        let lifted_b = lift_expr_with_ctx(first_then, scrut_depth, wire_var_types, Some(ctx));
        wire_var_types.pop();
        return Some(SurfaceExpr::Match {
            scrutinee: Box::new(s_scrut),
            arms: vec![SurfaceMatchArm {
                pattern: SurfacePattern::Record {
                    ctor: variants[0].name.clone(),
                    fields: vec![],
                },
                body: lifted_b,
            }],
        });
    }

    wire_var_types.push(Some(enum_name.to_string()));
    let base_vt_len = wire_var_types.len();

    let mut arms = Vec::new();
    let mut covered = vec![false; variants.len()];
    let mut curr_else = body;

    while let WireExpr::Gamma(cond, then_b, next_else) = curr_else {
        let Some(v_idx) = extract_tag_check_variant_idx(cond) else {
            break;
        };
        if v_idx >= variants.len() {
            wire_var_types.truncate(base_vt_len - 1);
            return None;
        }
        let Some(PeeledVariantLets {
            mut pat_fields,
            rem_body,
            pushed,
        }) = peel_enum_variant_lets(then_b, scrut_depth, v_idx, &variants[v_idx], wire_var_types)
        else {
            wire_var_types.truncate(base_vt_len - 1);
            return None;
        };
        if pat_fields.is_empty() && !variants[v_idx].fields.is_empty() {
            pat_fields = variants[v_idx]
                .fields
                .iter()
                .map(|(fnm, _)| (fnm.clone(), "_".to_string()))
                .collect();
        }
        let lifted_then =
            lift_expr_with_ctx(rem_body, scrut_depth + pushed, wire_var_types, Some(ctx));
        wire_var_types.truncate(base_vt_len);
        covered[v_idx] = true;
        arms.push(SurfaceMatchArm {
            pattern: SurfacePattern::Record {
                ctor: variants[v_idx].name.clone(),
                fields: pat_fields,
            },
            body: lifted_then,
        });
        curr_else = next_else;
    }

    // Lift final `curr_else` branch
    // 1. Check if `curr_else` starts with a `__variant__<v_idx>__` projection
    let mut final_projected_v_idx = None;
    if let WireExpr::Let(fval, _) = curr_else {
        if let WireExpr::FieldAccess(ftarget, fwire) = fval.as_ref() {
            if **ftarget == WireExpr::Var(0) {
                if let Some(rest) = fwire.strip_prefix(VARIANT_FIELD_PREFIX) {
                    if let Some((idx_s, _)) = rest.split_once("__") {
                        if let Ok(vi) = idx_s.parse::<usize>() {
                            if vi < variants.len() {
                                final_projected_v_idx = Some(vi);
                            }
                        }
                    }
                }
            }
        }
    }

    if let Some(vi) = final_projected_v_idx {
        let Some(PeeledVariantLets {
            pat_fields,
            rem_body,
            pushed,
        }) = peel_enum_variant_lets(curr_else, scrut_depth, vi, &variants[vi], wire_var_types)
        else {
            wire_var_types.truncate(base_vt_len - 1);
            return None;
        };
        let lifted_else =
            lift_expr_with_ctx(rem_body, scrut_depth + pushed, wire_var_types, Some(ctx));
        wire_var_types.truncate(base_vt_len - 1);
        arms.push(SurfaceMatchArm {
            pattern: SurfacePattern::Record {
                ctor: variants[vi].name.clone(),
                fields: pat_fields,
            },
            body: lifted_else,
        });
        return Some(SurfaceExpr::Match {
            scrutinee: Box::new(s_scrut),
            arms,
        });
    }

    // 2. Check if `curr_else` is `Let(Var(0), inner)` (catch-all variable binder `case v => ...`)
    if let WireExpr::Let(fval, inner_body) = curr_else {
        if **fval == WireExpr::Var(0)
            && !wire_expr_uses_var_at_stack_pos(inner_body, scrut_depth + 1, scrut_depth - 1)
        {
            wire_var_types.push(Some(enum_name.to_string()));
            let lifted_inner =
                lift_expr_with_ctx(inner_body, scrut_depth + 1, wire_var_types, Some(ctx));
            wire_var_types.truncate(base_vt_len - 1);
            arms.push(SurfaceMatchArm {
                pattern: SurfacePattern::Var(format!("v_{}", scrut_depth + 1)),
                body: lifted_inner,
            });
            return Some(SurfaceExpr::Match {
                scrutinee: Box::new(s_scrut),
                arms,
            });
        }
    }

    // 3. Otherwise, final arm is either the single uncovered variant or `_`
    if wire_expr_uses_var_at_stack_pos(curr_else, scrut_depth, scrut_depth - 1) {
        wire_var_types.truncate(base_vt_len - 1);
        return None;
    }
    let lifted_else = lift_expr_with_ctx(curr_else, scrut_depth, wire_var_types, Some(ctx));
    wire_var_types.truncate(base_vt_len - 1);

    let uncovered: Vec<usize> = (0..variants.len()).filter(|&i| !covered[i]).collect();
    let final_pattern = if uncovered.len() == 1 {
        let rem_v = &variants[uncovered[0]];
        let pat_fields = rem_v
            .fields
            .iter()
            .map(|(fnm, _)| (fnm.clone(), "_".to_string()))
            .collect();
        SurfacePattern::Record {
            ctor: rem_v.name.clone(),
            fields: pat_fields,
        }
    } else {
        SurfacePattern::Wildcard
    };

    arms.push(SurfaceMatchArm {
        pattern: final_pattern,
        body: lifted_else,
    });

    Some(SurfaceExpr::Match {
        scrutinee: Box::new(s_scrut),
        arms,
    })
}

/// Lifting: T_{B -> A} transforms de Bruijn indexed Wire AST to canonical Surface AST
pub fn lift_expr(expr: &WireExpr, depth: usize) -> SurfaceExpr {
    let mut vt = vec![None; depth];
    lift_expr_with_ctx(expr, depth, &mut vt, None)
}

fn lift_expr_with_ctx(
    expr: &WireExpr,
    depth: usize,
    wire_var_types: &mut Vec<Option<String>>,
    ctx: Option<&LiftTypeCtx>,
) -> SurfaceExpr {
    match expr {
        WireExpr::Var(idx) => {
            let i = *idx as usize;
            if i < depth {
                SurfaceExpr::Var(format!("v_{}", depth - i))
            } else {
                SurfaceExpr::Var(format!("v_free_{idx}"))
            }
        }
        WireExpr::FreeVar(name) => SurfaceExpr::Var(name.clone()),
        WireExpr::ConstU64(n) => SurfaceExpr::ConstU64(*n),
        WireExpr::ConstI64(n) => SurfaceExpr::ConstI64(*n),
        WireExpr::ConstF64(b) => SurfaceExpr::ConstF64(*b),
        WireExpr::ConstBool(b) => SurfaceExpr::ConstBool(*b),
        WireExpr::ConstUnit => SurfaceExpr::ConstUnit,
        WireExpr::StringLit(s) => SurfaceExpr::StringLit(s.clone()),
        WireExpr::Let(val, body) => {
            if let Some(c) = ctx {
                if let Some(matched) = try_lift_enum_match(val, body, depth, wire_var_types, c) {
                    return matched;
                }
            }
            let val_ty = ctx.and_then(|c| infer_wire_expr_type(val, wire_var_types, c));
            let s_val = lift_expr_with_ctx(val, depth, wire_var_types, ctx);
            let var_name = format!("v_{}", depth + 1);
            wire_var_types.push(val_ty);
            let s_body = lift_expr_with_ctx(body, depth + 1, wire_var_types, ctx);
            wire_var_types.pop();
            SurfaceExpr::Let {
                name: var_name,
                val: Box::new(s_val),
                body: Box::new(s_body),
            }
        }
        WireExpr::Gamma(cond, then_b, else_b) => {
            let s_cond = lift_expr_with_ctx(cond, depth, wire_var_types, ctx);
            let s_then = lift_expr_with_ctx(then_b, depth, wire_var_types, ctx);
            let s_else = lift_expr_with_ctx(else_b, depth, wire_var_types, ctx);
            SurfaceExpr::If {
                cond: Box::new(s_cond),
                then_branch: Box::new(s_then),
                else_branch: Box::new(s_else),
            }
        }
        WireExpr::Call(name, args) => {
            let s_args = args
                .iter()
                .map(|a| lift_expr_with_ctx(a, depth, wire_var_types, ctx))
                .collect();
            let (func_base, type_args) = crate::wire::ast::split_generic_header(name);
            SurfaceExpr::Call {
                func: func_base.to_string(),
                type_args,
                args: s_args,
            }
        }
        WireExpr::Add(l, r) => SurfaceExpr::Binary {
            op: "+".into(),
            lhs: Box::new(lift_expr_with_ctx(l, depth, wire_var_types, ctx)),
            rhs: Box::new(lift_expr_with_ctx(r, depth, wire_var_types, ctx)),
        },
        WireExpr::Sub(l, r) => SurfaceExpr::Binary {
            op: "-".into(),
            lhs: Box::new(lift_expr_with_ctx(l, depth, wire_var_types, ctx)),
            rhs: Box::new(lift_expr_with_ctx(r, depth, wire_var_types, ctx)),
        },
        WireExpr::Mul(l, r) => SurfaceExpr::Binary {
            op: "*".into(),
            lhs: Box::new(lift_expr_with_ctx(l, depth, wire_var_types, ctx)),
            rhs: Box::new(lift_expr_with_ctx(r, depth, wire_var_types, ctx)),
        },
        WireExpr::Le(l, r) => SurfaceExpr::Binary {
            op: "<=".into(),
            lhs: Box::new(lift_expr_with_ctx(l, depth, wire_var_types, ctx)),
            rhs: Box::new(lift_expr_with_ctx(r, depth, wire_var_types, ctx)),
        },
        WireExpr::Eq(l, r) => SurfaceExpr::Binary {
            op: "==".into(),
            lhs: Box::new(lift_expr_with_ctx(l, depth, wire_var_types, ctx)),
            rhs: Box::new(lift_expr_with_ctx(r, depth, wire_var_types, ctx)),
        },
        WireExpr::Binary(op, l, r) => SurfaceExpr::Binary {
            op: op.clone(),
            lhs: Box::new(lift_expr_with_ctx(l, depth, wire_var_types, ctx)),
            rhs: Box::new(lift_expr_with_ctx(r, depth, wire_var_types, ctx)),
        },
        WireExpr::Unary(op, e) => SurfaceExpr::Unary {
            op: op.clone(),
            expr: Box::new(lift_expr_with_ctx(e, depth, wire_var_types, ctx)),
        },
        WireExpr::Block(exprs) => {
            let s_exprs = exprs
                .iter()
                .map(|e| lift_expr_with_ctx(e, depth, wire_var_types, ctx))
                .collect();
            SurfaceExpr::Block(s_exprs)
        }
        WireExpr::Ret(e) => {
            SurfaceExpr::Ret(Box::new(lift_expr_with_ctx(e, depth, wire_var_types, ctx)))
        }
        WireExpr::FieldAccess(target, f) => SurfaceExpr::FieldAccess {
            target: Box::new(lift_expr_with_ctx(target, depth, wire_var_types, ctx)),
            field: f.clone(),
        },
        WireExpr::DropReuse(idx) => {
            let i = *idx as usize;
            let name = if i < depth {
                format!("v_{}", depth - i)
            } else {
                format!("v_free_{idx}")
            };
            SurfaceExpr::DropReuse(name)
        }
        WireExpr::Reuse(idx, ctor, args) => {
            let i = *idx as usize;
            let token = if i < depth {
                format!("v_{}", depth - i)
            } else {
                format!("v_free_{idx}")
            };
            let s_args = args
                .iter()
                .map(|a| lift_expr_with_ctx(a, depth, wire_var_types, ctx))
                .collect();
            SurfaceExpr::Reuse {
                token,
                ctor: ctor.clone(),
                args: s_args,
            }
        }
        WireExpr::DialectOp {
            dialect,
            op,
            args,
            attrs,
        } => {
            if dialect == "core" && op == "theta" && args.len() >= 2 && attrs.is_empty() {
                let k = args.len() - 2;
                let mut init = Vec::with_capacity(k);
                let mut init_tys = Vec::with_capacity(k);
                for (i, init_e) in args[..k].iter().enumerate() {
                    let ity = ctx.and_then(|c| infer_wire_expr_type(init_e, wire_var_types, c));
                    let s_init = lift_expr_with_ctx(init_e, depth, wire_var_types, ctx);
                    init.push((format!("v_{}", depth + i + 1), s_init));
                    init_tys.push(ity);
                }
                wire_var_types.extend(init_tys);
                let s_cond = lift_expr_with_ctx(&args[k], depth + k, wire_var_types, ctx);
                let s_step = lift_expr_with_ctx(&args[k + 1], depth + k, wire_var_types, ctx);
                wire_var_types.truncate(wire_var_types.len() - k);
                return SurfaceExpr::Loop {
                    init,
                    cond: Box::new(s_cond),
                    step: Box::new(s_step),
                };
            }

            let mut extracted_type_args = Vec::new();
            let mut rest_attrs: Vec<&(String, String)> = Vec::new();
            for pair in attrs {
                if pair.0 == TYPE_ARG_ATTR_KEY {
                    extracted_type_args.push(pair.1.clone());
                } else {
                    rest_attrs.push(pair);
                }
            }

            if dialect == "core" && rest_attrs.is_empty() {
                if let Some(ctor) = op.strip_prefix("ctor_") {
                    if let Some(variants) = ctx.and_then(|c| c.enum_defs.get(ctor)) {
                        let expected_slots = 1
                            + variants
                                .iter()
                                .map(|sv| sv.fields.len().max(1))
                                .sum::<usize>();
                        if args.len() == expected_slots {
                            if let Some(WireExpr::ConstU64(tag)) = args.first() {
                                let v_idx = *tag as usize;
                                if v_idx < variants.len() {
                                    let active_v = &variants[v_idx];
                                    let slot_offset = 1
                                        + variants[..v_idx]
                                            .iter()
                                            .map(|sv| sv.fields.len().max(1))
                                            .sum::<usize>();
                                    if active_v.fields.is_empty() {
                                        return SurfaceExpr::RecordConstruct {
                                            ctor: active_v.name.clone(),
                                            type_args: extracted_type_args,
                                            fields: vec![],
                                        };
                                    }
                                    let fields = active_v
                                        .fields
                                        .iter()
                                        .enumerate()
                                        .map(|(fi, (fnm, _))| {
                                            let sval = lift_expr_with_ctx(
                                                &args[slot_offset + fi],
                                                depth,
                                                wire_var_types,
                                                ctx,
                                            );
                                            (fnm.clone(), sval)
                                        })
                                        .collect();
                                    return SurfaceExpr::RecordConstruct {
                                        ctor: active_v.name.clone(),
                                        type_args: extracted_type_args,
                                        fields,
                                    };
                                }
                            }
                        }
                    }
                }
            }

            let s_args: Vec<SurfaceExpr> = args
                .iter()
                .map(|a| lift_expr_with_ctx(a, depth, wire_var_types, ctx))
                .collect();

            if dialect == "core" {
                if let Some(ctor) = op.strip_prefix("ctor_") {
                    if s_args.is_empty()
                        && rest_attrs.len() == 1
                        && rest_attrs[0].0 == "__record__"
                        && rest_attrs[0].1 == "empty"
                    {
                        return SurfaceExpr::RecordConstruct {
                            ctor: ctor.to_string(),
                            type_args: extracted_type_args,
                            fields: vec![],
                        };
                    }
                    if !rest_attrs.is_empty()
                        && rest_attrs.len() == s_args.len()
                        && rest_attrs.iter().all(|(k, _)| k == "field")
                    {
                        let fields = rest_attrs
                            .iter()
                            .zip(s_args)
                            .map(|((_, fname), val)| (fname.clone(), val))
                            .collect();
                        return SurfaceExpr::RecordConstruct {
                            ctor: ctor.to_string(),
                            type_args: extracted_type_args,
                            fields,
                        };
                    }
                    if rest_attrs.is_empty() {
                        if let Some(td_fields) = ctx.and_then(|c| c.type_defs.get(ctor)) {
                            if td_fields.len() == s_args.len() {
                                let fields = td_fields.iter().cloned().zip(s_args).collect();
                                return SurfaceExpr::RecordConstruct {
                                    ctor: ctor.to_string(),
                                    type_args: extracted_type_args,
                                    fields,
                                };
                            }
                        }
                    }
                }
            }

            SurfaceExpr::DialectOp {
                dialect: dialect.clone(),
                op: op.clone(),
                args: s_args,
                attrs: attrs.clone(),
            }
        }
        WireExpr::Dup(idx) => {
            let i = *idx as usize;
            let name = if i < depth {
                format!("v_{}", depth - i)
            } else {
                format!("v_free_{idx}")
            };
            SurfaceExpr::Dup(name)
        }
        WireExpr::Drop(idx) => {
            let i = *idx as usize;
            let name = if i < depth {
                format!("v_{}", depth - i)
            } else {
                format!("v_free_{idx}")
            };
            SurfaceExpr::Drop(name)
        }
        WireExpr::RegionScope(region, body) => {
            let s_body = lift_expr_with_ctx(body, depth, wire_var_types, ctx);
            SurfaceExpr::RegionScope {
                region: region.clone(),
                body: Box::new(s_body),
            }
        }
        WireExpr::RegionAlloc(region, ctor, args) => {
            let s_args = args
                .iter()
                .map(|a| lift_expr_with_ctx(a, depth, wire_var_types, ctx))
                .collect();
            SurfaceExpr::RegionAlloc {
                region: region.clone(),
                ctor: ctor.clone(),
                args: s_args,
            }
        }
        WireExpr::LetMut(val, body) => {
            let val_ty = ctx.and_then(|c| infer_wire_expr_type(val, wire_var_types, c));
            let s_val = lift_expr_with_ctx(val, depth, wire_var_types, ctx);
            let var_name = format!("v_{}", depth + 1);
            wire_var_types.push(val_ty);
            let s_body = lift_expr_with_ctx(body, depth + 1, wire_var_types, ctx);
            wire_var_types.pop();
            SurfaceExpr::LetMut {
                name: var_name,
                val: Box::new(s_val),
                body: Box::new(s_body),
            }
        }
        WireExpr::AssignMut(idx, val, body) => {
            let i = *idx as usize;
            let target = if i < depth {
                format!("v_{}", depth - i)
            } else {
                format!("v_free_{idx}")
            };
            let s_val = lift_expr_with_ctx(val, depth, wire_var_types, ctx);
            let s_body = lift_expr_with_ctx(body, depth, wire_var_types, ctx);
            SurfaceExpr::AssignMut {
                target,
                val: Box::new(s_val),
                body: Box::new(s_body),
            }
        }
    }
}

pub(crate) fn wire_decl_kind(d: &WireDecl) -> &'static str {
    match d {
        WireDecl::Func(_) => "func",
        WireDecl::TypeDef { .. } => "type",
        WireDecl::EffectDef { .. } => "effect",
    }
}

pub(crate) fn collect_surface_type_ctx(decls: &[SurfaceDecl], ctx: &mut LowerTypeCtx) {
    for d in decls {
        match d {
            SurfaceDecl::TypeDef {
                name,
                type_params,
                fields,
            } => {
                ctx.type_defs.insert(
                    name.clone(),
                    fields.iter().map(|(fname, _)| fname.clone()).collect(),
                );
                ctx.type_defs_full.insert(name.clone(), fields.clone());
                if !type_params.is_empty() {
                    ctx.generic_type_params
                        .insert(name.clone(), type_params.clone());
                }
            }
            SurfaceDecl::EnumDef {
                name,
                type_params,
                variants,
            } => {
                let wire_fields = enum_to_wire_fields(variants);
                ctx.type_defs.insert(
                    name.clone(),
                    wire_fields.iter().map(|(fname, _)| fname.clone()).collect(),
                );
                ctx.type_defs_full.insert(name.clone(), wire_fields);
                ctx.enum_defs.insert(name.clone(), variants.clone());
                if !type_params.is_empty() {
                    ctx.generic_type_params
                        .insert(name.clone(), type_params.clone());
                }
                for (v_idx, v) in variants.iter().enumerate() {
                    ctx.variant_owners
                        .entry(v.name.clone())
                        .or_default()
                        .push((name.clone(), v_idx));
                }
            }
            SurfaceDecl::Func(f) => {
                ctx.func_sigs.insert(
                    f.name.clone(),
                    (
                        f.params.iter().map(|p| p.ty.clone()).collect(),
                        f.ret_type.clone(),
                    ),
                );
                if !f.type_params.is_empty() {
                    ctx.generic_func_params
                        .insert(f.name.clone(), f.type_params.clone());
                }
            }
            SurfaceDecl::MutualBlock(inner) => collect_surface_type_ctx(inner, ctx),
            SurfaceDecl::Use { .. } | SurfaceDecl::EffectDef { .. } => {}
        }
    }
}

fn lower_func_with_mode(
    f: &SurfaceFunc,
    ctx: &LowerTypeCtx,
    body_mode: ScopeMode,
    ensures_mode: ScopeMode,
) -> Result<WireFunc, DiagnosticGraph> {
    let mut env = LexicalEnv::new();
    let mut var_types = Vec::with_capacity(f.params.len() + 4);
    for p in &f.params {
        env.push(p.name.clone());
        var_types.push((p.name.clone(), Some(p.ty.clone())));
    }
    let mut requires = Vec::with_capacity(f.requires.len());
    for req in &f.requires {
        requires.push(lower_expr_ctx(
            req,
            &mut env,
            &mut var_types,
            Some(ctx),
            Some("bool"),
            body_mode,
        )?);
    }
    let mut ensures = Vec::with_capacity(f.ensures.len());
    var_types.push(("ret".into(), Some(f.ret_type.clone())));
    for ens in &f.ensures {
        ensures.push(lower_expr_ctx(
            ens,
            &mut env,
            &mut var_types,
            Some(ctx),
            Some("bool"),
            ensures_mode,
        )?);
    }
    var_types.pop();
    let body = lower_expr_ctx(
        &f.body,
        &mut env,
        &mut var_types,
        Some(ctx),
        Some(f.ret_type.as_str()),
        body_mode,
    )?;
    let param_borrows = f.params.iter().map(|p| p.is_borrow).collect();
    let wire_name = crate::wire::ast::format_generic_header(&f.name, &f.type_params);
    Ok(WireFunc {
        name: wire_name,
        params: f.params.iter().map(|p| p.ty.clone()).collect(),
        param_borrows,
        ret_type: f.ret_type.clone(),
        effects: f.effects.clone(),
        requires,
        ensures,
        body,
    })
}

fn lower_func(f: &SurfaceFunc, ctx: &LowerTypeCtx) -> Result<WireFunc, DiagnosticGraph> {
    lower_func_with_mode(f, ctx, ScopeMode::ClosedFunc, ScopeMode::ClosedEnsures)
}

pub(crate) fn compute_alpha_decl_hash(
    decl: &SurfaceDecl,
    ctx: &LowerTypeCtx,
    zero_field_variants: &HashSet<String>,
) -> [u8; 32] {
    let maybe_wire = match decl {
        SurfaceDecl::Use { module } => Some(WireDecl::EffectDef {
            name: format!("{USE_MODULE_PREFIX}{module}"),
            ops: vec![],
        }),
        SurfaceDecl::Func(f) => {
            lower_func_with_mode(f, ctx, ScopeMode::Open, ScopeMode::Open)
                .ok()
                .map(WireDecl::Func)
        }
        SurfaceDecl::TypeDef {
            name,
            type_params,
            fields,
        } => Some(WireDecl::TypeDef {
            name: crate::wire::ast::format_generic_header(name, type_params),
            fields: fields.clone(),
        }),
        SurfaceDecl::EnumDef {
            name,
            type_params,
            variants,
        } => Some(WireDecl::TypeDef {
            name: crate::wire::ast::format_generic_header(name, type_params),
            fields: enum_to_wire_fields(variants),
        }),
        SurfaceDecl::EffectDef { name, ops } => Some(WireDecl::EffectDef {
            name: name.clone(),
            ops: ops.clone(),
        }),
        SurfaceDecl::MutualBlock(_) => None,
    };
    if let Some(wd) = maybe_wire {
        if let Ok(bytes) = serde_json::to_vec(&wd) {
            return *blake3::hash(&bytes).as_bytes();
        }
    }
    crate::cnf_format::top_sort::compute_surface_decl_hash_ctx(decl, zero_field_variants)
}

fn flatten_mutual_members(
    inner: &[SurfaceDecl],
    ctx: &LowerTypeCtx,
    out: &mut Vec<WireDecl>,
) -> Result<(), DiagnosticGraph> {
    for d in inner {
        match d {
            SurfaceDecl::Use { module } => out.push(WireDecl::EffectDef {
                name: format!("{USE_MODULE_PREFIX}{module}"),
                ops: vec![],
            }),
            SurfaceDecl::Func(f) => out.push(WireDecl::Func(lower_func(f, ctx)?)),
            SurfaceDecl::TypeDef {
                name,
                type_params,
                fields,
            } => out.push(WireDecl::TypeDef {
                name: crate::wire::ast::format_generic_header(name, type_params),
                fields: fields.clone(),
            }),
            SurfaceDecl::EnumDef {
                name,
                type_params,
                variants,
            } => out.push(WireDecl::TypeDef {
                name: crate::wire::ast::format_generic_header(name, type_params),
                fields: enum_to_wire_fields(variants),
            }),
            SurfaceDecl::EffectDef { name, ops } => out.push(WireDecl::EffectDef {
                name: name.clone(),
                ops: ops.clone(),
            }),
            SurfaceDecl::MutualBlock(nested) => flatten_mutual_members(nested, ctx, out)?,
        }
    }
    Ok(())
}

/// Converts a SurfaceModule into a WireModule
pub fn surface_to_wire(m: &SurfaceModule) -> Result<WireModule, DiagnosticGraph> {
    let mut ctx = LowerTypeCtx::default();
    collect_surface_type_ctx(&m.decls, &mut ctx);
    let mut zero_field_variants = HashSet::new();
    crate::cnf_format::formatter::collect_zero_field_variants(&m.decls, &mut zero_field_variants);

    let mut decls = Vec::new();
    let mut mutual_group_idx = 0usize;

    for d in &m.decls {
        match d {
            SurfaceDecl::Use { module } => {
                decls.push(WireDecl::EffectDef {
                    name: format!("{USE_MODULE_PREFIX}{module}"),
                    ops: vec![],
                });
            }
            SurfaceDecl::Func(f) => {
                decls.push(WireDecl::Func(lower_func(f, &ctx)?));
            }
            SurfaceDecl::TypeDef {
                name,
                type_params,
                fields,
            } => {
                decls.push(WireDecl::TypeDef {
                    name: crate::wire::ast::format_generic_header(name, type_params),
                    fields: fields.clone(),
                });
            }
            SurfaceDecl::EnumDef {
                name,
                type_params,
                variants,
            } => {
                decls.push(WireDecl::TypeDef {
                    name: crate::wire::ast::format_generic_header(name, type_params),
                    fields: enum_to_wire_fields(variants),
                });
            }
            SurfaceDecl::MutualBlock(inner) => {
                let normalized = crate::cnf_format::top_sort::normalize_decl_for_hashing_ctx(
                    &SurfaceDecl::MutualBlock(inner.clone()),
                    &zero_field_variants,
                    &ctx,
                );
                let sorted_inner = match &normalized {
                    SurfaceDecl::MutualBlock(si) => si.as_slice(),
                    _ => inner.as_slice(),
                };
                let mut members = Vec::new();
                flatten_mutual_members(sorted_inner, &ctx, &mut members)?;
                let ops: Vec<(String, String)> = members
                    .iter()
                    .map(|wd| (wire_decl_kind(wd).to_string(), wd.name().to_string()))
                    .collect();
                decls.push(WireDecl::EffectDef {
                    name: format!("{MUTUAL_GROUP_PREFIX}{mutual_group_idx}"),
                    ops,
                });
                mutual_group_idx += 1;
                decls.extend(members);
            }
            SurfaceDecl::EffectDef { name, ops } => {
                decls.push(WireDecl::EffectDef {
                    name: name.clone(),
                    ops: ops.clone(),
                });
            }
        }
    }

    // Compute module BLAKE3 hash
    let json_bytes = serde_json::to_vec(&decls).unwrap_or_default();
    let hash = *blake3::hash(&json_bytes).as_bytes();

    Ok(WireModule { hash, decls })
}

fn lift_single_wire_decl(d: &WireDecl, base_ctx: &LiftTypeCtx) -> SurfaceDecl {
    match d {
        WireDecl::Func(f) => {
            let depth = f.params.len();
            let (base_name, type_params) = crate::wire::ast::split_generic_header(&f.name);
            let mut fn_ctx = LiftTypeCtx {
                type_defs: base_ctx.type_defs.clone(),
                type_defs_full: base_ctx.type_defs_full.clone(),
                enum_defs: base_ctx.enum_defs.clone(),
                generic_type_params: base_ctx.generic_type_params.clone(),
                func_ret_types: base_ctx.func_ret_types.clone(),
                current_ret_type: Some(f.ret_type.clone()),
            };
            let mut param_vts: Vec<Option<String>> =
                f.params.iter().map(|t| Some(t.clone())).collect();
            let requires = f
                .requires
                .iter()
                .map(|r| lift_expr_with_ctx(r, depth, &mut param_vts, Some(&fn_ctx)))
                .collect();
            let ensures = f
                .ensures
                .iter()
                .map(|e| lift_expr_with_ctx(e, depth, &mut param_vts, Some(&fn_ctx)))
                .collect();
            fn_ctx.current_ret_type = None;
            let body = lift_expr_with_ctx(&f.body, depth, &mut param_vts, Some(&fn_ctx));
            let params = f
                .params
                .iter()
                .enumerate()
                .map(|(i, ty)| {
                    let is_borrow = f.param_borrows.get(i).copied().unwrap_or(false);
                    SurfaceParam {
                        name: format!("v_{}", i + 1),
                        ty: ty.clone(),
                        is_borrow,
                    }
                })
                .collect();

            SurfaceDecl::Func(SurfaceFunc {
                name: base_name.to_string(),
                type_params,
                params,
                ret_type: f.ret_type.clone(),
                effects: f.effects.clone(),
                requires,
                ensures,
                body,
            })
        }
        WireDecl::TypeDef { name, fields } => {
            let (base_name, type_params) = crate::wire::ast::split_generic_header(name);
            if let Some(variants) = parse_wire_enum_typedef(fields) {
                SurfaceDecl::EnumDef {
                    name: base_name.to_string(),
                    type_params,
                    variants,
                }
            } else {
                SurfaceDecl::TypeDef {
                    name: base_name.to_string(),
                    type_params,
                    fields: fields.clone(),
                }
            }
        }
        WireDecl::EffectDef { name, ops } => {
            if ops.is_empty() {
                if let Some(module) = name.strip_prefix(USE_MODULE_PREFIX) {
                    if !module.is_empty() {
                        return SurfaceDecl::Use {
                            module: module.to_string(),
                        };
                    }
                }
            }
            SurfaceDecl::EffectDef {
                name: name.clone(),
                ops: ops.clone(),
            }
        }
    }
}

/// Converts a WireModule into a SurfaceModule
pub fn wire_to_surface(w: &WireModule) -> Result<SurfaceModule, DiagnosticGraph> {
    let mut ctx = LiftTypeCtx::default();
    for d in &w.decls {
        match d {
            WireDecl::TypeDef { name, fields } => {
                let (base_name, tparams) = crate::wire::ast::split_generic_header(name);
                ctx.type_defs_full.insert(name.clone(), fields.clone());
                ctx.type_defs_full
                    .insert(base_name.to_string(), fields.clone());
                if !tparams.is_empty() {
                    ctx.generic_type_params
                        .insert(base_name.to_string(), tparams);
                }
                if let Some(variants) = parse_wire_enum_typedef(fields) {
                    ctx.enum_defs.insert(name.clone(), variants.clone());
                    ctx.enum_defs.insert(base_name.to_string(), variants);
                } else {
                    let fnames: Vec<String> =
                        fields.iter().map(|(fname, _)| fname.clone()).collect();
                    ctx.type_defs.insert(name.clone(), fnames.clone());
                    ctx.type_defs.insert(base_name.to_string(), fnames);
                }
            }
            WireDecl::Func(f) => {
                let (base_name, _) = crate::wire::ast::split_generic_header(&f.name);
                ctx.func_ret_types.insert(f.name.clone(), f.ret_type.clone());
                ctx.func_ret_types
                    .insert(base_name.to_string(), f.ret_type.clone());
            }
            WireDecl::EffectDef { .. } => {}
        }
    }

    let mut decls = Vec::new();
    let mut consumed = vec![false; w.decls.len()];

    for i in 0..w.decls.len() {
        if consumed[i] {
            continue;
        }
        if let WireDecl::EffectDef { name, ops } = &w.decls[i] {
            if name.starts_with(MUTUAL_GROUP_PREFIX) {
                consumed[i] = true;
                let mut members = Vec::with_capacity(ops.len());
                for (expected_kind, expected_name) in ops {
                    if let Some(found_idx) = ((i + 1)..w.decls.len())
                        .chain(0..i)
                        .find(|&k| {
                            !consumed[k]
                                && wire_decl_kind(&w.decls[k]) == expected_kind.as_str()
                                && w.decls[k].name() == expected_name.as_str()
                        })
                    {
                        consumed[found_idx] = true;
                        members.push(lift_single_wire_decl(&w.decls[found_idx], &ctx));
                    }
                }
                decls.push(SurfaceDecl::MutualBlock(members));
                continue;
            }
        }
        consumed[i] = true;
        decls.push(lift_single_wire_decl(&w.decls[i], &ctx));
    }

    Ok(SurfaceModule {
        name: "canonical_module".into(),
        decls,
    })
}
