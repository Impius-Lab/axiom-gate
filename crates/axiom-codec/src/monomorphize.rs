#![forbid(unsafe_code)]

use crate::cnf_format::sort_declarations_cnf;
use crate::diagnostic::{DiagnosticGraph, SourceSpan};
use crate::isomorphism::debruijn::subst_type_vars_str;
use crate::parser::surface::{
    SurfaceDecl, SurfaceExpr, SurfaceFunc, SurfaceMatchArm, SurfaceModule, SurfaceParam,
    SurfacePattern, SurfaceVariant,
};
use crate::wire::ast::{format_generic_header, split_generic_header};
use std::collections::{BTreeMap, HashMap, HashSet};

/// Hard recursion bound on nested polymorphic instantiations (`v6.0` Guardrail).
pub const MAX_MONOMORPH_DEPTH: usize = 16;

fn default_span() -> SourceSpan {
    SourceSpan {
        start_line: 1,
        start_col: 1,
        end_line: 1,
        end_col: 1,
    }
}

fn arity_err(msg: impl Into<String>) -> DiagnosticGraph {
    DiagnosticGraph::error(
        "E0108_GENERIC_TYPE_ARITY_MISMATCH",
        msg.into(),
        default_span(),
        Some("Verify that generic type parameters and explicit/inferred type arguments match declared arity.".into()),
    )
}

fn cycle_err(msg: impl Into<String>) -> DiagnosticGraph {
    DiagnosticGraph::error(
        "E0109_POLYMORPHIC_INSTANTIATION_CYCLE",
        msg.into(),
        default_span(),
        Some(format!(
            "Eliminate non-regular expanding polymorphic recursion exceeding depth {MAX_MONOMORPH_DEPTH}."
        )),
    )
}

fn strip_region(ty: &str) -> (&str, Option<&str>) {
    let (core, reg) = if let Some((base, reg)) = ty.split_once('@') {
        (base.trim(), Some(reg.trim()))
    } else {
        (ty.trim(), None)
    };
    let clean = core.strip_prefix("mut ").map(str::trim).unwrap_or(core);
    (clean, reg)
}

fn split_mut_and_region(ty: &str) -> (bool, &str, Option<&str>) {
    let (core, reg) = if let Some((base, reg)) = ty.split_once('@') {
        (base.trim(), Some(reg.trim()))
    } else {
        (ty.trim(), None)
    };
    if let Some(rest) = core.strip_prefix("mut ") {
        (true, rest.trim(), reg)
    } else {
        (false, core, reg)
    }
}

fn is_primitive_type(s: &str) -> bool {
    matches!(
        s,
        "u8" | "u16"
            | "u32"
            | "u64"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "f32"
            | "f64"
            | "bool"
            | "unit"
    )
}

fn parse_slice_type(ty: &str) -> Option<(bool, &str)> {
    let t = ty.trim();
    if let Some(rest) = t.strip_prefix("&mut [").and_then(|s| s.strip_suffix(']')) {
        Some((true, rest.trim()))
    } else if let Some(rest) = t.strip_prefix("&[").and_then(|s| s.strip_suffix(']')) {
        Some((false, rest.trim()))
    } else {
        None
    }
}

fn parse_fixed_array_type(ty: &str) -> Option<(&str, &str)> {
    let t = ty.trim();
    let inner = t.strip_prefix('[')?.strip_suffix(']')?;
    let mut angle = 0usize;
    let mut bracket = 0usize;
    for (i, ch) in inner.char_indices() {
        match ch {
            '<' => angle += 1,
            '>' => angle = angle.saturating_sub(1),
            '[' => bracket += 1,
            ']' => bracket = bracket.saturating_sub(1),
            ';' if angle == 0 && bracket == 0 => {
                return Some((inner[..i].trim(), inner[i + 1..].trim()));
            }
            _ => {}
        }
    }
    None
}

/// Canonical identifier slug for a concrete type argument (`u64` -> `u64`, `Pair<u64, bool>` -> `Pair__inst__u64__bool`).
pub fn mangle_type_slug(ty: &str) -> String {
    let (base_ty, _reg) = strip_region(ty);
    if let Some(cap_label) = crate::v70::parse_cap_type(base_ty) {
        return format!("cap_{}", cap_label.replace(['.', '-'], "_"));
    }
    if let Some((is_mut, elem)) = parse_slice_type(base_ty) {
        let eslug = mangle_type_slug(elem);
        return if is_mut {
            format!("slice_mut_{eslug}")
        } else {
            format!("slice_ro_{eslug}")
        };
    }
    if let Some((elem, sz)) = parse_fixed_array_type(base_ty) {
        return format!("arr_{}_{}", mangle_type_slug(elem), sz.replace(' ', ""));
    }
    let (base, args) = split_generic_header(base_ty);
    if args.is_empty() {
        base.to_string()
    } else {
        mangle_inst_name(base, &args)
    }
}

/// Canonical mangled identifier for a specialized type, variant, or function (`Option__inst__u64`).
pub fn mangle_inst_name(base: &str, args: &[String]) -> String {
    if args.is_empty() {
        base.to_string()
    } else {
        let slugs: Vec<String> = args.iter().map(|a| mangle_type_slug(a)).collect();
        format!("{base}__inst__{}", slugs.join("__"))
    }
}

fn decl_has_generics(d: &SurfaceDecl) -> bool {
    match d {
        SurfaceDecl::Use { .. } | SurfaceDecl::EffectDef { .. } => false,
        SurfaceDecl::TypeDef {
            type_params,
            fields,
            ..
        } => !type_params.is_empty() || fields.iter().any(|(_, t)| t.contains('<')),
        SurfaceDecl::EnumDef {
            type_params,
            variants,
            ..
        } => {
            !type_params.is_empty()
                || variants
                    .iter()
                    .any(|v| v.fields.iter().any(|(_, t)| t.contains('<')))
        }
        SurfaceDecl::Func(f) => {
            !f.type_params.is_empty()
                || f.params.iter().any(|p| p.ty.contains('<'))
                || f.ret_type.contains('<')
                || f.requires.iter().any(expr_has_generics_or_poly_slice)
                || f.ensures.iter().any(expr_has_generics_or_poly_slice)
                || expr_has_generics_or_poly_slice(&f.body)
        }
        SurfaceDecl::MutualBlock(inner) => inner.iter().any(decl_has_generics),
    }
}

fn expr_has_generics_or_poly_slice(e: &SurfaceExpr) -> bool {
    match e {
        SurfaceExpr::Call {
            func,
            type_args,
            args,
        } => {
            !type_args.is_empty()
                || func == "slice_get"
                || func == "slice_set"
                || crate::v70::is_v70_intrinsic(func)
                || args.iter().any(expr_has_generics_or_poly_slice)
        }
        SurfaceExpr::RecordConstruct {
            type_args, fields, ..
        } => {
            !type_args.is_empty()
                || fields
                    .iter()
                    .any(|(_, fe)| expr_has_generics_or_poly_slice(fe))
        }
        SurfaceExpr::Let { val, body, .. }
        | SurfaceExpr::LetMut { val, body, .. }
        | SurfaceExpr::AssignMut { val, body, .. } => {
            expr_has_generics_or_poly_slice(val) || expr_has_generics_or_poly_slice(body)
        }
        SurfaceExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_has_generics_or_poly_slice(cond)
                || expr_has_generics_or_poly_slice(then_branch)
                || expr_has_generics_or_poly_slice(else_branch)
        }
        SurfaceExpr::Match { scrutinee, arms } => {
            expr_has_generics_or_poly_slice(scrutinee)
                || arms
                    .iter()
                    .any(|a| expr_has_generics_or_poly_slice(&a.body))
        }
        SurfaceExpr::Loop { init, cond, step } => {
            init.iter()
                .any(|(_, ie)| expr_has_generics_or_poly_slice(ie))
                || expr_has_generics_or_poly_slice(cond)
                || expr_has_generics_or_poly_slice(step)
        }
        SurfaceExpr::Binary { lhs, rhs, .. } => {
            expr_has_generics_or_poly_slice(lhs) || expr_has_generics_or_poly_slice(rhs)
        }
        SurfaceExpr::Unary { expr: inner, .. }
        | SurfaceExpr::Ret(inner)
        | SurfaceExpr::FieldAccess { target: inner, .. }
        | SurfaceExpr::RegionScope { body: inner, .. } => expr_has_generics_or_poly_slice(inner),
        SurfaceExpr::Block(es)
        | SurfaceExpr::DialectOp { args: es, .. }
        | SurfaceExpr::Reuse { args: es, .. }
        | SurfaceExpr::RegionAlloc { args: es, .. } => {
            es.iter().any(expr_has_generics_or_poly_slice)
        }
        _ => false,
    }
}

#[derive(Clone)]
struct GenericStructDef {
    name: String,
    type_params: Vec<String>,
    fields: Vec<(String, String)>,
}

#[derive(Clone)]
struct GenericEnumDef {
    name: String,
    type_params: Vec<String>,
    variants: Vec<SurfaceVariant>,
}

struct MonomorphCtx {
    concrete_structs: HashMap<String, Vec<(String, String)>>,
    concrete_enums: HashMap<String, Vec<SurfaceVariant>>,
    generic_structs: HashMap<String, GenericStructDef>,
    generic_enums: HashMap<String, GenericEnumDef>,
    variant_owners: HashMap<String, Vec<(String, usize, bool)>>, // (enum_name, v_idx, is_generic)
    concrete_funcs: HashMap<String, (Vec<String>, String)>,
    generic_funcs: HashMap<String, SurfaceFunc>,

    instantiated_structs: BTreeMap<String, SurfaceDecl>,
    in_progress_structs: HashSet<String>,
    instantiated_enums: BTreeMap<String, SurfaceDecl>,
    in_progress_enums: HashSet<String>,
    instantiated_funcs: BTreeMap<String, SurfaceFunc>,
    in_progress_funcs: HashSet<String>,
    active_tparam_subst: HashMap<String, String>,
}

impl MonomorphCtx {
    fn new() -> Self {
        Self {
            concrete_structs: HashMap::new(),
            concrete_enums: HashMap::new(),
            generic_structs: HashMap::new(),
            generic_enums: HashMap::new(),
            variant_owners: HashMap::new(),
            concrete_funcs: HashMap::new(),
            generic_funcs: HashMap::new(),
            instantiated_structs: BTreeMap::new(),
            in_progress_structs: HashSet::new(),
            instantiated_enums: BTreeMap::new(),
            in_progress_enums: HashSet::new(),
            instantiated_funcs: BTreeMap::new(),
            in_progress_funcs: HashSet::new(),
            active_tparam_subst: HashMap::new(),
        }
    }

    fn expected_type_arity(&self, base: &str) -> Option<usize> {
        if let Some(gs) = self.generic_structs.get(base) {
            Some(gs.type_params.len())
        } else if let Some(ge) = self.generic_enums.get(base) {
            Some(ge.type_params.len())
        } else if self.concrete_structs.contains_key(base) || self.concrete_enums.contains_key(base)
        {
            Some(0)
        } else {
            None
        }
    }

    fn register_decl(&mut self, d: &SurfaceDecl) {
        match d {
            SurfaceDecl::TypeDef {
                name,
                type_params,
                fields,
            } => {
                if type_params.is_empty() {
                    self.concrete_structs.insert(name.clone(), fields.clone());
                } else {
                    self.generic_structs.insert(
                        name.clone(),
                        GenericStructDef {
                            name: name.clone(),
                            type_params: type_params.clone(),
                            fields: fields.clone(),
                        },
                    );
                }
            }
            SurfaceDecl::EnumDef {
                name,
                type_params,
                variants,
            } => {
                let is_gen = !type_params.is_empty();
                for (v_idx, v) in variants.iter().enumerate() {
                    self.variant_owners
                        .entry(v.name.clone())
                        .or_default()
                        .push((name.clone(), v_idx, is_gen));
                }
                if is_gen {
                    self.generic_enums.insert(
                        name.clone(),
                        GenericEnumDef {
                            name: name.clone(),
                            type_params: type_params.clone(),
                            variants: variants.clone(),
                        },
                    );
                } else {
                    self.concrete_enums.insert(name.clone(), variants.clone());
                }
            }
            SurfaceDecl::Func(f) => {
                if f.type_params.is_empty() {
                    self.concrete_funcs.insert(
                        f.name.clone(),
                        (
                            f.params.iter().map(|p| p.ty.clone()).collect(),
                            f.ret_type.clone(),
                        ),
                    );
                } else {
                    self.generic_funcs.insert(f.name.clone(), f.clone());
                }
            }
            SurfaceDecl::MutualBlock(inner) => {
                for id in inner {
                    self.register_decl(id);
                }
            }
            SurfaceDecl::Use { .. } | SurfaceDecl::EffectDef { .. } => {}
        }
    }

    fn is_supported_vec_elem_type(
        &self,
        elem_ty: &str,
        active_tparams: &HashSet<String>,
    ) -> bool {
        let (clean, _) = strip_region(elem_ty);
        if parse_slice_type(clean).is_some()
            || parse_fixed_array_type(clean).is_some()
            || crate::v70::is_cap_type(clean)
            || clean == "unit"
        {
            return false;
        }
        if crate::v70::is_vec_primitive_elem(clean) || clean == "Str" {
            return true;
        }
        if active_tparams.contains(clean) {
            return true;
        }
        let (ebase, _) = split_generic_header(clean);
        self.concrete_structs.contains_key(ebase) || self.generic_structs.contains_key(ebase)
    }

    /// Validates that `ty` has valid type arity and only references declared types or `active_tparams`.
    fn validate_type_well_formed(
        &self,
        ty: &str,
        active_tparams: &HashSet<String>,
    ) -> Result<(), DiagnosticGraph> {
        let (base_ty, _reg) = strip_region(ty);
        if let Some((_, elem)) = parse_slice_type(base_ty) {
            return self.validate_type_well_formed(elem, active_tparams);
        }
        if let Some((elem, _)) = parse_fixed_array_type(base_ty) {
            return self.validate_type_well_formed(elem, active_tparams);
        }

        let (base, args) = split_generic_header(base_ty);
        if base == "Str" {
            if !args.is_empty() {
                return Err(arity_err(format!(
                    "Built-in type 'Str' does not accept generic type arguments ('{ty}')"
                )));
            }
            return Ok(());
        }
        if base == "Cap" {
            if !crate::v70::is_cap_type(base_ty) {
                return Err(arity_err(format!(
                    "Invalid capability token type '{ty}'; expected Cap<\"<label>\">"
                )));
            }
            return Ok(());
        }
        if base == "Vec" {
            if args.len() != 1 {
                return Err(arity_err(format!(
                    "Type 'Vec' expects 1 type argument, but {} provided in '{ty}'",
                    args.len()
                )));
            }
            self.validate_type_well_formed(&args[0], active_tparams)?;
            if !self.is_supported_vec_elem_type(&args[0], active_tparams) {
                return Err(arity_err(format!(
                    "Unsupported Vec element type '{}' in '{ty}': Vec<T> supports u8, u32, u64, i64, f32, f64, bool, Str, and concrete TypeDef structs",
                    args[0]
                )));
            }
            return Ok(());
        }
        if is_primitive_type(base) {
            if !args.is_empty() {
                return Err(arity_err(format!(
                    "Primitive type '{base}' does not accept generic type arguments ('{ty}')"
                )));
            }
            return Ok(());
        }
        if active_tparams.contains(base) {
            if !args.is_empty() {
                return Err(arity_err(format!(
                    "Type parameter '{base}' cannot be applied as a higher-kinded constructor ('{ty}')"
                )));
            }
            return Ok(());
        }
        if let Some(expected) = self.expected_type_arity(base) {
            if args.len() != expected {
                return Err(arity_err(format!(
                    "Type '{base}' expects {expected} type argument(s), but {} provided in '{ty}'",
                    args.len()
                )));
            }
            for a in &args {
                self.validate_type_well_formed(a, active_tparams)?;
            }
            return Ok(());
        }
        Err(arity_err(format!(
            "Unbound type parameter or undeclared type '{base}' in '{ty}'"
        )))
    }

    /// Validates declaration-level type annotations and probes generic types for non-regular
    /// expanding polymorphic recursion (`Loop<T> -> Loop<Pair<T, T>>`).
    fn validate_all_declarations(&mut self, decls: &[SurfaceDecl]) -> Result<(), DiagnosticGraph> {
        for d in decls {
            match d {
                SurfaceDecl::TypeDef {
                    type_params,
                    fields,
                    ..
                } => {
                    let tp_set: HashSet<String> = type_params.iter().cloned().collect();
                    for (_, fty) in fields {
                        self.validate_type_well_formed(fty, &tp_set)?;
                    }
                }
                SurfaceDecl::EnumDef {
                    type_params,
                    variants,
                    ..
                } => {
                    let tp_set: HashSet<String> = type_params.iter().cloned().collect();
                    for v in variants {
                        for (_, fty) in &v.fields {
                            self.validate_type_well_formed(fty, &tp_set)?;
                        }
                    }
                }
                SurfaceDecl::Func(f) => {
                    let tp_set: HashSet<String> = f.type_params.iter().cloned().collect();
                    for p in &f.params {
                        self.validate_type_well_formed(&p.ty, &tp_set)?;
                    }
                    self.validate_type_well_formed(&f.ret_type, &tp_set)?;
                }
                SurfaceDecl::MutualBlock(inner) => self.validate_all_declarations(inner)?,
                _ => {}
            }
        }

        // Static non-regular polymorphic recursion probe for all generic structs/enums
        let gen_struct_names: Vec<(String, usize)> = self
            .generic_structs
            .values()
            .map(|g| (g.name.clone(), g.type_params.len()))
            .collect();
        for (gname, arity) in gen_struct_names {
            let dummy_args = vec!["u64".to_string(); arity];
            let probe_ty = format_generic_header(&gname, &dummy_args);
            let mut visited = HashSet::new();
            self.probe_type_expansion(&probe_ty, 0, &mut visited)?;
        }

        let gen_enum_names: Vec<(String, usize)> = self
            .generic_enums
            .values()
            .map(|g| (g.name.clone(), g.type_params.len()))
            .collect();
        for (gname, arity) in gen_enum_names {
            let dummy_args = vec!["u64".to_string(); arity];
            let probe_ty = format_generic_header(&gname, &dummy_args);
            let mut visited = HashSet::new();
            self.probe_type_expansion(&probe_ty, 0, &mut visited)?;
        }

        Ok(())
    }

    fn probe_type_expansion(
        &self,
        concrete_ty: &str,
        depth: usize,
        visited: &mut HashSet<String>,
    ) -> Result<(), DiagnosticGraph> {
        if depth > MAX_MONOMORPH_DEPTH {
            return Err(cycle_err(format!(
                "Polymorphic type expansion exceeded MAX_MONOMORPH_DEPTH ({MAX_MONOMORPH_DEPTH}) at '{concrete_ty}'"
            )));
        }
        let (base_ty, _) = strip_region(concrete_ty);
        if crate::v70::is_cap_type(base_ty) || base_ty == "Str" {
            return Ok(());
        }
        if let Some((_, elem)) = parse_slice_type(base_ty) {
            return self.probe_type_expansion(elem, depth, visited);
        }
        if let Some((elem, _)) = parse_fixed_array_type(base_ty) {
            return self.probe_type_expansion(elem, depth, visited);
        }
        let (base, args) = split_generic_header(base_ty);
        if args.is_empty() {
            return Ok(());
        }
        for a in &args {
            self.probe_type_expansion(a, depth + 1, visited)?;
        }
        let canon = format_generic_header(base, &args);
        if !visited.insert(canon) {
            return Ok(());
        }
        if let Some(gs) = self.generic_structs.get(base) {
            let map: HashMap<String, String> = gs
                .type_params
                .iter()
                .cloned()
                .zip(args.iter().cloned())
                .collect();
            for (_, fty) in &gs.fields {
                let sub = subst_type_vars_str(fty, &map);
                self.probe_type_expansion(&sub, depth + 1, visited)?;
            }
        } else if let Some(ge) = self.generic_enums.get(base) {
            let map: HashMap<String, String> = ge
                .type_params
                .iter()
                .cloned()
                .zip(args.iter().cloned())
                .collect();
            for v in &ge.variants {
                for (_, fty) in &v.fields {
                    let sub = subst_type_vars_str(fty, &map);
                    self.probe_type_expansion(&sub, depth + 1, visited)?;
                }
            }
        }
        Ok(())
    }

    /// Converts an unmangled concrete type (`Option<u64>`, `&[Pair<u64, bool>]`) into its lowered
    /// monomorphic type string (`Option__inst__u64`, `&[Pair__inst__u64__bool]`), materializing
    /// specialized struct/enum declarations on demand.
    fn materialize_concrete_type(
        &mut self,
        ty: &str,
        depth: usize,
    ) -> Result<String, DiagnosticGraph> {
        if depth > MAX_MONOMORPH_DEPTH {
            return Err(cycle_err(format!(
                "Polymorphic type instantiation exceeded MAX_MONOMORPH_DEPTH ({MAX_MONOMORPH_DEPTH}) on '{ty}'"
            )));
        }
        self.validate_type_well_formed(ty, &HashSet::new())?;

        let (is_mut_qual, base_ty, reg) = split_mut_and_region(ty);
        let lowered_core = if base_ty == "Str" || crate::v70::is_cap_type(base_ty) {
            base_ty.to_string()
        } else if let Some((_, elem)) = crate::v70::parse_vec_type(base_ty) {
            let m_elem = self.materialize_concrete_type(&elem, depth + 1)?;
            format!("Vec<{m_elem}>")
        } else if let Some((is_mut, elem)) = parse_slice_type(base_ty) {
            let m_elem = self.materialize_concrete_type(elem, depth + 1)?;
            if is_mut {
                format!("&mut [{m_elem}]")
            } else {
                format!("&[{m_elem}]")
            }
        } else if let Some((elem, sz)) = parse_fixed_array_type(base_ty) {
            let m_elem = self.materialize_concrete_type(elem, depth + 1)?;
            format!("[{m_elem}; {sz}]")
        } else {
            let (base, args) = split_generic_header(base_ty);
            if args.is_empty() {
                base.to_string()
            } else if self.generic_structs.contains_key(base) {
                self.ensure_struct_inst(base, &args, depth + 1)?
            } else if self.generic_enums.contains_key(base) {
                self.ensure_enum_inst(base, &args, depth + 1)?
            } else {
                return Err(arity_err(format!("Unknown generic type '{base}' in '{ty}'")));
            }
        };

        let with_mut = if is_mut_qual {
            format!("mut {lowered_core}")
        } else {
            lowered_core
        };

        if let Some(r) = reg {
            Ok(format!("{with_mut} @ {r}"))
        } else {
            Ok(with_mut)
        }
    }

    fn ensure_struct_inst(
        &mut self,
        base: &str,
        args: &[String],
        depth: usize,
    ) -> Result<String, DiagnosticGraph> {
        if depth > MAX_MONOMORPH_DEPTH {
            return Err(cycle_err(format!(
                "Struct instantiation '{base}<{}>' exceeded MAX_MONOMORPH_DEPTH ({MAX_MONOMORPH_DEPTH})",
                args.join(", ")
            )));
        }
        let gs = self
            .generic_structs
            .get(base)
            .cloned()
            .ok_or_else(|| arity_err(format!("Unknown generic struct '{base}'")))?;
        if gs.type_params.len() != args.len() {
            return Err(arity_err(format!(
                "Generic struct '{base}' expects {} type argument(s), got {}",
                gs.type_params.len(),
                args.len()
            )));
        }
        for a in args {
            self.validate_type_well_formed(a, &HashSet::new())?;
        }
        let mangled = mangle_inst_name(base, args);
        if self.instantiated_structs.contains_key(&mangled)
            || self.in_progress_structs.contains(&mangled)
        {
            return Ok(mangled);
        }
        self.in_progress_structs.insert(mangled.clone());
        let map: HashMap<String, String> = gs
            .type_params
            .iter()
            .cloned()
            .zip(args.iter().cloned())
            .collect();
        let mut new_fields = Vec::with_capacity(gs.fields.len());
        for (fname, fty) in &gs.fields {
            let sub_ty = subst_type_vars_str(fty, &map);
            let mat_ty = self.materialize_concrete_type(&sub_ty, depth + 1)?;
            new_fields.push((fname.clone(), mat_ty));
        }
        self.in_progress_structs.remove(&mangled);
        self.instantiated_structs.insert(
            mangled.clone(),
            SurfaceDecl::TypeDef {
                name: mangled.clone(),
                type_params: Vec::new(),
                fields: new_fields,
            },
        );
        Ok(mangled)
    }

    fn ensure_enum_inst(
        &mut self,
        base: &str,
        args: &[String],
        depth: usize,
    ) -> Result<String, DiagnosticGraph> {
        if depth > MAX_MONOMORPH_DEPTH {
            return Err(cycle_err(format!(
                "Enum instantiation '{base}<{}>' exceeded MAX_MONOMORPH_DEPTH ({MAX_MONOMORPH_DEPTH})",
                args.join(", ")
            )));
        }
        let ge = self
            .generic_enums
            .get(base)
            .cloned()
            .ok_or_else(|| arity_err(format!("Unknown generic enum '{base}'")))?;
        if ge.type_params.len() != args.len() {
            return Err(arity_err(format!(
                "Generic enum '{base}' expects {} type argument(s), got {}",
                ge.type_params.len(),
                args.len()
            )));
        }
        for a in args {
            self.validate_type_well_formed(a, &HashSet::new())?;
        }
        let mangled = mangle_inst_name(base, args);
        if self.instantiated_enums.contains_key(&mangled)
            || self.in_progress_enums.contains(&mangled)
        {
            return Ok(mangled);
        }
        self.in_progress_enums.insert(mangled.clone());
        let map: HashMap<String, String> = ge
            .type_params
            .iter()
            .cloned()
            .zip(args.iter().cloned())
            .collect();
        let mut new_variants = Vec::with_capacity(ge.variants.len());
        for v in &ge.variants {
            let mut v_fields = Vec::with_capacity(v.fields.len());
            for (fname, fty) in &v.fields {
                let sub_ty = subst_type_vars_str(fty, &map);
                let mat_ty = self.materialize_concrete_type(&sub_ty, depth + 1)?;
                v_fields.push((fname.clone(), mat_ty));
            }
            new_variants.push(SurfaceVariant {
                name: mangle_inst_name(&v.name, args),
                fields: v_fields,
            });
        }
        self.in_progress_enums.remove(&mangled);
        self.instantiated_enums.insert(
            mangled.clone(),
            SurfaceDecl::EnumDef {
                name: mangled.clone(),
                type_params: Vec::new(),
                variants: new_variants,
            },
        );
        Ok(mangled)
    }

    fn ensure_func_inst(
        &mut self,
        base: &str,
        args: &[String],
        depth: usize,
    ) -> Result<String, DiagnosticGraph> {
        if depth > MAX_MONOMORPH_DEPTH {
            return Err(cycle_err(format!(
                "Polymorphic function recursion on '{base}<{}>' exceeded MAX_MONOMORPH_DEPTH ({MAX_MONOMORPH_DEPTH})",
                args.join(", ")
            )));
        }
        let gf = self
            .generic_funcs
            .get(base)
            .cloned()
            .ok_or_else(|| arity_err(format!("Unknown generic function '{base}'")))?;
        if gf.type_params.len() != args.len() {
            return Err(arity_err(format!(
                "Generic function '{base}' expects {} type argument(s), got {}",
                gf.type_params.len(),
                args.len()
            )));
        }
        for a in args {
            self.validate_type_well_formed(a, &HashSet::new())?;
        }
        let mangled = mangle_inst_name(base, args);
        if self.instantiated_funcs.contains_key(&mangled)
            || self.in_progress_funcs.contains(&mangled)
        {
            return Ok(mangled);
        }
        self.in_progress_funcs.insert(mangled.clone());

        let map: HashMap<String, String> = gf
            .type_params
            .iter()
            .cloned()
            .zip(args.iter().cloned())
            .collect();

        let mut unmangled_params = Vec::with_capacity(gf.params.len());
        let mut lowered_params = Vec::with_capacity(gf.params.len());
        for p in &gf.params {
            let sub_ty = subst_type_vars_str(&p.ty, &map);
            let mat_ty = self.materialize_concrete_type(&sub_ty, depth + 1)?;
            unmangled_params.push((p.name.clone(), sub_ty));
            lowered_params.push(SurfaceParam {
                name: p.name.clone(),
                ty: mat_ty,
                is_borrow: p.is_borrow,
            });
        }
        let unmangled_ret = subst_type_vars_str(&gf.ret_type, &map);
        let lowered_ret = self.materialize_concrete_type(&unmangled_ret, depth + 1)?;

        let mut var_env: Vec<(String, Option<String>)> = unmangled_params
            .into_iter()
            .map(|(n, t)| (n, Some(t)))
            .collect();

        let prev_subst = std::mem::replace(&mut self.active_tparam_subst, map);
        let spec_res = (|| -> Result<(Vec<SurfaceExpr>, Vec<SurfaceExpr>, SurfaceExpr), DiagnosticGraph> {
            let mut new_reqs = Vec::with_capacity(gf.requires.len());
            for req in &gf.requires {
                new_reqs.push(self.specialize_expr(req, &mut var_env, Some("bool"), depth + 1)?);
            }

            var_env.push(("ret".to_string(), Some(unmangled_ret.clone())));
            let mut new_ens = Vec::with_capacity(gf.ensures.len());
            for ens in &gf.ensures {
                new_ens.push(self.specialize_expr(ens, &mut var_env, Some("bool"), depth + 1)?);
            }
            var_env.pop();

            let new_body =
                self.specialize_expr(&gf.body, &mut var_env, Some(&unmangled_ret), depth + 1)?;
            Ok((new_reqs, new_ens, new_body))
        })();
        self.active_tparam_subst = prev_subst;
        let (new_reqs, new_ens, new_body) = spec_res?;

        self.in_progress_funcs.remove(&mangled);
        self.instantiated_funcs.insert(
            mangled.clone(),
            SurfaceFunc {
                name: mangled.clone(),
                type_params: Vec::new(),
                params: lowered_params,
                ret_type: lowered_ret,
                effects: gf.effects,
                requires: new_reqs,
                ensures: new_ens,
                body: new_body,
            },
        );
        Ok(mangled)
    }

    fn specialize_concrete_func(
        &mut self,
        f: &SurfaceFunc,
    ) -> Result<SurfaceFunc, DiagnosticGraph> {
        let mut var_env: Vec<(String, Option<String>)> = Vec::with_capacity(f.params.len() + 2);
        let mut lowered_params = Vec::with_capacity(f.params.len());
        for p in &f.params {
            let mat_ty = self.materialize_concrete_type(&p.ty, 0)?;
            var_env.push((p.name.clone(), Some(p.ty.clone())));
            lowered_params.push(SurfaceParam {
                name: p.name.clone(),
                ty: mat_ty,
                is_borrow: p.is_borrow,
            });
        }
        let lowered_ret = self.materialize_concrete_type(&f.ret_type, 0)?;

        let mut new_reqs = Vec::with_capacity(f.requires.len());
        for req in &f.requires {
            new_reqs.push(self.specialize_expr(req, &mut var_env, Some("bool"), 0)?);
        }

        var_env.push(("ret".to_string(), Some(f.ret_type.clone())));
        let mut new_ens = Vec::with_capacity(f.ensures.len());
        for ens in &f.ensures {
            new_ens.push(self.specialize_expr(ens, &mut var_env, Some("bool"), 0)?);
        }
        var_env.pop();

        let new_body = self.specialize_expr(&f.body, &mut var_env, Some(&f.ret_type), 0)?;

        Ok(SurfaceFunc {
            name: f.name.clone(),
            type_params: Vec::new(),
            params: lowered_params,
            ret_type: lowered_ret,
            effects: f.effects.clone(),
            requires: new_reqs,
            ensures: new_ens,
            body: new_body,
        })
    }

    fn infer_concrete_expr_type(
        &self,
        expr: &SurfaceExpr,
        var_env: &mut Vec<(String, Option<String>)>,
        expected_ty: Option<&str>,
    ) -> Option<String> {
        match expr {
            SurfaceExpr::ConstU64(_) => Some("u64".into()),
            SurfaceExpr::ConstI64(_) => Some("i64".into()),
            SurfaceExpr::ConstF64(_) => Some("f64".into()),
            SurfaceExpr::ConstBool(_) => Some("bool".into()),
            SurfaceExpr::ConstUnit => Some("unit".into()),
            SurfaceExpr::StringLit(_) => Some("string".into()),
            SurfaceExpr::Var(name) | SurfaceExpr::Dup(name) => {
                if let Some((_, ty)) = var_env.iter().rev().find(|(n, _)| n == name) {
                    return ty.clone();
                }
                if matches!(expr, SurfaceExpr::Var(_)) {
                    if let Some(owners) = self.variant_owners.get(name.as_str()) {
                        if let Some(et) = expected_ty {
                            let (et_base, et_args) = split_generic_header(strip_region(et).0);
                            if !et_args.is_empty()
                                && owners.iter().any(|(en, _, is_g)| *is_g && en == et_base)
                            {
                                return Some(strip_region(et).0.to_string());
                            }
                            if et_args.is_empty()
                                && owners.iter().any(|(en, _, is_g)| !*is_g && en == et_base)
                            {
                                return Some(et_base.to_string());
                            }
                        }
                        let concrete_owners: Vec<_> =
                            owners.iter().filter(|(_, _, is_g)| !*is_g).collect();
                        if concrete_owners.len() == 1 && owners.len() == 1 {
                            return Some(concrete_owners[0].0.clone());
                        }
                    }
                }
                None
            }
            SurfaceExpr::Unary { op, expr: inner } if op == "-" => self
                .infer_concrete_expr_type(inner, var_env, expected_ty)
                .or_else(|| Some("i64".into())),
            SurfaceExpr::Unary { op, .. } if op == "!" => Some("bool".into()),
            SurfaceExpr::Binary { op, lhs, rhs } => {
                if matches!(
                    op.as_str(),
                    "==" | "!=" | "<" | "<=" | ">" | ">=" | "&&" | "||"
                ) {
                    Some("bool".into())
                } else {
                    self.infer_concrete_expr_type(lhs, var_env, expected_ty)
                        .or_else(|| self.infer_concrete_expr_type(rhs, var_env, expected_ty))
                }
            }
            SurfaceExpr::FieldAccess { target, field } => {
                let t_ty = self.infer_concrete_expr_type(target, var_env, None)?;
                let base_ty = strip_region(&t_ty).0;
                if let Some(fields) = self.concrete_structs.get(base_ty) {
                    return fields
                        .iter()
                        .find(|(fnm, _)| fnm == field)
                        .map(|(_, fty)| fty.clone());
                }
                let (s_base, s_args) = split_generic_header(base_ty);
                let gs = self.generic_structs.get(s_base)?;
                let raw_fty = gs
                    .fields
                    .iter()
                    .find(|(fnm, _)| fnm == field)
                    .map(|(_, fty)| fty.clone())?;
                let map: HashMap<String, String> = gs
                    .type_params
                    .iter()
                    .cloned()
                    .zip(s_args)
                    .collect();
                Some(subst_type_vars_str(&raw_fty, &map))
            }
            SurfaceExpr::Call {
                func,
                type_args,
                args,
            } => {
                let sub_targs: Vec<String> = type_args
                    .iter()
                    .map(|t| subst_type_vars_str(t, &self.active_tparam_subst))
                    .collect();
                if let Some(spec) = crate::v70::lookup_v70_intrinsic(func) {
                    let vec_elem = if let Some(ta) = sub_targs.first() {
                        Some(ta.clone())
                    } else if spec.name == "vec_new" {
                        expected_ty.and_then(|et| crate::v70::parse_vec_type(et).map(|(_, e)| e))
                    } else if matches!(spec.kind, crate::v70::V70IntrinsicKind::Vec) {
                        args.first()
                            .and_then(|a0| self.infer_concrete_expr_type(a0, var_env, None))
                            .and_then(|ty| crate::v70::parse_vec_type(&ty).map(|(_, e)| e))
                    } else {
                        None
                    };
                    return crate::v70::resolve_v70_intrinsic_ret_type(
                        spec.name,
                        vec_elem.as_deref(),
                    );
                }
                if func == "slice_len" {
                    return Some("u64".into());
                }
                if func == "slice_get" {
                    if let Some(ta) = sub_targs.first() {
                        return Some(ta.clone());
                    }
                    if let Some(a0) = args.first() {
                        if let Some(s_ty) = self.infer_concrete_expr_type(a0, var_env, None) {
                            if let Some((_, elem)) = parse_slice_type(strip_region(&s_ty).0) {
                                return Some(elem.to_string());
                            }
                        }
                    }
                    return expected_ty.map(|s| s.to_string());
                }
                if func == "slice_set" {
                    return Some("unit".into());
                }
                if let Some(suffix) = func.strip_prefix("slice_get_") {
                    return Some(suffix.to_string());
                }
                if func.starts_with("slice_set_") {
                    return Some("unit".into());
                }
                if let Some((_, ret)) = self.concrete_funcs.get(func.as_str()) {
                    return Some(ret.clone());
                }
                if let Some(gf) = self.generic_funcs.get(func.as_str()) {
                    let resolved = self
                        .resolve_func_type_args(gf, &sub_targs, args, var_env, expected_ty)
                        .ok()?;
                    let map: HashMap<String, String> = gf
                        .type_params
                        .iter()
                        .cloned()
                        .zip(resolved)
                        .collect();
                    return Some(subst_type_vars_str(&gf.ret_type, &map));
                }
                None
            }
            SurfaceExpr::RecordConstruct {
                ctor,
                type_args,
                fields,
            } => {
                let sub_targs: Vec<String> = type_args
                    .iter()
                    .map(|t| subst_type_vars_str(t, &self.active_tparam_subst))
                    .collect();
                if self.concrete_structs.contains_key(ctor.as_str()) && sub_targs.is_empty() {
                    return Some(ctor.clone());
                }
                if let Some(gs) = self.generic_structs.get(ctor.as_str()) {
                    let resolved = self
                        .resolve_struct_type_args(gs, &sub_targs, fields, var_env, expected_ty)
                        .ok()?;
                    return Some(format_generic_header(&gs.name, &resolved));
                }
                if let Some((enum_name, resolved_args, is_gen)) = self
                    .resolve_enum_ctor(ctor, &sub_targs, fields, var_env, expected_ty)
                    .ok()?
                {
                    return if is_gen {
                        Some(format_generic_header(&enum_name, &resolved_args))
                    } else {
                        Some(enum_name)
                    };
                }
                None
            }
            SurfaceExpr::If {
                then_branch,
                else_branch,
                ..
            } => self
                .infer_concrete_expr_type(then_branch, var_env, expected_ty)
                .or_else(|| self.infer_concrete_expr_type(else_branch, var_env, expected_ty)),
            SurfaceExpr::Let { name, val, body } | SurfaceExpr::LetMut { name, val, body } => {
                let v_ty = self
                    .infer_concrete_expr_type(val, var_env, None)
                    .or_else(|| self.infer_binder_type_from_uses(name, body, var_env, expected_ty));
                var_env.push((name.clone(), v_ty));
                let res = self.infer_concrete_expr_type(body, var_env, expected_ty);
                var_env.pop();
                res
            }
            SurfaceExpr::AssignMut { body, .. } => {
                self.infer_concrete_expr_type(body, var_env, expected_ty)
            }
            SurfaceExpr::Match { scrutinee, arms } => {
                let s_ty = self.infer_concrete_expr_type(scrutinee, var_env, None);
                for arm in arms {
                    let prev = var_env.len();
                    self.bind_pattern_vars_unmangled(&arm.pattern, s_ty.as_deref(), var_env);
                    let arm_ty = self.infer_concrete_expr_type(&arm.body, var_env, expected_ty);
                    var_env.truncate(prev);
                    if arm_ty.is_some() {
                        return arm_ty;
                    }
                }
                expected_ty.map(|s| s.to_string())
            }
            SurfaceExpr::Block(es) => es
                .last()
                .and_then(|last| self.infer_concrete_expr_type(last, var_env, expected_ty)),
            SurfaceExpr::Ret(inner) | SurfaceExpr::RegionScope { body: inner, .. } => {
                self.infer_concrete_expr_type(inner, var_env, expected_ty)
            }
            SurfaceExpr::Loop { init, .. } => init
                .last()
                .and_then(|(_, ie)| self.infer_concrete_expr_type(ie, var_env, None)),
            _ => None,
        }
    }

    fn bind_pattern_vars_unmangled(
        &self,
        pat: &SurfacePattern,
        scrut_ty: Option<&str>,
        var_env: &mut Vec<(String, Option<String>)>,
    ) {
        match pat {
            SurfacePattern::Var(v) if v != "_" => {
                let is_variant = self.variant_owners.contains_key(v.as_str());
                if !is_variant {
                    var_env.push((v.clone(), scrut_ty.map(|s| s.to_string())));
                }
            }
            SurfacePattern::Record { ctor, fields } => {
                if let Some(st) = scrut_ty {
                    let base_st = strip_region(st).0;
                    let (st_base, st_args) = split_generic_header(base_st);
                    if let Some(ge) = self.generic_enums.get(st_base) {
                        let map: HashMap<String, String> = ge
                            .type_params
                            .iter()
                            .cloned()
                            .zip(st_args.iter().cloned())
                            .collect();
                        if let Some(sv) = ge.variants.iter().find(|v| v.name == *ctor) {
                            for (fnm, binding) in fields {
                                if binding != "_" {
                                    let fty = sv
                                        .fields
                                        .iter()
                                        .find(|(df, _)| df == fnm)
                                        .map(|(_, dt)| subst_type_vars_str(dt, &map));
                                    var_env.push((binding.clone(), fty));
                                }
                            }
                            return;
                        }
                    }
                    if let Some(vs) = self.concrete_enums.get(base_st) {
                        if let Some(sv) = vs.iter().find(|v| v.name == *ctor) {
                            for (fnm, binding) in fields {
                                if binding != "_" {
                                    let fty = sv
                                        .fields
                                        .iter()
                                        .find(|(df, _)| df == fnm)
                                        .map(|(_, dt)| dt.clone());
                                    var_env.push((binding.clone(), fty));
                                }
                            }
                            return;
                        }
                    }
                    if let Some(gs) = self.generic_structs.get(st_base) {
                        let map: HashMap<String, String> = gs
                            .type_params
                            .iter()
                            .cloned()
                            .zip(st_args)
                            .collect();
                        for (fnm, binding) in fields {
                            if binding != "_" {
                                let fty = gs
                                    .fields
                                    .iter()
                                    .find(|(df, _)| df == fnm)
                                    .map(|(_, dt)| subst_type_vars_str(dt, &map));
                                var_env.push((binding.clone(), fty));
                            }
                        }
                        return;
                    }
                    if let Some(cs) = self.concrete_structs.get(base_st) {
                        for (fnm, binding) in fields {
                            if binding != "_" {
                                let fty = cs
                                    .iter()
                                    .find(|(df, _)| df == fnm)
                                    .map(|(_, dt)| dt.clone());
                                var_env.push((binding.clone(), fty));
                            }
                        }
                        return;
                    }
                }
                for (_, binding) in fields {
                    if binding != "_" {
                        var_env.push((binding.clone(), None));
                    }
                }
            }
            _ => {}
        }
    }

    /// Scans downstream uses of `binder` inside `body` (e.g. `let x = None; option_unwrap_or(x, 7)`
    /// or `let mut x = None; x = Some { val: 1 }`) to infer `binder`'s concrete type.
    fn infer_binder_type_from_uses(
        &self,
        binder: &str,
        expr: &SurfaceExpr,
        var_env: &mut Vec<(String, Option<String>)>,
        expected_ty: Option<&str>,
    ) -> Option<String> {
        match expr {
            SurfaceExpr::Var(v) if v == binder => expected_ty.map(|s| s.to_string()),
            SurfaceExpr::Ret(inner) => {
                self.infer_binder_type_from_uses(binder, inner, var_env, expected_ty)
            }
            SurfaceExpr::AssignMut { target, val, body } => {
                if target == binder {
                    if let Some(vt) = self.infer_concrete_expr_type(val, var_env, None) {
                        return Some(vt);
                    }
                }
                self.infer_binder_type_from_uses(binder, val, var_env, None)
                    .or_else(|| self.infer_binder_type_from_uses(binder, body, var_env, expected_ty))
            }
            SurfaceExpr::Call {
                func,
                type_args,
                args,
            } => {
                if func == "vec_push"
                    && args.len() == 2
                    && matches!(&args[0], SurfaceExpr::Var(v) if v == binder)
                {
                    if let Some(ta) = type_args.first() {
                        let sub = subst_type_vars_str(ta, &self.active_tparam_subst);
                        return Some(format!("Vec<{sub}>"));
                    }
                    if let Some(et) = self.infer_concrete_expr_type(&args[1], var_env, None) {
                        return Some(format!("Vec<{et}>"));
                    }
                }
                if func == "vec_set"
                    && args.len() == 3
                    && matches!(&args[0], SurfaceExpr::Var(v) if v == binder)
                {
                    if let Some(ta) = type_args.first() {
                        let sub = subst_type_vars_str(ta, &self.active_tparam_subst);
                        return Some(format!("Vec<{sub}>"));
                    }
                    if let Some(et) = self.infer_concrete_expr_type(&args[2], var_env, None) {
                        return Some(format!("Vec<{et}>"));
                    }
                }
                if func == "vec_get"
                    && args.len() == 2
                    && matches!(&args[0], SurfaceExpr::Var(v) if v == binder)
                {
                    if let Some(ta) = type_args.first() {
                        let sub = subst_type_vars_str(ta, &self.active_tparam_subst);
                        return Some(format!("Vec<{sub}>"));
                    }
                    if let Some(et) = expected_ty {
                        return Some(format!("Vec<{et}>"));
                    }
                }
                if let Some((ps, _)) = self.concrete_funcs.get(func.as_str()) {
                    for (i, a) in args.iter().enumerate() {
                        if matches!(a, SurfaceExpr::Var(v) if v == binder) {
                            if let Some(pt) = ps.get(i) {
                                return Some(pt.clone());
                            }
                        }
                    }
                }
                if let Some(gf) = self.generic_funcs.get(func.as_str()) {
                    let tp_set: HashSet<String> = gf.type_params.iter().cloned().collect();
                    let mut bindings = HashMap::new();
                    if type_args.len() == gf.type_params.len() {
                        for (tp, ta) in gf.type_params.iter().zip(type_args.iter()) {
                            bindings.insert(tp.clone(), ta.clone());
                        }
                    }
                    for (p, a) in gf.params.iter().zip(args.iter()) {
                        if matches!(a, SurfaceExpr::Var(v) if v == binder) {
                            continue;
                        }
                        if let Some(at) = self.infer_concrete_expr_type(a, var_env, None) {
                            let _ = unify_types(&p.ty, &at, &tp_set, &mut bindings);
                        }
                    }
                    if let Some(et) = expected_ty {
                        let _ = unify_types(&gf.ret_type, et, &tp_set, &mut bindings);
                    }
                    if bindings.len() == gf.type_params.len() {
                        for (p, a) in gf.params.iter().zip(args.iter()) {
                            if matches!(a, SurfaceExpr::Var(v) if v == binder) {
                                return Some(subst_type_vars_str(&p.ty, &bindings));
                            }
                        }
                    }
                }
                for a in args {
                    if let Some(t) = self.infer_binder_type_from_uses(binder, a, var_env, None) {
                        return Some(t);
                    }
                }
                None
            }
            SurfaceExpr::Let { name, val, body } | SurfaceExpr::LetMut { name, val, body } => {
                if let Some(t) = self.infer_binder_type_from_uses(binder, val, var_env, None) {
                    return Some(t);
                }
                if name == binder {
                    return None;
                }
                let vt = self.infer_concrete_expr_type(val, var_env, None);
                var_env.push((name.clone(), vt));
                let res = self.infer_binder_type_from_uses(binder, body, var_env, expected_ty);
                var_env.pop();
                res
            }
            SurfaceExpr::If {
                cond,
                then_branch,
                else_branch,
            } => self
                .infer_binder_type_from_uses(binder, cond, var_env, Some("bool"))
                .or_else(|| {
                    self.infer_binder_type_from_uses(binder, then_branch, var_env, expected_ty)
                })
                .or_else(|| {
                    self.infer_binder_type_from_uses(binder, else_branch, var_env, expected_ty)
                }),
            SurfaceExpr::Match { scrutinee, arms } => {
                if let Some(t) = self.infer_binder_type_from_uses(binder, scrutinee, var_env, None)
                {
                    return Some(t);
                }
                for arm in arms {
                    if let Some(t) =
                        self.infer_binder_type_from_uses(binder, &arm.body, var_env, expected_ty)
                    {
                        return Some(t);
                    }
                }
                None
            }
            SurfaceExpr::Binary { op, lhs, rhs } => {
                if matches!(op.as_str(), "==" | "!=") {
                    if matches!(lhs.as_ref(), SurfaceExpr::Var(v) if v == binder) {
                        if let Some(rt) = self.infer_concrete_expr_type(rhs, var_env, None) {
                            return Some(rt);
                        }
                    }
                    if matches!(rhs.as_ref(), SurfaceExpr::Var(v) if v == binder) {
                        if let Some(lt) = self.infer_concrete_expr_type(lhs, var_env, None) {
                            return Some(lt);
                        }
                    }
                }
                self.infer_binder_type_from_uses(binder, lhs, var_env, None)
                    .or_else(|| self.infer_binder_type_from_uses(binder, rhs, var_env, None))
            }
            SurfaceExpr::Block(es) => {
                let len = es.len();
                for (i, e) in es.iter().enumerate() {
                    let exp = if i + 1 == len { expected_ty } else { None };
                    if let Some(t) = self.infer_binder_type_from_uses(binder, e, var_env, exp) {
                        return Some(t);
                    }
                }
                None
            }
            _ => None,
        }
    }

    fn resolve_func_type_args(
        &self,
        gf: &SurfaceFunc,
        explicit_type_args: &[String],
        args: &[SurfaceExpr],
        var_env: &mut Vec<(String, Option<String>)>,
        expected_ty: Option<&str>,
    ) -> Result<Vec<String>, DiagnosticGraph> {
        if !explicit_type_args.is_empty() {
            if explicit_type_args.len() != gf.type_params.len() {
                return Err(arity_err(format!(
                    "Call to generic function '{}' supplied {} type argument(s), expected {}",
                    gf.name,
                    explicit_type_args.len(),
                    gf.type_params.len()
                )));
            }
            for ta in explicit_type_args {
                self.validate_type_well_formed(ta, &HashSet::new())?;
            }
            return Ok(explicit_type_args.to_vec());
        }

        let tp_set: HashSet<String> = gf.type_params.iter().cloned().collect();
        let mut bindings = HashMap::new();

        for (p, a) in gf.params.iter().zip(args.iter()) {
            if let Some(arg_ty) = self.infer_concrete_expr_type(a, var_env, None) {
                if !unify_types(&p.ty, &arg_ty, &tp_set, &mut bindings) {
                    return Err(arity_err(format!(
                        "Conflicting type inference in call to '{}': parameter '{}' ('{}') vs '{}'",
                        gf.name, p.name, p.ty, arg_ty
                    )));
                }
            }
        }
        if let Some(et) = expected_ty {
            let _ = unify_types(&gf.ret_type, et, &tp_set, &mut bindings);
        }

        let mut resolved = Vec::with_capacity(gf.type_params.len());
        for tp in &gf.type_params {
            let Some(val) = bindings.get(tp) else {
                return Err(arity_err(format!(
                    "Cannot infer type parameter '{tp}' on call to '{}'; provide explicit '<...>' type arguments",
                    gf.name
                )));
            };
            self.validate_type_well_formed(val, &HashSet::new())?;
            resolved.push(val.clone());
        }
        Ok(resolved)
    }

    fn resolve_struct_type_args(
        &self,
        gs: &GenericStructDef,
        explicit_type_args: &[String],
        fields: &[(String, SurfaceExpr)],
        var_env: &mut Vec<(String, Option<String>)>,
        expected_ty: Option<&str>,
    ) -> Result<Vec<String>, DiagnosticGraph> {
        if !explicit_type_args.is_empty() {
            if explicit_type_args.len() != gs.type_params.len() {
                return Err(arity_err(format!(
                    "Constructor '{}' supplied {} type argument(s), expected {}",
                    gs.name,
                    explicit_type_args.len(),
                    gs.type_params.len()
                )));
            }
            for ta in explicit_type_args {
                self.validate_type_well_formed(ta, &HashSet::new())?;
            }
            return Ok(explicit_type_args.to_vec());
        }

        let tp_set: HashSet<String> = gs.type_params.iter().cloned().collect();
        let mut bindings = HashMap::new();

        if let Some(et) = expected_ty {
            let pat = format_generic_header(&gs.name, &gs.type_params);
            let _ = unify_types(&pat, et, &tp_set, &mut bindings);
        }
        for (fname, fexpr) in fields {
            if let Some((_, decl_fty)) = gs.fields.iter().find(|(df, _)| df == fname) {
                if let Some(inferred) = self.infer_concrete_expr_type(fexpr, var_env, None) {
                    if !unify_types(decl_fty, &inferred, &tp_set, &mut bindings) {
                        return Err(arity_err(format!(
                            "Conflicting type inference on field '{fname}' of '{}'",
                            gs.name
                        )));
                    }
                }
            }
        }

        let mut resolved = Vec::with_capacity(gs.type_params.len());
        for tp in &gs.type_params {
            let Some(val) = bindings.get(tp) else {
                return Err(arity_err(format!(
                    "Cannot infer type parameter '{tp}' on constructor '{}'; provide explicit '<...>' type arguments",
                    gs.name
                )));
            };
            self.validate_type_well_formed(val, &HashSet::new())?;
            resolved.push(val.clone());
        }
        Ok(resolved)
    }

    /// Resolves `(enum_name, type_args, is_generic)` for an enum variant constructor (`None`, `Some`, `Ok`, `Err`),
    /// honoring `#449` item 2 when both concrete (`OptionU64`) and generic (`Option<T>`) enums share variant names.
    fn resolve_enum_ctor(
        &self,
        ctor: &str,
        explicit_type_args: &[String],
        fields: &[(String, SurfaceExpr)],
        var_env: &mut Vec<(String, Option<String>)>,
        expected_ty: Option<&str>,
    ) -> Result<Option<(String, Vec<String>, bool)>, DiagnosticGraph> {
        let Some(owners) = self.variant_owners.get(ctor) else {
            if !explicit_type_args.is_empty() {
                return Err(arity_err(format!(
                    "Constructor '{ctor}' is not a declared generic struct or enum variant"
                )));
            }
            return Ok(None);
        };

        // 1. Explicit `<...>` type arguments always select a generic enum owner
        if !explicit_type_args.is_empty() {
            for ta in explicit_type_args {
                self.validate_type_well_formed(ta, &HashSet::new())?;
            }
            for (en, _, is_gen) in owners {
                if *is_gen {
                    if let Some(ge) = self.generic_enums.get(en) {
                        if ge.type_params.len() == explicit_type_args.len() {
                            return Ok(Some((en.clone(), explicit_type_args.to_vec(), true)));
                        }
                    }
                }
            }
            return Err(arity_err(format!(
                "Variant '{ctor}' has no generic enum definition accepting {} type argument(s)",
                explicit_type_args.len()
            )));
        }

        // 2. Expected type disambiguation (`Option<u64>` vs `OptionU64`)
        if let Some(et) = expected_ty {
            let base_et = strip_region(et).0;
            let (et_base, et_args) = split_generic_header(base_et);
            if !et_args.is_empty() {
                if owners.iter().any(|(en, _, is_gen)| *is_gen && en == et_base) {
                    if let Some(ge) = self.generic_enums.get(et_base) {
                        if ge.type_params.len() != et_args.len() {
                            return Err(arity_err(format!(
                                "Expected type '{et}' has wrong arity for '{}'",
                                ge.name
                            )));
                        }
                        return Ok(Some((et_base.to_string(), et_args, true)));
                    }
                }
            } else if owners.iter().any(|(en, _, is_gen)| !*is_gen && en == base_et) {
                return Ok(Some((base_et.to_string(), Vec::new(), false)));
            }
        }

        // 3. Field-driven inference (preferring unique generic owner when unambiguous, or concrete owner)
        let concrete_owners: Vec<_> = owners.iter().filter(|(_, _, is_g)| !*is_g).collect();
        let generic_owners: Vec<_> = owners.iter().filter(|(_, _, is_g)| *is_g).collect();

        if generic_owners.is_empty() && concrete_owners.len() == 1 {
            return Ok(Some((concrete_owners[0].0.clone(), Vec::new(), false)));
        }
        if !concrete_owners.is_empty() && !generic_owners.is_empty() && fields.is_empty() && expected_ty.is_none() {
            return Err(arity_err(format!(
                "Ambiguous zero-field variant '{ctor}' between concrete and generic enums without expected type"
            )));
        }
        if generic_owners.is_empty() {
            if let Some((en, _, _)) = concrete_owners.first() {
                return Ok(Some((en.clone(), Vec::new(), false)));
            }
        }

        if concrete_owners.is_empty() && generic_owners.len() == 1 {
            let (en, v_idx, _) = generic_owners[0];
            let ge = self.generic_enums.get(en).unwrap();
            let sv = &ge.variants[*v_idx];
            let tp_set: HashSet<String> = ge.type_params.iter().cloned().collect();
            let mut bindings = HashMap::new();
            for (fname, fexpr) in fields {
                if let Some((_, decl_fty)) = sv.fields.iter().find(|(df, _)| df == fname) {
                    if let Some(ity) = self.infer_concrete_expr_type(fexpr, var_env, None) {
                        let _ = unify_types(decl_fty, &ity, &tp_set, &mut bindings);
                    }
                }
            }
            let mut resolved = Vec::with_capacity(ge.type_params.len());
            for tp in &ge.type_params {
                let Some(val) = bindings.get(tp) else {
                    return Err(arity_err(format!(
                        "Cannot infer type parameter '{tp}' for zero-field/partial enum variant '{ctor}' of '{en}'; add a type annotation or '{ctor}<...>'"
                    )));
                };
                self.validate_type_well_formed(val, &HashSet::new())?;
                resolved.push(val.clone());
            }
            return Ok(Some((en.clone(), resolved, true)));
        }

        // Mixed concrete + generic owners without expected_ty: check exact concrete field match first, then generic
        if !fields.is_empty() {
            let mut inferred_fields = Vec::with_capacity(fields.len());
            for (fnm, fex) in fields {
                inferred_fields.push((
                    fnm.as_str(),
                    self.infer_concrete_expr_type(fex, var_env, None),
                ));
            }
            for (en, v_idx, _) in &concrete_owners {
                if let Some(vs) = self.concrete_enums.get(en.as_str()) {
                    let sv = &vs[*v_idx];
                    if sv.fields.len() == inferred_fields.len()
                        && inferred_fields.iter().all(|(fnm, ity)| {
                            sv.fields.iter().any(|(df, dt)| {
                                df == fnm && ity.as_deref() == Some(dt.as_str())
                            })
                        })
                    {
                        return Ok(Some((en.clone(), Vec::new(), false)));
                    }
                }
            }
            for (en, v_idx, _) in &generic_owners {
                if let Some(ge) = self.generic_enums.get(en.as_str()) {
                    let sv = &ge.variants[*v_idx];
                    let tp_set: HashSet<String> = ge.type_params.iter().cloned().collect();
                    let mut bindings = HashMap::new();
                    for (fnm, ity) in &inferred_fields {
                        if let (Some((_, decl_fty)), Some(it)) = (
                            sv.fields.iter().find(|(df, _)| df == fnm),
                            ity.as_deref(),
                        ) {
                            let _ = unify_types(decl_fty, it, &tp_set, &mut bindings);
                        }
                    }
                    if bindings.len() == ge.type_params.len() {
                        let resolved: Vec<String> = ge
                            .type_params
                            .iter()
                            .map(|tp| bindings[tp].clone())
                            .collect();
                        return Ok(Some((en.clone(), resolved, true)));
                    }
                }
            }
        }

        if let Some((en, _, _)) = concrete_owners.first() {
            return Ok(Some((en.clone(), Vec::new(), false)));
        }

        Err(arity_err(format!(
            "Ambiguous or under-constrained variant '{ctor}'; specify expected type or '{ctor}<...>'"
        )))
    }

    fn specialize_expr(
        &mut self,
        expr: &SurfaceExpr,
        var_env: &mut Vec<(String, Option<String>)>,
        expected_ty: Option<&str>,
        depth: usize,
    ) -> Result<SurfaceExpr, DiagnosticGraph> {
        match expr {
            SurfaceExpr::Var(name) => {
                let is_local = var_env.iter().any(|(n, _)| n == name);
                if !is_local && self.variant_owners.contains_key(name.as_str()) {
                    if let Some((enum_name, targs, is_gen)) =
                        self.resolve_enum_ctor(name, &[], &[], var_env, expected_ty)?
                    {
                        if is_gen {
                            let _ = self.ensure_enum_inst(&enum_name, &targs, depth + 1)?;
                            return Ok(SurfaceExpr::RecordConstruct {
                                ctor: mangle_inst_name(name, &targs),
                                type_args: Vec::new(),
                                fields: Vec::new(),
                            });
                        }
                    }
                }
                Ok(SurfaceExpr::Var(name.clone()))
            }
            SurfaceExpr::ConstU64(_)
            | SurfaceExpr::ConstI64(_)
            | SurfaceExpr::ConstF64(_)
            | SurfaceExpr::ConstBool(_)
            | SurfaceExpr::ConstUnit
            | SurfaceExpr::StringLit(_)
            | SurfaceExpr::Dup(_)
            | SurfaceExpr::Drop(_)
            | SurfaceExpr::DropReuse(_) => Ok(expr.clone()),

            SurfaceExpr::Let { name, val, body } => {
                let val_exp = self
                    .infer_concrete_expr_type(val, var_env, None)
                    .or_else(|| self.infer_binder_type_from_uses(name, body, var_env, expected_ty));
                let new_val = self.specialize_expr(val, var_env, val_exp.as_deref(), depth)?;
                let final_vty = val_exp
                    .or_else(|| self.infer_concrete_expr_type(&new_val, var_env, None));
                var_env.push((name.clone(), final_vty));
                let new_body = self.specialize_expr(body, var_env, expected_ty, depth);
                var_env.pop();
                Ok(SurfaceExpr::Let {
                    name: name.clone(),
                    val: Box::new(new_val),
                    body: Box::new(new_body?),
                })
            }
            SurfaceExpr::LetMut { name, val, body } => {
                let val_exp = self
                    .infer_concrete_expr_type(val, var_env, None)
                    .or_else(|| self.infer_binder_type_from_uses(name, body, var_env, expected_ty));
                let new_val = self.specialize_expr(val, var_env, val_exp.as_deref(), depth)?;
                let final_vty = val_exp
                    .or_else(|| self.infer_concrete_expr_type(&new_val, var_env, None));
                var_env.push((name.clone(), final_vty));
                let new_body = self.specialize_expr(body, var_env, expected_ty, depth);
                var_env.pop();
                Ok(SurfaceExpr::LetMut {
                    name: name.clone(),
                    val: Box::new(new_val),
                    body: Box::new(new_body?),
                })
            }
            SurfaceExpr::AssignMut { target, val, body } => {
                let target_ty = var_env
                    .iter()
                    .rev()
                    .find(|(n, _)| n == target)
                    .and_then(|(_, t)| t.clone());
                let new_val = self.specialize_expr(val, var_env, target_ty.as_deref(), depth)?;
                let new_body = self.specialize_expr(body, var_env, expected_ty, depth)?;
                Ok(SurfaceExpr::AssignMut {
                    target: target.clone(),
                    val: Box::new(new_val),
                    body: Box::new(new_body),
                })
            }
            SurfaceExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let branch_exp = expected_ty
                    .map(|s| s.to_string())
                    .or_else(|| self.infer_concrete_expr_type(then_branch, var_env, None))
                    .or_else(|| self.infer_concrete_expr_type(else_branch, var_env, None));
                let new_cond = self.specialize_expr(cond, var_env, Some("bool"), depth)?;
                let new_then =
                    self.specialize_expr(then_branch, var_env, branch_exp.as_deref(), depth)?;
                let new_else =
                    self.specialize_expr(else_branch, var_env, branch_exp.as_deref(), depth)?;
                Ok(SurfaceExpr::If {
                    cond: Box::new(new_cond),
                    then_branch: Box::new(new_then),
                    else_branch: Box::new(new_else),
                })
            }
            SurfaceExpr::Match { scrutinee, arms } => {
                let scrut_ty = self.infer_concrete_expr_type(scrutinee, var_env, None);
                let new_scrut =
                    self.specialize_expr(scrutinee, var_env, scrut_ty.as_deref(), depth)?;

                // Materialize generic scrutinee type if needed and determine specialized pattern rewrites
                let mut generic_enum_args: Option<(GenericEnumDef, Vec<String>)> = None;
                let mut generic_struct_inst: Option<(GenericStructDef, Vec<String>, String)> = None;

                if let Some(ref st) = scrut_ty {
                    let base_st = strip_region(st).0;
                    let (st_base, st_args) = split_generic_header(base_st);
                    if !st_args.is_empty() {
                        if let Some(ge) = self.generic_enums.get(st_base).cloned() {
                            let _ = self.ensure_enum_inst(st_base, &st_args, depth + 1)?;
                            generic_enum_args = Some((ge, st_args));
                        } else if let Some(gs) = self.generic_structs.get(st_base).cloned() {
                            let inst_name =
                                self.ensure_struct_inst(st_base, &st_args, depth + 1)?;
                            generic_struct_inst = Some((gs, st_args, inst_name));
                        }
                    }
                }

                let arm_exp = expected_ty.map(|s| s.to_string()).or_else(|| {
                    for arm in arms {
                        let prev = var_env.len();
                        self.bind_pattern_vars_unmangled(&arm.pattern, scrut_ty.as_deref(), var_env);
                        let t = self.infer_concrete_expr_type(&arm.body, var_env, None);
                        var_env.truncate(prev);
                        if t.is_some() {
                            return t;
                        }
                    }
                    None
                });

                let mut new_arms = Vec::with_capacity(arms.len());
                for arm in arms {
                    let prev = var_env.len();
                    self.bind_pattern_vars_unmangled(&arm.pattern, scrut_ty.as_deref(), var_env);
                    let new_pat = if let Some((ref ge, ref targs)) = generic_enum_args {
                        match &arm.pattern {
                            SurfacePattern::Record { ctor, fields }
                                if ge.variants.iter().any(|v| v.name == *ctor) =>
                            {
                                SurfacePattern::Record {
                                    ctor: mangle_inst_name(ctor, targs),
                                    fields: fields.clone(),
                                }
                            }
                            SurfacePattern::Var(v)
                                if ge.variants.iter().any(|sv| sv.name == *v && sv.fields.is_empty()) =>
                            {
                                SurfacePattern::Record {
                                    ctor: mangle_inst_name(v, targs),
                                    fields: Vec::new(),
                                }
                            }
                            other => other.clone(),
                        }
                    } else if let Some((ref gs, _, ref inst_name)) = generic_struct_inst {
                        match &arm.pattern {
                            SurfacePattern::Record { ctor, fields } if *ctor == gs.name => {
                                SurfacePattern::Record {
                                    ctor: inst_name.clone(),
                                    fields: fields.clone(),
                                }
                            }
                            other => other.clone(),
                        }
                    } else {
                        arm.pattern.clone()
                    };
                    let new_body =
                        self.specialize_expr(&arm.body, var_env, arm_exp.as_deref(), depth);
                    var_env.truncate(prev);
                    new_arms.push(SurfaceMatchArm {
                        pattern: new_pat,
                        body: new_body?,
                    });
                }

                Ok(SurfaceExpr::Match {
                    scrutinee: Box::new(new_scrut),
                    arms: new_arms,
                })
            }
            SurfaceExpr::Loop { init, cond, step } => {
                let mut new_init = Vec::with_capacity(init.len());
                let mut init_tys = Vec::with_capacity(init.len());
                for (v, ie) in init {
                    let ity = self.infer_concrete_expr_type(ie, var_env, None);
                    let nie = self.specialize_expr(ie, var_env, ity.as_deref(), depth)?;
                    new_init.push((v.clone(), nie));
                    init_tys.push((v.clone(), ity));
                }
                let prev = var_env.len();
                var_env.extend(init_tys);
                let new_cond = self.specialize_expr(cond, var_env, Some("bool"), depth);
                let new_step = self.specialize_expr(step, var_env, None, depth);
                var_env.truncate(prev);
                Ok(SurfaceExpr::Loop {
                    init: new_init,
                    cond: Box::new(new_cond?),
                    step: Box::new(new_step?),
                })
            }
            SurfaceExpr::Call {
                func,
                type_args,
                args,
            } => {
                let sub_targs: Vec<String> = type_args
                    .iter()
                    .map(|t| subst_type_vars_str(t, &self.active_tparam_subst))
                    .collect();

                // Builtin AXIOM v7.0 Vec<T>, Str, and WASI 0.2 Capability I/O intrinsics
                if let Some(spec) = crate::v70::lookup_v70_intrinsic(func) {
                    if args.len() != spec.arity {
                        return Err(arity_err(format!(
                            "Intrinsic '{}' expects {} argument(s), got {}",
                            spec.name,
                            spec.arity,
                            args.len()
                        )));
                    }
                    if !spec.accepts_type_arg && !sub_targs.is_empty() {
                        return Err(arity_err(format!(
                            "Intrinsic '{}' does not accept generic type arguments, got {}",
                            spec.name,
                            sub_targs.len()
                        )));
                    }
                    if spec.accepts_type_arg && sub_targs.len() > 1 {
                        return Err(arity_err(format!(
                            "Intrinsic '{}' accepts at most 1 type argument, got {}",
                            spec.name,
                            sub_targs.len()
                        )));
                    }

                    if spec.name == "vec_new" {
                        let raw_elem = if let Some(ta) = sub_targs.first() {
                            ta.clone()
                        } else if let Some(et) = expected_ty {
                            if let Some((_, elem)) = crate::v70::parse_vec_type(et) {
                                elem
                            } else {
                                return Err(arity_err(format!(
                                    "Cannot infer element type T for 'vec_new' from expected type '{et}'; write 'vec_new<T>(cap)'"
                                )));
                            }
                        } else {
                            return Err(arity_err(
                                "Cannot infer element type T for 'vec_new'; write 'vec_new<T>(cap)'",
                            ));
                        };
                        self.validate_type_well_formed(&format!("Vec<{raw_elem}>"), &HashSet::new())?;
                        let mat_elem = self.materialize_concrete_type(&raw_elem, depth + 1)?;
                        let cap_arg = self.specialize_expr(&args[0], var_env, Some("u64"), depth)?;
                        return Ok(SurfaceExpr::Call {
                            func: "vec_new".into(),
                            type_args: vec![mat_elem],
                            args: vec![cap_arg],
                        });
                    }

                    if matches!(spec.kind, crate::v70::V70IntrinsicKind::Vec) {
                        let raw_elem = if let Some(ta) = sub_targs.first() {
                            self.validate_type_well_formed(&format!("Vec<{ta}>"), &HashSet::new())?;
                            Some(ta.clone())
                        } else if let Some(a0) = args.first() {
                            self.infer_concrete_expr_type(a0, var_env, None)
                                .and_then(|st| crate::v70::parse_vec_type(&st).map(|(_, e)| e))
                        } else {
                            None
                        };
                        let mat_elem = if let Some(ref re) = raw_elem {
                            Some(self.materialize_concrete_type(re, depth + 1)?)
                        } else {
                            None
                        };
                        if spec.name == "vec_pop" {
                            if let (Some(re), true) =
                                (&raw_elem, self.generic_enums.contains_key("Option"))
                            {
                                let _ = self.ensure_enum_inst("Option", std::slice::from_ref(re), depth + 1)?;
                            }
                        }
                        let mut new_args = Vec::with_capacity(args.len());
                        for (i, a) in args.iter().enumerate() {
                            let a_exp = match (spec.name, i) {
                                ("vec_push", 1) | ("vec_set", 2) => raw_elem.as_deref(),
                                ("vec_get", 1) | ("vec_set", 1) | ("vec_reserve", 1) => Some("u64"),
                                _ => None,
                            };
                            new_args.push(self.specialize_expr(a, var_env, a_exp, depth)?);
                        }
                        let out_targs = if !sub_targs.is_empty() {
                            mat_elem.into_iter().collect()
                        } else {
                            Vec::new()
                        };
                        return Ok(SurfaceExpr::Call {
                            func: spec.name.to_string(),
                            type_args: out_targs,
                            args: new_args,
                        });
                    }

                    // Str & WASI 0.2 intrinsics: demand-materialize Option/Result if declared generically
                    match spec.ret_type_template {
                        "Option<u64>" if self.generic_enums.contains_key("Option") => {
                            let _ = self.ensure_enum_inst("Option", &["u64".into()], depth + 1)?;
                        }
                        "Result<Str, u64>" if self.generic_enums.contains_key("Result") => {
                            let _ = self.ensure_enum_inst(
                                "Result",
                                &["Str".into(), "u64".into()],
                                depth + 1,
                            )?;
                        }
                        "Result<u64, u64>" if self.generic_enums.contains_key("Result") => {
                            let _ = self.ensure_enum_inst(
                                "Result",
                                &["u64".into(), "u64".into()],
                                depth + 1,
                            )?;
                        }
                        _ => {}
                    }
                    let mut new_args = Vec::with_capacity(args.len());
                    for (i, a) in args.iter().enumerate() {
                        let a_exp = match (spec.name, i) {
                            ("str_byte_at", 1)
                            | ("str_slice", 1)
                            | ("str_slice", 2)
                            | ("str_from_u64", 0) => Some("u64"),
                            _ => None,
                        };
                        new_args.push(self.specialize_expr(a, var_env, a_exp, depth)?);
                    }
                    return Ok(SurfaceExpr::Call {
                        func: spec.name.to_string(),
                        type_args: Vec::new(),
                        args: new_args,
                    });
                }

                // Builtin polymorphic slice intrinsics (`slice_len`, `slice_get`, `slice_set`)
                if func == "slice_len" {
                    if sub_targs.len() > 1 {
                        return Err(arity_err("slice_len accepts at most 1 type argument"));
                    }
                    let mut new_args = Vec::with_capacity(args.len());
                    for a in args {
                        new_args.push(self.specialize_expr(a, var_env, None, depth)?);
                    }
                    return Ok(SurfaceExpr::Call {
                        func: "slice_len".into(),
                        type_args: Vec::new(),
                        args: new_args,
                    });
                }
                if func == "slice_get" || func == "slice_set" {
                    if sub_targs.len() > 1 {
                        return Err(arity_err(format!(
                            "{func} accepts at most 1 type argument, got {}",
                            sub_targs.len()
                        )));
                    }
                    let elem_ty = if let Some(ta) = sub_targs.first() {
                        self.validate_type_well_formed(ta, &HashSet::new())?;
                        Some(ta.clone())
                    } else if let Some(a0) = args.first() {
                        self.infer_concrete_expr_type(a0, var_env, None)
                            .and_then(|st| {
                                parse_slice_type(strip_region(&st).0).map(|(_, e)| e.to_string())
                            })
                    } else {
                        None
                    };

                    let target_func = match elem_ty.as_deref() {
                        Some(et @ ("u64" | "i64" | "f64" | "f32" | "u8")) => {
                            format!("{func}_{et}")
                        }
                        _ => func.clone(),
                    };

                    let mut new_args = Vec::with_capacity(args.len());
                    for (i, a) in args.iter().enumerate() {
                        let a_exp = if i == 1 {
                            Some("u64")
                        } else if i == 2 && func == "slice_set" {
                            elem_ty.as_deref()
                        } else {
                            None
                        };
                        new_args.push(self.specialize_expr(a, var_env, a_exp, depth)?);
                    }
                    return Ok(SurfaceExpr::Call {
                        func: target_func,
                        type_args: Vec::new(),
                        args: new_args,
                    });
                }

                if let Some(gf) = self.generic_funcs.get(func.as_str()).cloned() {
                    let resolved =
                        self.resolve_func_type_args(&gf, &sub_targs, args, var_env, expected_ty)?;
                    let inst_fn = self.ensure_func_inst(&gf.name, &resolved, depth + 1)?;
                    let map: HashMap<String, String> = gf
                        .type_params
                        .iter()
                        .cloned()
                        .zip(resolved)
                        .collect();
                    let mut new_args = Vec::with_capacity(args.len());
                    for (i, a) in args.iter().enumerate() {
                        let p_exp = gf
                            .params
                            .get(i)
                            .map(|p| subst_type_vars_str(&p.ty, &map));
                        new_args.push(self.specialize_expr(a, var_env, p_exp.as_deref(), depth)?);
                    }
                    return Ok(SurfaceExpr::Call {
                        func: inst_fn,
                        type_args: Vec::new(),
                        args: new_args,
                    });
                }

                if !sub_targs.is_empty() {
                    return Err(arity_err(format!(
                        "Function '{func}' is not generic, but {} type argument(s) were supplied",
                        sub_targs.len()
                    )));
                }

                let param_tys = self
                    .concrete_funcs
                    .get(func.as_str())
                    .map(|(ps, _)| ps.clone());
                let mut new_args = Vec::with_capacity(args.len());
                for (i, a) in args.iter().enumerate() {
                    let p_exp = param_tys.as_ref().and_then(|ps| ps.get(i)).map(String::as_str);
                    new_args.push(self.specialize_expr(a, var_env, p_exp, depth)?);
                }
                Ok(SurfaceExpr::Call {
                    func: func.clone(),
                    type_args: Vec::new(),
                    args: new_args,
                })
            }
            SurfaceExpr::RecordConstruct {
                ctor,
                type_args,
                fields,
            } => {
                let sub_targs: Vec<String> = type_args
                    .iter()
                    .map(|t| subst_type_vars_str(t, &self.active_tparam_subst))
                    .collect();
                if let Some(gs) = self.generic_structs.get(ctor.as_str()).cloned() {
                    let resolved = self.resolve_struct_type_args(
                        &gs,
                        &sub_targs,
                        fields,
                        var_env,
                        expected_ty,
                    )?;
                    let inst_ctor = self.ensure_struct_inst(&gs.name, &resolved, depth + 1)?;
                    let map: HashMap<String, String> = gs
                        .type_params
                        .iter()
                        .cloned()
                        .zip(resolved)
                        .collect();
                    let mut new_fields = Vec::with_capacity(fields.len());
                    for (fnm, fex) in fields {
                        let f_exp = gs
                            .fields
                            .iter()
                            .find(|(df, _)| df == fnm)
                            .map(|(_, dt)| subst_type_vars_str(dt, &map));
                        new_fields.push((
                            fnm.clone(),
                            self.specialize_expr(fex, var_env, f_exp.as_deref(), depth)?,
                        ));
                    }
                    return Ok(SurfaceExpr::RecordConstruct {
                        ctor: inst_ctor,
                        type_args: Vec::new(),
                        fields: new_fields,
                    });
                }

                if self.concrete_structs.contains_key(ctor.as_str()) {
                    if !sub_targs.is_empty() {
                        return Err(arity_err(format!(
                            "Struct '{ctor}' is not generic, but {} type argument(s) were supplied",
                            sub_targs.len()
                        )));
                    }
                    let cs_fields = self.concrete_structs.get(ctor.as_str()).cloned().unwrap();
                    let mut new_fields = Vec::with_capacity(fields.len());
                    for (fnm, fex) in fields {
                        let f_exp = cs_fields
                            .iter()
                            .find(|(df, _)| df == fnm)
                            .map(|(_, dt)| dt.as_str());
                        new_fields.push((
                            fnm.clone(),
                            self.specialize_expr(fex, var_env, f_exp, depth)?,
                        ));
                    }
                    return Ok(SurfaceExpr::RecordConstruct {
                        ctor: ctor.clone(),
                        type_args: Vec::new(),
                        fields: new_fields,
                    });
                }

                if let Some((enum_name, resolved_args, is_gen)) =
                    self.resolve_enum_ctor(ctor, &sub_targs, fields, var_env, expected_ty)?
                {
                    if is_gen {
                        let ge = self.generic_enums.get(&enum_name).cloned().unwrap();
                        let _ = self.ensure_enum_inst(&enum_name, &resolved_args, depth + 1)?;
                        let map: HashMap<String, String> = ge
                            .type_params
                            .iter()
                            .cloned()
                            .zip(resolved_args.iter().cloned())
                            .collect();
                        let sv = ge.variants.iter().find(|v| v.name == *ctor);
                        let mut new_fields = Vec::with_capacity(fields.len());
                        for (fnm, fex) in fields {
                            let f_exp = sv
                                .and_then(|v| v.fields.iter().find(|(df, _)| df == fnm))
                                .map(|(_, dt)| subst_type_vars_str(dt, &map));
                            new_fields.push((
                                fnm.clone(),
                                self.specialize_expr(fex, var_env, f_exp.as_deref(), depth)?,
                            ));
                        }
                        return Ok(SurfaceExpr::RecordConstruct {
                            ctor: mangle_inst_name(ctor, &resolved_args),
                            type_args: Vec::new(),
                            fields: new_fields,
                        });
                    } else {
                        let sv = self
                            .concrete_enums
                            .get(&enum_name)
                            .and_then(|vs| vs.iter().find(|v| v.name == *ctor))
                            .cloned();
                        let mut new_fields = Vec::with_capacity(fields.len());
                        for (fnm, fex) in fields {
                            let f_exp = sv
                                .as_ref()
                                .and_then(|v| v.fields.iter().find(|(df, _)| df == fnm))
                                .map(|(_, dt)| dt.as_str());
                            new_fields.push((
                                fnm.clone(),
                                self.specialize_expr(fex, var_env, f_exp, depth)?,
                            ));
                        }
                        return Ok(SurfaceExpr::RecordConstruct {
                            ctor: ctor.clone(),
                            type_args: Vec::new(),
                            fields: new_fields,
                        });
                    }
                }

                if !sub_targs.is_empty() {
                    return Err(arity_err(format!(
                        "Unknown generic constructor '{ctor}<{}>'",
                        sub_targs.join(", ")
                    )));
                }

                let mut new_fields = Vec::with_capacity(fields.len());
                for (fnm, fex) in fields {
                    new_fields.push((fnm.clone(), self.specialize_expr(fex, var_env, None, depth)?));
                }
                Ok(SurfaceExpr::RecordConstruct {
                    ctor: ctor.clone(),
                    type_args: Vec::new(),
                    fields: new_fields,
                })
            }
            SurfaceExpr::Binary { op, lhs, rhs } => {
                let (l_exp, r_exp) = if matches!(op.as_str(), "==" | "!=") {
                    let lt = self.infer_concrete_expr_type(lhs, var_env, None);
                    let rt = self.infer_concrete_expr_type(rhs, var_env, None);
                    (rt, lt)
                } else {
                    (None, None)
                };
                let nl = self.specialize_expr(lhs, var_env, l_exp.as_deref(), depth)?;
                let nr = self.specialize_expr(rhs, var_env, r_exp.as_deref(), depth)?;
                Ok(SurfaceExpr::Binary {
                    op: op.clone(),
                    lhs: Box::new(nl),
                    rhs: Box::new(nr),
                })
            }
            SurfaceExpr::Unary { op, expr: inner } => {
                let n_inner = self.specialize_expr(inner, var_env, expected_ty, depth)?;
                Ok(SurfaceExpr::Unary {
                    op: op.clone(),
                    expr: Box::new(n_inner),
                })
            }
            SurfaceExpr::Block(es) => {
                let len = es.len();
                let mut out = Vec::with_capacity(len);
                for (i, e) in es.iter().enumerate() {
                    let exp = if i + 1 == len { expected_ty } else { None };
                    out.push(self.specialize_expr(e, var_env, exp, depth)?);
                }
                Ok(SurfaceExpr::Block(out))
            }
            SurfaceExpr::Ret(inner) => {
                let ni = self.specialize_expr(inner, var_env, expected_ty, depth)?;
                Ok(SurfaceExpr::Ret(Box::new(ni)))
            }
            SurfaceExpr::FieldAccess { target, field } => {
                let nt = self.specialize_expr(target, var_env, None, depth)?;
                Ok(SurfaceExpr::FieldAccess {
                    target: Box::new(nt),
                    field: field.clone(),
                })
            }
            SurfaceExpr::DialectOp {
                dialect,
                op,
                args,
                attrs,
            } => {
                let mut na = Vec::with_capacity(args.len());
                for a in args {
                    na.push(self.specialize_expr(a, var_env, None, depth)?);
                }
                Ok(SurfaceExpr::DialectOp {
                    dialect: dialect.clone(),
                    op: op.clone(),
                    args: na,
                    attrs: attrs.clone(),
                })
            }
            SurfaceExpr::Reuse { token, ctor, args } => {
                let mut na = Vec::with_capacity(args.len());
                for a in args {
                    na.push(self.specialize_expr(a, var_env, None, depth)?);
                }
                Ok(SurfaceExpr::Reuse {
                    token: token.clone(),
                    ctor: ctor.clone(),
                    args: na,
                })
            }
            SurfaceExpr::RegionScope { region, body } => {
                let nb = self.specialize_expr(body, var_env, expected_ty, depth)?;
                Ok(SurfaceExpr::RegionScope {
                    region: region.clone(),
                    body: Box::new(nb),
                })
            }
            SurfaceExpr::RegionAlloc { region, ctor, args } => {
                let mut na = Vec::with_capacity(args.len());
                for a in args {
                    na.push(self.specialize_expr(a, var_env, None, depth)?);
                }
                Ok(SurfaceExpr::RegionAlloc {
                    region: region.clone(),
                    ctor: ctor.clone(),
                    args: na,
                })
            }
        }
    }

    fn specialize_concrete_decl_into(
        &mut self,
        d: &SurfaceDecl,
        out: &mut Vec<SurfaceDecl>,
    ) -> Result<(), DiagnosticGraph> {
        match d {
            SurfaceDecl::Use { module } => out.push(SurfaceDecl::Use {
                module: module.clone(),
            }),
            SurfaceDecl::EffectDef { name, ops } => out.push(SurfaceDecl::EffectDef {
                name: name.clone(),
                ops: ops.clone(),
            }),
            SurfaceDecl::TypeDef {
                name,
                type_params,
                fields,
            } => {
                if type_params.is_empty() {
                    let mut new_fields = Vec::with_capacity(fields.len());
                    for (fname, fty) in fields {
                        new_fields.push((fname.clone(), self.materialize_concrete_type(fty, 0)?));
                    }
                    out.push(SurfaceDecl::TypeDef {
                        name: name.clone(),
                        type_params: Vec::new(),
                        fields: new_fields,
                    });
                }
            }
            SurfaceDecl::EnumDef {
                name,
                type_params,
                variants,
            } => {
                if type_params.is_empty() {
                    let mut new_variants = Vec::with_capacity(variants.len());
                    for v in variants {
                        let mut v_fields = Vec::with_capacity(v.fields.len());
                        for (fname, fty) in &v.fields {
                            v_fields
                                .push((fname.clone(), self.materialize_concrete_type(fty, 0)?));
                        }
                        new_variants.push(SurfaceVariant {
                            name: v.name.clone(),
                            fields: v_fields,
                        });
                    }
                    out.push(SurfaceDecl::EnumDef {
                        name: name.clone(),
                        type_params: Vec::new(),
                        variants: new_variants,
                    });
                }
            }
            SurfaceDecl::Func(f) => {
                if f.type_params.is_empty() {
                    let sf = self.specialize_concrete_func(f)?;
                    out.push(SurfaceDecl::Func(sf));
                }
            }
            SurfaceDecl::MutualBlock(inner) => {
                let mut inner_out = Vec::new();
                for id in inner {
                    self.specialize_concrete_decl_into(id, &mut inner_out)?;
                }
                if !inner_out.is_empty() {
                    out.push(SurfaceDecl::MutualBlock(inner_out));
                }
            }
        }
        Ok(())
    }
}

fn unify_types(
    pattern_ty: &str,
    concrete_ty: &str,
    tparams: &HashSet<String>,
    bindings: &mut HashMap<String, String>,
) -> bool {
    let p = strip_region(pattern_ty).0;
    let c = strip_region(concrete_ty).0;

    if tparams.contains(p) {
        if let Some(existing) = bindings.get(p) {
            return existing == c;
        }
        bindings.insert(p.to_string(), c.to_string());
        return true;
    }

    if let (Some((p_mut, p_elem)), Some((c_mut, c_elem))) =
        (parse_slice_type(p), parse_slice_type(c))
    {
        if p_mut != c_mut {
            return false;
        }
        return unify_types(p_elem, c_elem, tparams, bindings);
    }

    if let (Some((p_elem, p_sz)), Some((c_elem, c_sz))) =
        (parse_fixed_array_type(p), parse_fixed_array_type(c))
    {
        if p_sz != c_sz {
            return false;
        }
        return unify_types(p_elem, c_elem, tparams, bindings);
    }

    let (p_base, p_args) = split_generic_header(p);
    let (c_base, c_args) = split_generic_header(c);
    if p_base != c_base || p_args.len() != c_args.len() {
        return false;
    }
    for (pa, ca) in p_args.iter().zip(c_args.iter()) {
        if !unify_types(pa, ca, tparams, bindings) {
            return false;
        }
    }
    true
}

/// Demand-driven parametric monomorphization pass (`v6.0`):
/// - Fast-path clones modules with zero generic parameters/arguments.
/// - Specializes generic `TypeDef`, `EnumDef`, and `Func` declarations reachable from concrete
///   declarations into canonical `__inst__`-mangled monomorphic declarations sorted in BLAKE3 CNF.
/// - Infers omitted `<...>` type arguments from call arguments, record fields, local downstream uses,
///   and expected return/branch/match types (including zero-field variants like `None`).
/// - Lowers polymorphic `slice_get` / `slice_set` calls onto typed `slice_get_<T>` / `slice_set_<T>`
///   intrinsics for `u64 | i64 | f64 | f32 | u8`.
/// - Enforces `MAX_MONOMORPH_DEPTH = 16` (`E0109_POLYMORPHIC_INSTANTIATION_CYCLE`) and strict arity
///   checking (`E0108_GENERIC_TYPE_ARITY_MISMATCH`).
pub fn monomorphize_surface_module(
    module: &SurfaceModule,
) -> Result<SurfaceModule, DiagnosticGraph> {
    if !module.decls.iter().any(decl_has_generics) {
        return Ok(module.clone());
    }

    let mut ctx = MonomorphCtx::new();
    for d in &module.decls {
        ctx.register_decl(d);
    }
    ctx.validate_all_declarations(&module.decls)?;

    let mut concrete_out = Vec::new();
    for d in &module.decls {
        ctx.specialize_concrete_decl_into(d, &mut concrete_out)?;
    }

    let mut all_decls = Vec::with_capacity(
        concrete_out.len()
            + ctx.instantiated_structs.len()
            + ctx.instantiated_enums.len()
            + ctx.instantiated_funcs.len(),
    );
    for (_, td) in ctx.instantiated_structs {
        all_decls.push(td);
    }
    for (_, ed) in ctx.instantiated_enums {
        all_decls.push(ed);
    }
    for (_, f) in ctx.instantiated_funcs {
        all_decls.push(SurfaceDecl::Func(f));
    }
    all_decls.extend(concrete_out);

    let sorted = sort_declarations_cnf(&all_decls);
    Ok(SurfaceModule {
        name: module.name.clone(),
        decls: sorted,
    })
}
