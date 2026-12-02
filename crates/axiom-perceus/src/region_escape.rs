#![forbid(unsafe_code)]

//! Milestone P2-M3a Pass 1: Scoped Linear Region Escape Analysis
//! Enforces rule T-Region-Scope and Theorem 1.3: r ∉ free_regions(τ) on scope exit.
//! Detects and rejects the 4 escape vectors:
//! 1. Scope tail return
//! 2. Function Ret
//! 3. Outer AssignMut to longer-lived bindings
//! 4. Heap constructor storage
//!
//! Respects the Scalar Immunity Principle: scalar fields/values have free_regions = ∅.

use crate::error::MemoryError;
use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ScopedRegionInstance {
    pub region: String,
    pub scope_id: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum MemoryOrigin {
    Scalar,
    Heap,
    ScopedRegion { region: String, scope_id: usize },
    Composite(BTreeSet<ScopedRegionInstance>),
    Unknown,
}

impl MemoryOrigin {
    pub fn free_regions(&self) -> BTreeSet<String> {
        match self {
            Self::Scalar | Self::Heap | Self::Unknown => BTreeSet::new(),
            Self::ScopedRegion { region, .. } => {
                let mut set = BTreeSet::new();
                set.insert(region.clone());
                set
            }
            Self::Composite(instances) => instances.iter().map(|i| i.region.clone()).collect(),
        }
    }

    pub fn free_instances(&self) -> BTreeSet<ScopedRegionInstance> {
        match self {
            Self::Scalar | Self::Heap | Self::Unknown => BTreeSet::new(),
            Self::ScopedRegion { region, scope_id } => {
                let mut set = BTreeSet::new();
                set.insert(ScopedRegionInstance {
                    region: region.clone(),
                    scope_id: *scope_id,
                });
                set
            }
            Self::Composite(instances) => instances.clone(),
        }
    }

    pub fn union(self, other: Self) -> Self {
        match (self, other) {
            (Self::Scalar, Self::Scalar) => Self::Scalar,
            (
                Self::ScopedRegion { region: r1, scope_id: s1 },
                Self::ScopedRegion { region: r2, scope_id: s2 },
            ) if r1 == r2 && s1 == s2 => Self::ScopedRegion { region: r1, scope_id: s1 },
            (o1, o2) => {
                let mut set = o1.free_instances();
                set.extend(o2.free_instances());
                if set.is_empty() {
                    Self::Scalar
                } else if set.len() == 1 {
                    let inst = set.into_iter().next().unwrap();
                    Self::ScopedRegion {
                        region: inst.region,
                        scope_id: inst.scope_id,
                    }
                } else {
                    Self::Composite(set)
                }
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct VarBinding {
    pub origin: MemoryOrigin,
    pub type_name: Option<String>,
    pub introduced_at_depth: usize,
    pub is_mutable: bool,
    pub active_scope_ids: BTreeSet<usize>,
}

#[derive(Debug, Clone)]
pub struct ActiveRegion {
    pub name: String,
    pub scope_id: usize,
    pub env_depth_at_entry: usize,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct RegionEscapeSummary {
    pub functions_checked: usize,
    pub regions_checked: usize,
    pub allocations_verified: usize,
}

#[derive(Debug, Clone)]
pub struct FuncSignature {
    pub params: Vec<String>,
    pub ret_type: String,
}

pub struct RegionEscapePass {
    type_fields: BTreeMap<String, BTreeMap<String, String>>,
    fn_sigs: BTreeMap<String, FuncSignature>,
    scope_counter: usize,
}

impl Default for RegionEscapePass {
    fn default() -> Self {
        Self::new()
    }
}

impl RegionEscapePass {
    pub fn new() -> Self {
        Self {
            type_fields: BTreeMap::new(),
            fn_sigs: BTreeMap::new(),
            scope_counter: 0,
        }
    }

    fn alloc_scope_id(&mut self) -> usize {
        self.scope_counter += 1;
        self.scope_counter
    }

    pub fn check_module(&mut self, module: &WireModule) -> Result<RegionEscapeSummary, MemoryError> {
        self.type_fields.clear();
        self.fn_sigs.clear();
        self.scope_counter = 0;

        for decl in &module.decls {
            if let WireDecl::TypeDef { name, fields } = decl {
                let map = fields.iter().cloned().collect();
                self.type_fields.insert(name.clone(), map);
            } else if let WireDecl::Func(func) = decl {
                self.fn_sigs.insert(
                    func.name.clone(),
                    FuncSignature {
                        params: func.params.clone(),
                        ret_type: func.ret_type.clone(),
                    },
                );
            }
        }

        let mut report = RegionEscapeSummary::default();
        for decl in &module.decls {
            if let WireDecl::Func(func) = decl {
                self.check_func(func, &mut report)?;
            }
        }

        Ok(report)
    }

    pub fn check_func(&mut self, func: &WireFunc, report: &mut RegionEscapeSummary) -> Result<(), MemoryError> {
        report.functions_checked += 1;
        let mut active_regions: Vec<ActiveRegion> = Vec::new();
        let mut env: Vec<VarBinding> = Vec::new();

        // Populate parameters in de Bruijn environment
        for (i, param_ty) in func.params.iter().enumerate() {
            let (origin, type_name) = if param_ty.contains('@') {
                let parts: Vec<&str> = param_ty.split('@').collect();
                if parts.len() == 2 {
                    let base_ty = axiom_codec::v70::strip_mut_and_region(parts[0]).to_string();
                    let reg_name = parts[1].trim().to_string();
                    if axiom_codec::v70::is_cap_type(&base_ty) {
                        (MemoryOrigin::Scalar, Some(base_ty))
                    } else {
                        (
                            MemoryOrigin::ScopedRegion {
                                region: reg_name,
                                scope_id: 0,
                            },
                            Some(base_ty),
                        )
                    }
                } else {
                    (
                        MemoryOrigin::Heap,
                        Some(axiom_codec::v70::strip_mut_and_region(param_ty).to_string()),
                    )
                }
            } else {
                let clean_ty = axiom_codec::v70::strip_mut_and_region(param_ty);
                if is_primitive_scalar_type(clean_ty)
                    || crate::exclusivity::is_slice_type(clean_ty)
                    || axiom_codec::v70::is_cap_type(clean_ty)
                {
                    (MemoryOrigin::Scalar, Some(clean_ty.to_string()))
                } else {
                    // Owned heap handles: TypeDef/EnumDef structs, Vec<T>, and Str
                    (MemoryOrigin::Heap, Some(clean_ty.to_string()))
                }
            };

            env.push(VarBinding {
                origin,
                type_name,
                introduced_at_depth: i,
                is_mutable: crate::exclusivity::is_param_mutable(param_ty),
                active_scope_ids: BTreeSet::new(),
            });
        }

        let res_origin = self.check_expr(
            &func.body,
            &mut env,
            &mut active_regions,
            report,
            &func.name,
            &func.ret_type,
        )?;

        // Top-level function return check
        for inst in res_origin.free_instances() {
            if active_regions.iter().any(|ar| ar.scope_id == inst.scope_id) {
                return Err(MemoryError::RegionEscape {
                    region: inst.region.clone(),
                    var: None,
                    location: "function_return".into(),
                    message: format!(
                        "Function '{}' returns value allocated in local scoped region '{}'",
                        func.name, inst.region
                    ),
                    actionable_guidance: Some(format!(
                        "Values in local scoped region '{}' are torn down on function exit and cannot be returned",
                        inst.region
                    )),
                });
            }
            let r = &inst.region;
            if !type_declares_region(&func.ret_type, r)
                && !func.ret_type.is_empty()
                && func.ret_type != "unit"
                && func.ret_type != "()"
            {
                // If return type does not declare region r, returning region value is an illegal escape
                return Err(MemoryError::RegionEscape {
                    region: r.clone(),
                    var: None,
                    location: "return_signature_mismatch".into(),
                    message: format!(
                        "Function '{}' returns value in region '{r}', but return type '{}' has no '@ {r}' tag",
                        func.name, func.ret_type
                    ),
                    actionable_guidance: Some(format!(
                        "Annotate return type with '@ {r}' if region '{r}' is caller-scoped"
                    )),
                });
            }
        }

        Ok(())
    }

    fn check_expr(
        &mut self,
        expr: &WireExpr,
        env: &mut Vec<VarBinding>,
        active_regions: &mut Vec<ActiveRegion>,
        report: &mut RegionEscapeSummary,
        func_name: &str,
        func_ret_type: &str,
    ) -> Result<MemoryOrigin, MemoryError> {
        match expr {
            WireExpr::ConstU64(_)
            | WireExpr::ConstI64(_)
            | WireExpr::ConstF64(_)
            | WireExpr::ConstBool(_)
            | WireExpr::ConstUnit => Ok(MemoryOrigin::Scalar),

            WireExpr::StringLit(_) => {
                if let Some(inner) = active_regions.last() {
                    report.allocations_verified += 1;
                    Ok(MemoryOrigin::ScopedRegion {
                        region: inner.name.clone(),
                        scope_id: inner.scope_id,
                    })
                } else {
                    Ok(MemoryOrigin::Heap)
                }
            }

            WireExpr::Var(idx) => {
                let n = env.len();
                if (*idx as usize) < n {
                    let binding = &env[n - 1 - (*idx as usize)];
                    Ok(binding.origin.clone())
                } else {
                    Ok(MemoryOrigin::Unknown)
                }
            }

            WireExpr::FreeVar(_) => Ok(MemoryOrigin::Unknown),

            WireExpr::RegionAlloc(region, ctor, args) => {
                report.allocations_verified += 1;
                let target_entry = active_regions
                    .iter()
                    .enumerate()
                    .rev()
                    .find(|(_, ar)| &ar.name == region);
                let (target_pos, target_scope_id) = match target_entry {
                    Some((pos, ar)) => (pos, ar.scope_id),
                    None => {
                        return Err(MemoryError::UndefinedRegion {
                            region: region.clone(),
                            message: format!(
                                "Allocation of '{ctor}' in region '{region}' occurs outside active 'reg {region} {{ ... }}' scope"
                            ),
                            actionable_guidance: Some(format!("Wrap allocation inside 'reg {region} {{ ... }}'")),
                        });
                    }
                };

                for arg in args {
                    let arg_origin = self.check_expr(arg, env, active_regions, report, func_name, func_ret_type)?;
                    for inst in arg_origin.free_instances() {
                        if inst.scope_id != target_scope_id {
                            let arg_pos = active_regions
                                .iter()
                                .position(|ar| ar.scope_id == inst.scope_id);
                            match arg_pos {
                                Some(ae) if ae > target_pos => {
                                    return Err(MemoryError::RegionEscape {
                                        region: inst.region.clone(),
                                        var: None,
                                        location: "region_constructor_storage".into(),
                                        message: format!(
                                            "Cannot store value from inner region '{}' (scope #{}) into outer region '{}' (scope #{}) constructor '{ctor}'",
                                            inst.region, inst.scope_id, region, target_scope_id
                                        ),
                                        actionable_guidance: Some(format!(
                                            "Values allocated in inner region '{}' cannot outlive '{}'",
                                            inst.region, inst.region
                                        )),
                                    });
                                }
                                None if inst.scope_id != 0 => {
                                    return Err(MemoryError::RegionEscape {
                                        region: inst.region.clone(),
                                        var: None,
                                        location: "region_constructor_storage".into(),
                                        message: format!(
                                            "Cannot store value from deallocated region '{}' into constructor '{ctor}'",
                                            inst.region
                                        ),
                                        actionable_guidance: Some(format!(
                                            "Values allocated in region '{}' cannot outlive '{}'",
                                            inst.region, inst.region
                                        )),
                                    });
                                }
                                _ => {}
                            }
                        }
                    }
                }

                Ok(MemoryOrigin::ScopedRegion {
                    region: region.clone(),
                    scope_id: target_scope_id,
                })
            }

            WireExpr::RegionScope(region, body) => {
                report.regions_checked += 1;
                let scope_id = self.alloc_scope_id();
                active_regions.push(ActiveRegion {
                    name: region.clone(),
                    scope_id,
                    env_depth_at_entry: env.len(),
                });

                let body_res = self.check_expr(body, env, active_regions, report, func_name, func_ret_type)?;

                if body_res.free_instances().iter().any(|inst| inst.scope_id == scope_id) {
                    return Err(MemoryError::RegionEscape {
                        region: region.clone(),
                        var: None,
                        location: "scope_exit".into(),
                        message: format!(
                            "Value allocated in region '{region}' escapes the boundary of 'reg {region} {{ ... }}'"
                        ),
                        actionable_guidance: Some(format!(
                            "Extract scalar primitive fields or allocate in outer heap/region to survive 'reg {region}' exit"
                        )),
                    });
                }

                active_regions.pop();
                Ok(body_res)
            }

            WireExpr::Let(val, body) => {
                let val_origin = self.check_expr(val, env, active_regions, report, func_name, func_ret_type)?;
                let active_scope_ids: BTreeSet<usize> =
                    active_regions.iter().map(|ar| ar.scope_id).collect();
                let type_name = self.infer_expr_type(val, env);
                env.push(VarBinding {
                    origin: val_origin,
                    type_name,
                    introduced_at_depth: env.len(),
                    is_mutable: false,
                    active_scope_ids,
                });
                let body_res = self.check_expr(body, env, active_regions, report, func_name, func_ret_type)?;
                env.pop();
                Ok(body_res)
            }

            WireExpr::LetMut(val, body) => {
                let val_origin = self.check_expr(val, env, active_regions, report, func_name, func_ret_type)?;
                let active_scope_ids: BTreeSet<usize> =
                    active_regions.iter().map(|ar| ar.scope_id).collect();
                let type_name = self.infer_expr_type(val, env);
                env.push(VarBinding {
                    origin: val_origin,
                    type_name,
                    introduced_at_depth: env.len(),
                    is_mutable: true,
                    active_scope_ids,
                });
                let body_res = self.check_expr(body, env, active_regions, report, func_name, func_ret_type)?;
                env.pop();
                Ok(body_res)
            }

            WireExpr::AssignMut(idx, val, body) => {
                let val_origin = self.check_expr(val, env, active_regions, report, func_name, func_ret_type)?;
                let n = env.len();
                if (*idx as usize) < n {
                    let target_idx = n - 1 - (*idx as usize);
                    let target_enclosing = env[target_idx].active_scope_ids.clone();
                    for inst in val_origin.free_instances() {
                        if inst.scope_id != 0 && !target_enclosing.contains(&inst.scope_id) {
                            return Err(MemoryError::RegionEscape {
                                region: inst.region.clone(),
                                var: Some(format!("var_{idx}")),
                                location: "assign_mut".into(),
                                message: format!(
                                    "Cannot assign value allocated in scoped region '{}' (scope #{}) to outer mutable variable declared outside region scope",
                                    inst.region, inst.scope_id
                                ),
                                actionable_guidance: Some(format!(
                                    "Outer mutable variable survives after region '{}' is reclaimed; storing region reference would create dangling pointer",
                                    inst.region
                                )),
                            });
                        }
                    }
                    env[target_idx].origin = val_origin;
                }
                self.check_expr(body, env, active_regions, report, func_name, func_ret_type)
            }

            WireExpr::Ret(val) => {
                let ret_origin = self.check_expr(val, env, active_regions, report, func_name, func_ret_type)?;
                for inst in ret_origin.free_instances() {
                    if active_regions.iter().any(|ar| ar.scope_id == inst.scope_id) {
                        return Err(MemoryError::RegionEscape {
                            region: inst.region.clone(),
                            var: None,
                            location: "ret_statement".into(),
                            message: format!(
                                "Explicit return of value allocated in local scoped region '{}' in '{func_name}'",
                                inst.region
                            ),
                            actionable_guidance: Some(format!(
                                "Values allocated in local region '{}' are destroyed when '{func_name}' returns",
                                inst.region
                            )),
                        });
                    }
                    let r = &inst.region;
                    if !type_declares_region(func_ret_type, r)
                        && !func_ret_type.is_empty()
                        && func_ret_type != "unit"
                        && func_ret_type != "()"
                    {
                        return Err(MemoryError::RegionEscape {
                            region: r.clone(),
                            var: None,
                            location: "return_signature_mismatch".into(),
                            message: format!(
                                "Function '{func_name}' explicitly returns value in region '{r}', but return type '{func_ret_type}' has no '@ {r}' tag"
                            ),
                            actionable_guidance: Some(format!(
                                "Annotate return type with '@ {r}' if region '{r}' is caller-scoped"
                            )),
                        });
                    }
                }
                Ok(ret_origin)
            }

            WireExpr::Gamma(cond, then_b, else_b) => {
                self.check_expr(cond, env, active_regions, report, func_name, func_ret_type)?;
                let then_origin = self.check_expr(then_b, env, active_regions, report, func_name, func_ret_type)?;
                let else_origin = self.check_expr(else_b, env, active_regions, report, func_name, func_ret_type)?;
                Ok(then_origin.union(else_origin))
            }

            WireExpr::Block(exprs) => {
                if exprs.is_empty() {
                    return Ok(MemoryOrigin::Scalar);
                }
                let mut last = MemoryOrigin::Scalar;
                for e in exprs {
                    last = self.check_expr(e, env, active_regions, report, func_name, func_ret_type)?;
                }
                Ok(last)
            }

            WireExpr::FieldAccess(target, field_name) => {
                let target_origin = self.check_expr(target, env, active_regions, report, func_name, func_ret_type)?;

                // Scalar Immunity Principle:
                // If the field is known to be a scalar, accessing it yields Scalar (free_instances = ∅)
                if self.is_field_scalar(target, field_name, env) {
                    Ok(MemoryOrigin::Scalar)
                } else {
                    Ok(target_origin)
                }
            }

            WireExpr::DialectOp {
                dialect, op, args, ..
            } => {
                if dialect == "core" && op == "theta" && args.len() >= 2 {
                    let k = args.len() - 2;
                    let active_scope_ids: BTreeSet<usize> =
                        active_regions.iter().map(|ar| ar.scope_id).collect();
                    let mut init_entries = Vec::with_capacity(k);
                    for init_e in &args[..k] {
                        let orig = self.check_expr(
                            init_e,
                            env,
                            active_regions,
                            report,
                            func_name,
                            func_ret_type,
                        )?;
                        let ty = self.infer_expr_type(init_e, env);
                        init_entries.push((orig, ty));
                    }
                    let mut exit_origin = init_entries
                        .last()
                        .map(|(o, _)| o.clone())
                        .unwrap_or(MemoryOrigin::Scalar);
                    for (orig, ty) in init_entries {
                        let depth = env.len();
                        env.push(VarBinding {
                            origin: orig,
                            type_name: ty,
                            introduced_at_depth: depth,
                            is_mutable: true,
                            active_scope_ids: active_scope_ids.clone(),
                        });
                    }
                    let cond_res = self.check_expr(
                        &args[k],
                        env,
                        active_regions,
                        report,
                        func_name,
                        func_ret_type,
                    );
                    let step_res = self.check_expr(
                        &args[k + 1],
                        env,
                        active_regions,
                        report,
                        func_name,
                        func_ret_type,
                    );
                    for _ in 0..k {
                        env.pop();
                    }
                    cond_res?;
                    let step_orig = step_res?;
                    exit_origin = exit_origin.union(step_orig);
                    return Ok(exit_origin);
                }
                if dialect == "core" && op == "tuple" {
                    let mut last = MemoryOrigin::Scalar;
                    for arg in args {
                        last = self.check_expr(
                            arg,
                            env,
                            active_regions,
                            report,
                            func_name,
                            func_ret_type,
                        )?;
                    }
                    return Ok(last);
                }
                // Vector 4: Heap constructor storage check (blocks BOTH local scope_id >= 1 and caller scope_id == 0)
                let is_heap_ctor = op.starts_with("ctor_");
                for arg in args {
                    let arg_origin = self.check_expr(arg, env, active_regions, report, func_name, func_ret_type)?;
                    if is_heap_ctor {
                        if let Some(inst) = arg_origin.free_instances().into_iter().next() {
                            return Err(MemoryError::RegionEscape {
                                region: inst.region.clone(),
                                var: None,
                                location: "heap_constructor_storage".into(),
                                message: format!(
                                    "Cannot store value allocated in scoped region '{}' into heap constructor '{op}'",
                                    inst.region
                                ),
                                actionable_guidance: Some(format!(
                                    "Heap data structures outlive region '{}'. Allocate field in heap or allocate container in region '{}'",
                                    inst.region, inst.region
                                )),
                            });
                        }
                    }
                }
                if is_heap_ctor {
                    Ok(MemoryOrigin::Heap)
                } else {
                    Ok(MemoryOrigin::Scalar)
                }
            }

            WireExpr::Reuse(_, ctor, args) => {
                // Reuse acts as a constructor on the heap (blocks ANY scoped region origin, including scope_id == 0)
                for arg in args {
                    let arg_origin = self.check_expr(arg, env, active_regions, report, func_name, func_ret_type)?;
                    if let Some(inst) = arg_origin.free_instances().into_iter().next() {
                        return Err(MemoryError::RegionEscape {
                            region: inst.region.clone(),
                            var: None,
                            location: "heap_constructor_storage".into(),
                            message: format!(
                                "Cannot store value allocated in scoped region '{}' into reused constructor '{ctor}'",
                                inst.region
                            ),
                            actionable_guidance: Some(format!(
                                "Reused cell outlives region '{}'",
                                inst.region
                            )),
                        });
                    }
                }
                Ok(MemoryOrigin::Heap)
            }

            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                self.check_expr(l, env, active_regions, report, func_name, func_ret_type)?;
                self.check_expr(r, env, active_regions, report, func_name, func_ret_type)?;
                Ok(MemoryOrigin::Scalar)
            }

            WireExpr::Unary(_, inner) => {
                self.check_expr(inner, env, active_regions, report, func_name, func_ret_type)?;
                Ok(MemoryOrigin::Scalar)
            }

            WireExpr::Call(callee, args) => {
                let is_heap_ctor =
                    !self.fn_sigs.contains_key(callee) && self.type_fields.contains_key(callee);
                let mut combined_origin = MemoryOrigin::Scalar;
                let mut has_region_args = false;
                let mut arg_origins = Vec::with_capacity(args.len());

                for arg in args {
                    let arg_origin = self.check_expr(arg, env, active_regions, report, func_name, func_ret_type)?;
                    if is_heap_ctor {
                        if let Some(inst) = arg_origin.free_instances().into_iter().next() {
                            return Err(MemoryError::RegionEscape {
                                region: inst.region.clone(),
                                var: None,
                                location: "heap_constructor_storage".into(),
                                message: format!(
                                    "Cannot store value allocated in scoped region '{}' into heap constructor '{callee}'",
                                    inst.region
                                ),
                                actionable_guidance: Some(format!(
                                    "Heap data structures outlive region '{}'",
                                    inst.region
                                )),
                            });
                        }
                    }
                    if !arg_origin.free_instances().is_empty() {
                        has_region_args = true;
                        combined_origin = combined_origin.union(arg_origin.clone());
                    }
                    arg_origins.push(arg_origin);
                }

                if is_heap_ctor {
                    return Ok(MemoryOrigin::Heap);
                }

                // AXIOM v7.0 Vec<T>, Str, and WASI 0.2 Capability I/O intrinsics
                if let Some(spec) = axiom_codec::v70::lookup_v70_intrinsic(callee) {
                    // Reject storing region-scoped elements into heap or outer-region Vec<T>
                    if (spec.name == "vec_push" && arg_origins.len() >= 2)
                        || (spec.name == "vec_set" && arg_origins.len() >= 3)
                    {
                        let elem_idx = if spec.name == "vec_push" { 1 } else { 2 };
                        let vec_origin = &arg_origins[0];
                        let elem_origin = &arg_origins[elem_idx];
                        let vec_instances = vec_origin.free_instances();
                        for inst in elem_origin.free_instances() {
                            if vec_instances.is_empty() {
                                return Err(MemoryError::RegionEscape {
                                    region: inst.region.clone(),
                                    var: None,
                                    location: "heap_vec_storage".into(),
                                    message: format!(
                                        "Cannot store value allocated in scoped region '{}' into heap Vec via '{callee}'",
                                        inst.region
                                    ),
                                    actionable_guidance: Some(format!(
                                        "Heap Vec<T> outlives region '{}'; allocate element on heap or keep Vec inside region '{}'",
                                        inst.region, inst.region
                                    )),
                                });
                            }
                            if !vec_instances.contains(&inst) {
                                let elem_pos = active_regions
                                    .iter()
                                    .position(|ar| ar.scope_id == inst.scope_id);
                                let outer_vec_conflict = vec_instances.iter().any(|vi| {
                                    let vec_pos = active_regions
                                        .iter()
                                        .position(|ar| ar.scope_id == vi.scope_id);
                                    match (elem_pos, vec_pos) {
                                        (Some(ep), Some(vp)) => ep > vp,
                                        (Some(_), None) if vi.scope_id == 0 => true,
                                        (None, _) if inst.scope_id != 0 => true,
                                        _ => false,
                                    }
                                });
                                if outer_vec_conflict {
                                    return Err(MemoryError::RegionEscape {
                                        region: inst.region.clone(),
                                        var: None,
                                        location: "region_vec_storage".into(),
                                        message: format!(
                                            "Cannot store value from inner region '{}' into outer-lived Vec via '{callee}'",
                                            inst.region
                                        ),
                                        actionable_guidance: Some(format!(
                                            "Element in inner region '{}' cannot outlive its region scope",
                                            inst.region
                                        )),
                                    });
                                }
                            }
                        }
                    }

                    return match spec.name {
                        "vec_len"
                        | "vec_cap"
                        | "vec_push"
                        | "vec_set"
                        | "vec_clear"
                        | "vec_reserve"
                        | "str_len"
                        | "str_byte_at"
                        | "str_eq"
                        | "str_starts_with"
                        | "str_find"
                        | "str_parse_u64"
                        | "fs_write_str"
                        | "io_print"
                        | "clock_now_ms" => Ok(MemoryOrigin::Scalar),
                        "vec_as_slice" => Ok(arg_origins
                            .into_iter()
                            .next()
                            .unwrap_or(MemoryOrigin::Scalar)),
                        "vec_get" | "vec_pop" => {
                            let vec_elem = args
                                .first()
                                .and_then(|a0| self.infer_expr_type(a0, env))
                                .and_then(|ty| axiom_codec::v70::parse_vec_type(&ty).map(|(_, e)| e));
                            if vec_elem
                                .as_deref()
                                .is_some_and(is_primitive_scalar_type)
                            {
                                Ok(MemoryOrigin::Scalar)
                            } else {
                                Ok(arg_origins
                                    .into_iter()
                                    .next()
                                    .unwrap_or(MemoryOrigin::Heap))
                            }
                        }
                        "vec_new"
                        | "str_from_utf8"
                        | "str_concat"
                        | "str_slice"
                        | "str_from_u64"
                        | "fs_read_str"
                        | "http_get"
                        | "http_post"
                        | "io_read_line" => {
                            if let Some(inner) = active_regions.last() {
                                report.allocations_verified += 1;
                                Ok(MemoryOrigin::ScopedRegion {
                                    region: inner.name.clone(),
                                    scope_id: inner.scope_id,
                                })
                            } else {
                                Ok(MemoryOrigin::Heap)
                            }
                        }
                        _ => Ok(MemoryOrigin::Heap),
                    };
                }

                // Scalar Immunity: If callee returns a primitive scalar, return is Scalar
                if crate::exclusivity::builtin_slice_intrinsic_ret_type(callee).is_some() {
                    return Ok(MemoryOrigin::Scalar);
                }
                if let Some(sig) = self.fn_sigs.get(callee) {
                    if is_primitive_scalar_type(&sig.ret_type) {
                        return Ok(MemoryOrigin::Scalar);
                    }
                }

                if has_region_args {
                    Ok(combined_origin)
                } else {
                    Ok(MemoryOrigin::Unknown)
                }
            }

            WireExpr::Dup(_) | WireExpr::Drop(_) | WireExpr::DropReuse(_) => Ok(MemoryOrigin::Scalar),
        }
    }

    pub fn infer_expr_type(&self, expr: &WireExpr, env: &[VarBinding]) -> Option<String> {
        match expr {
            WireExpr::ConstU64(_) => Some("u64".into()),
            WireExpr::ConstI64(_) => Some("i64".into()),
            WireExpr::ConstF64(_) => Some("f64".into()),
            WireExpr::ConstBool(_) => Some("bool".into()),
            WireExpr::ConstUnit => Some("unit".into()),
            WireExpr::StringLit(_) => Some("String".into()),
            WireExpr::Var(idx) => {
                let n = env.len();
                if (*idx as usize) < n {
                    env[n - 1 - (*idx as usize)].type_name.clone()
                } else {
                    None
                }
            }
            WireExpr::RegionAlloc(_, ctor, _) => Some(ctor.clone()),
            WireExpr::DialectOp { dialect, op, args, .. } => {
                if dialect == "core" && op == "theta" && args.len() >= 3 {
                    let k = args.len() - 2;
                    return self.infer_expr_type(&args[k - 1], env);
                }
                if op.starts_with("ctor_") {
                    return Some(op.trim_start_matches("ctor_").to_string());
                }
                None
            }
            WireExpr::Reuse(_, ctor, _) => Some(ctor.clone()),
            WireExpr::FieldAccess(target, field_name) => {
                let target_ty = self.infer_expr_type(target, env)?;
                self.lookup_field_type(&target_ty, field_name)
            }
            WireExpr::Call(callee, args) => {
                if axiom_codec::v70::is_v70_intrinsic(callee) {
                    let vec_elem = if axiom_codec::v70::is_vec_intrinsic(callee) {
                        axiom_codec::wire::ast::split_generic_header(callee)
                            .1
                            .into_iter()
                            .next()
                            .or_else(|| {
                                args.first()
                                    .and_then(|a0| self.infer_expr_type(a0, env))
                                    .and_then(|ty| {
                                        axiom_codec::v70::parse_vec_type(&ty).map(|(_, e)| e)
                                    })
                            })
                    } else {
                        None
                    };
                    if let Some(ret) =
                        axiom_codec::v70::resolve_v70_intrinsic_ret_type(callee, vec_elem.as_deref())
                    {
                        return Some(ret);
                    }
                }
                self.fn_sigs
                    .get(callee)
                    .map(|s| s.ret_type.clone())
                    .or_else(|| {
                        crate::exclusivity::builtin_slice_intrinsic_ret_type(callee)
                            .map(|s| s.to_string())
                    })
                    .or_else(|| {
                        if self.type_fields.contains_key(callee) {
                            Some(callee.clone())
                        } else {
                            None
                        }
                    })
            }
            WireExpr::Add(..) | WireExpr::Sub(..) | WireExpr::Mul(..) => Some("i64".into()),
            WireExpr::Le(..) | WireExpr::Eq(..) => Some("bool".into()),
            _ => None,
        }
    }

    fn lookup_field_type(&self, target_ty: &str, field_name: &str) -> Option<String> {
        let clean = axiom_codec::v70::strip_mut_and_region(target_ty);
        if let Some(fields) = self.type_fields.get(clean) {
            return fields.get(field_name).cloned();
        }
        let (base, targs) = axiom_codec::wire::ast::split_generic_header(clean);
        if !targs.is_empty() {
            for (decl_name, fields) in &self.type_fields {
                let (dbase, dparams) = axiom_codec::wire::ast::split_generic_header(decl_name);
                if dbase == base && dparams.len() == targs.len() {
                    if let Some(raw_fty) = fields.get(field_name) {
                        let mut out = raw_fty.clone();
                        for (tp, ta) in dparams.iter().zip(targs.iter()) {
                            if out.trim() == tp {
                                out = ta.clone();
                            }
                        }
                        return Some(out);
                    }
                }
            }
        }
        None
    }

    pub fn is_field_scalar(&self, target: &WireExpr, field_name: &str, env: &[VarBinding]) -> bool {
        if field_name == "__axiom_enum_tag" {
            return true;
        }
        if let Some(target_ty) = self.infer_expr_type(target, env) {
            if let Some(f_ty) = self.lookup_field_type(&target_ty, field_name) {
                let clean = axiom_codec::v70::strip_mut_and_region(&f_ty);
                if axiom_codec::v70::is_owned_collection_type(clean) {
                    return false;
                }
                return is_primitive_scalar_type(clean);
            }
        }
        false
    }
}

pub fn check_region_escape(module: &WireModule) -> Result<RegionEscapeSummary, MemoryError> {
    let mut pass = RegionEscapePass::new();
    pass.check_module(module)
}

pub fn type_declares_region(ty: &str, target_region: &str) -> bool {
    let mut rest = ty;
    while let Some(at_pos) = rest.find('@') {
        let after_at = &rest[at_pos + 1..];
        let trimmed = after_at.trim_start();
        let ident_len = trimmed
            .bytes()
            .take_while(|b| b.is_ascii_alphanumeric() || *b == b'_')
            .count();
        if ident_len > 0 && &trimmed[..ident_len] == target_region {
            return true;
        }
        rest = after_at;
    }
    false
}

pub fn is_primitive_scalar_type(ty: &str) -> bool {
    matches!(
        ty,
        "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64" | "f32" | "f64" | "bool" | "unit" | "()"
    )
}

