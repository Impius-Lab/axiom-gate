#![forbid(unsafe_code)]

//! Milestone P2-M3a Pass 2: Lean 4 @borrow Parameter Inference
//! Interprocedural greatest fixed-point escape analysis over monotonic lattice:
//! Borrow (⊤, true) > Owned (⊥, false).
//! Eliminates reference counting (dup/drop) overhead for read-only inductive traversals.
//! Correctly handles direct recursion (tree_sum) and mutual recursion.
//! Populates `WireFunc.param_borrows: Vec<bool>`.

use crate::error::MemoryError;
use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallArgSite {
    pub callee: String,
    pub callee_param_index: usize,
}

#[derive(Debug, Clone)]
pub struct BorrowVarBinding {
    pub origin_params: BTreeSet<usize>,
    pub type_name: Option<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ParamEscapeSummary {
    pub function_name: String,
    pub param_index: usize,
    pub escapes_via_return: bool,
    pub escapes_via_store: bool,
    pub consumed_by_drop_reuse: bool,
    pub passed_to_callees: Vec<CallArgSite>,
}

#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct BorrowSummary {
    pub total_functions: usize,
    pub total_params: usize,
    pub total_borrows_inferred: usize,
    pub per_function_borrows: BTreeMap<String, Vec<bool>>,
}

pub struct BorrowInference {
    type_fields: BTreeMap<String, BTreeMap<String, String>>,
    fn_sigs: BTreeMap<String, String>,
}

impl Default for BorrowInference {
    fn default() -> Self {
        Self::new()
    }
}

impl BorrowInference {
    pub fn new() -> Self {
        Self {
            type_fields: BTreeMap::new(),
            fn_sigs: BTreeMap::new(),
        }
    }

    fn infer_expr_type(&self, expr: &WireExpr, env: &[BorrowVarBinding]) -> Option<String> {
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
                if field_name == "__axiom_enum_tag" {
                    return Some("u64".into());
                }
                let target_ty = self.infer_expr_type(target, env)?;
                self.lookup_field_type(&target_ty, field_name)
            }
            WireExpr::Call(callee, args) => {
                if let Some(spec) = axiom_codec::v70::lookup_v70_intrinsic(callee) {
                    let vec_elem = if spec.kind == axiom_codec::v70::V70IntrinsicKind::Vec {
                        let (_, targs) = axiom_codec::wire::ast::split_generic_header(callee);
                        targs.into_iter().next().or_else(|| {
                            args.first()
                                .and_then(|a0| self.infer_expr_type(a0, env))
                                .and_then(|ty| axiom_codec::v70::parse_vec_type(&ty).map(|(_, e)| e))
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
                    .cloned()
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
            WireExpr::Block(exprs) => exprs.last().and_then(|e| self.infer_expr_type(e, env)),
            WireExpr::Gamma(_, then_b, _) => self.infer_expr_type(then_b, env),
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

    fn is_field_scalar(&self, target: &WireExpr, field_name: &str, env: &[BorrowVarBinding]) -> bool {
        if field_name == "__axiom_enum_tag" {
            return true;
        }
        if let Some(target_ty) = self.infer_expr_type(target, env) {
            if let Some(f_ty) = self.lookup_field_type(&target_ty, field_name) {
                let clean = axiom_codec::v70::strip_mut_and_region(&f_ty);
                if axiom_codec::v70::is_owned_collection_type(clean) {
                    return false;
                }
                return crate::region_escape::is_primitive_scalar_type(clean)
                    || axiom_codec::v70::is_cap_type(clean);
            }
        }
        false
    }

    /// Runs interprocedural borrow inference over a WireModule and updates `WireFunc.param_borrows`
    pub fn infer_module(&mut self, module: &mut WireModule) -> Result<BorrowSummary, MemoryError> {
        self.type_fields.clear();
        self.fn_sigs.clear();
        for decl in &module.decls {
            if let WireDecl::TypeDef { name, fields } = decl {
                let map = fields.iter().cloned().collect();
                self.type_fields.insert(name.clone(), map);
            }
            if let WireDecl::Func(func) = decl {
                self.fn_sigs.insert(func.name.clone(), func.ret_type.clone());
            }
        }

        let mut summaries: BTreeMap<String, Vec<ParamEscapeSummary>> = BTreeMap::new();

        // Pass A: Intra-procedural summary collection
        for decl in &module.decls {
            if let WireDecl::Func(func) = decl {
                let func_summaries = self.analyze_func_escapes(func);
                summaries.insert(func.name.clone(), func_summaries);
            }
        }

        // Pass B: Greatest fixed-point resolution
        let mut borrow_map: BTreeMap<String, Vec<bool>> = BTreeMap::new();

        // Optimistically initialize all candidate parameters to true (borrowed)
        for decl in &module.decls {
            if let WireDecl::Func(func) = decl {
                let param_count = func.params.len();
                let initial: Vec<bool> = (0..param_count)
                    .map(|i| {
                        let summary = &summaries[&func.name][i];
                        // Mutable slice descriptors (`&mut [T]`) and exclusive mutable parameters
                        // (`mut Vec<T>`) carry `param_borrows = false` to preserve canonical
                        // Surface<->Wire bijection while FBIP treats them as non-consuming
                        // in-place handles (`0` dup/drop).
                        if crate::exclusivity::is_mut_slice_type(&func.params[i])
                            || axiom_codec::v70::has_mut_qualifier(&func.params[i])
                        {
                            return false;
                        }
                        // Immediate disqualification if intra-procedural escape detected
                        !(summary.escapes_via_return
                            || summary.escapes_via_store
                            || summary.consumed_by_drop_reuse)
                    })
                    .collect();
                borrow_map.insert(func.name.clone(), initial);
            }
        }

        // Fixed-point iteration across call dependencies
        let mut changed = true;
        while changed {
            changed = false;
            for (caller_name, param_summaries) in &summaries {
                for summary in param_summaries {
                    let p_idx = summary.param_index;
                    if !borrow_map[caller_name][p_idx] {
                        continue; // Already owned
                    }

                    // Check if passed to any owned callee parameter
                    for call_site in &summary.passed_to_callees {
                        let callee_borrow = borrow_map
                            .get(&call_site.callee)
                            .and_then(|v| v.get(call_site.callee_param_index))
                            .copied()
                            .unwrap_or_else(|| {
                                is_builtin_borrowed_intrinsic_arg(
                                    &call_site.callee,
                                    call_site.callee_param_index,
                                )
                            }); // Unknown non-intrinsic callee -> conservatively owned

                        if !callee_borrow {
                            borrow_map.get_mut(caller_name).unwrap()[p_idx] = false;
                            changed = true;
                            break;
                        }
                    }
                }
            }
        }

        // Pass C: Validate explicit user @borrow annotations (E0404) & populate param_borrows
        let mut total_params = 0;
        let mut total_borrows_inferred = 0;

        for decl in &mut module.decls {
            if let WireDecl::Func(func) = decl {
                if let Some(borrows) = borrow_map.get(&func.name) {
                    for (i, &inferred_borrow) in borrows.iter().enumerate() {
                        if func.param_borrows.get(i).copied() == Some(true) && !inferred_borrow {
                            let summary = &summaries[&func.name][i];
                            let reason = if summary.escapes_via_return {
                                "borrowed parameter escapes via return value".to_string()
                            } else if summary.escapes_via_store {
                                "borrowed parameter escapes via constructor storage".to_string()
                            } else if summary.consumed_by_drop_reuse {
                                "borrowed parameter is consumed by drop or drop_reuse".to_string()
                            } else {
                                "borrowed parameter is passed to an owned callee parameter"
                                    .to_string()
                            };
                            return Err(MemoryError::BorrowViolation {
                                function_name: func.name.clone(),
                                param_index: i,
                                param_name: format!("param_{i}"),
                                reason,
                                actionable_guidance: None,
                            });
                        }
                    }
                    func.param_borrows = borrows.clone();
                    total_params += borrows.len();
                    total_borrows_inferred += borrows.iter().filter(|&&b| b).count();
                }
            }
        }

        Ok(BorrowSummary {
            total_functions: summaries.len(),
            total_params,
            total_borrows_inferred,
            per_function_borrows: borrow_map,
        })
    }

    /// Intra-procedural escape analysis for a single function
    pub fn analyze_func_escapes(&self, func: &WireFunc) -> Vec<ParamEscapeSummary> {
        let param_count = func.params.len();
        let mut summaries: Vec<ParamEscapeSummary> = (0..param_count)
            .map(|i| ParamEscapeSummary {
                function_name: func.name.clone(),
                param_index: i,
                escapes_via_return: false,
                escapes_via_store: false,
                consumed_by_drop_reuse: false,
                passed_to_callees: Vec::new(),
            })
            .collect();

        // Environment stack mapping de Bruijn index to origin parameters and type
        let mut env: Vec<BorrowVarBinding> = Vec::new();
        for (i, param_ty) in func.params.iter().enumerate() {
            let base_ty = axiom_codec::v70::strip_mut_and_region(param_ty).to_string();
            let mut set = BTreeSet::new();
            // Vec<T> and Str are non-scalar owned heap handles; Cap<"..."> is a zero-sized scalar token.
            if !crate::region_escape::is_primitive_scalar_type(&base_ty)
                && !axiom_codec::v70::is_cap_type(&base_ty)
                && !crate::exclusivity::is_slice_type(&base_ty)
            {
                set.insert(i);
            }
            env.push(BorrowVarBinding {
                origin_params: set,
                type_name: Some(base_ty),
            });
        }

        let ret_params = self.collect_escapes(&func.body, &mut env, &mut summaries);

        // Tail return escapes
        if func.ret_type != "unit" && func.ret_type != "()" && !func.ret_type.is_empty() {
            for p in ret_params {
                if p < summaries.len() {
                    summaries[p].escapes_via_return = true;
                }
            }
        }

        summaries
    }

    fn collect_escapes(
        &self,
        expr: &WireExpr,
        env: &mut Vec<BorrowVarBinding>,
        summaries: &mut [ParamEscapeSummary],
    ) -> BTreeSet<usize> {
        match expr {
            WireExpr::Var(idx) => {
                let n = env.len();
                if (*idx as usize) < n {
                    env[n - 1 - (*idx as usize)].origin_params.clone()
                } else {
                    BTreeSet::new()
                }
            }

            WireExpr::FreeVar(_)
            | WireExpr::ConstU64(_)
            | WireExpr::ConstI64(_)
            | WireExpr::ConstF64(_)
            | WireExpr::ConstBool(_)
            | WireExpr::ConstUnit
            | WireExpr::StringLit(_) => BTreeSet::new(),

            WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
                let val_params = self.collect_escapes(val, env, summaries);
                let val_type = self.infer_expr_type(val, env);
                env.push(BorrowVarBinding {
                    origin_params: val_params,
                    type_name: val_type,
                });
                let body_params = self.collect_escapes(body, env, summaries);
                env.pop();
                body_params
            }

            WireExpr::AssignMut(idx, val, body) => {
                let val_params = self.collect_escapes(val, env, summaries);
                let n = env.len();
                if (*idx as usize) < n {
                    let target_idx = n - 1 - (*idx as usize);
                    env[target_idx].origin_params.extend(val_params);
                }
                self.collect_escapes(body, env, summaries)
            }

            WireExpr::Ret(val) => {
                let val_params = self.collect_escapes(val, env, summaries);
                for p in val_params {
                    if p < summaries.len() {
                        summaries[p].escapes_via_return = true;
                    }
                }
                BTreeSet::new()
            }

            WireExpr::Gamma(cond, then_b, else_b) => {
                self.collect_escapes(cond, env, summaries);
                let mut then_p = self.collect_escapes(then_b, env, summaries);
                let else_p = self.collect_escapes(else_b, env, summaries);
                then_p.extend(else_p);
                then_p
            }

            WireExpr::Block(exprs) => {
                let mut last = BTreeSet::new();
                for e in exprs {
                    last = self.collect_escapes(e, env, summaries);
                }
                last
            }

            WireExpr::FieldAccess(target, field_name) => {
                let target_p = self.collect_escapes(target, env, summaries);
                // Scalar Immunity: if field is a scalar value (e.g. integer or boolean),
                // extracting it copies the scalar, so the parameter does not escape via return/store.
                if self.is_field_scalar(target, field_name, env) {
                    BTreeSet::new()
                } else {
                    target_p
                }
            }

            WireExpr::DropReuse(idx) | WireExpr::Drop(idx) => {
                let n = env.len();
                if (*idx as usize) < n {
                    for p in &env[n - 1 - (*idx as usize)].origin_params {
                        if *p < summaries.len() {
                            summaries[*p].consumed_by_drop_reuse = true;
                        }
                    }
                }
                BTreeSet::new()
            }

            WireExpr::Reuse(_, _, args) => {
                for arg in args {
                    let arg_p = self.collect_escapes(arg, env, summaries);
                    for p in arg_p {
                        if p < summaries.len() {
                            summaries[p].escapes_via_store = true;
                        }
                    }
                }
                BTreeSet::new()
            }

            WireExpr::RegionAlloc(_, _, args) => {
                for arg in args {
                    let arg_p = self.collect_escapes(arg, env, summaries);
                    for p in arg_p {
                        if p < summaries.len() {
                            summaries[p].escapes_via_store = true;
                        }
                    }
                }
                BTreeSet::new()
            }

            WireExpr::DialectOp {
                dialect, op, args, ..
            } => {
                if dialect == "core" && op == "theta" && args.len() >= 2 {
                    let k = args.len() - 2;
                    let mut init_bindings = Vec::with_capacity(k);
                    for init_e in &args[..k] {
                        let init_p = self.collect_escapes(init_e, env, summaries);
                        let init_ty = self.infer_expr_type(init_e, env);
                        init_bindings.push(BorrowVarBinding {
                            origin_params: init_p,
                            type_name: init_ty,
                        });
                    }
                    let mut out_escapes = init_bindings
                        .last()
                        .map(|b| b.origin_params.clone())
                        .unwrap_or_default();
                    for b in init_bindings {
                        env.push(b);
                    }
                    self.collect_escapes(&args[k], env, summaries);
                    let step_p = self.collect_escapes(&args[k + 1], env, summaries);
                    out_escapes.extend(step_p);
                    for _ in 0..k {
                        env.pop();
                    }
                    return out_escapes;
                }
                if dialect == "core" && op == "tuple" {
                    let mut last = BTreeSet::new();
                    for arg in args {
                        last = self.collect_escapes(arg, env, summaries);
                    }
                    return last;
                }
                let is_ctor = op.starts_with("ctor_");
                for arg in args {
                    let arg_p = self.collect_escapes(arg, env, summaries);
                    if is_ctor {
                        for p in arg_p {
                            if p < summaries.len() {
                                summaries[p].escapes_via_store = true;
                            }
                        }
                    }
                }
                BTreeSet::new()
            }

            WireExpr::RegionScope(_, body) => self.collect_escapes(body, env, summaries),

            WireExpr::Call(callee, args) => {
                let (base_callee, explicit_targs) =
                    axiom_codec::wire::ast::split_generic_header(callee);
                let is_type_ctor = !self.fn_sigs.contains_key(callee)
                    && self.type_fields.contains_key(callee)
                    && !axiom_codec::v70::is_v70_intrinsic(callee);
                let mut arg_origins: Vec<BTreeSet<usize>> = Vec::with_capacity(args.len());
                for (arg_idx, arg) in args.iter().enumerate() {
                    let arg_p = self.collect_escapes(arg, env, summaries);
                    for &p in &arg_p {
                        if p < summaries.len() {
                            if is_type_ctor
                                || (base_callee == "vec_push" && arg_idx == 1)
                                || (base_callee == "vec_set" && arg_idx == 2)
                            {
                                summaries[p].escapes_via_store = true;
                            } else {
                                summaries[p].passed_to_callees.push(CallArgSite {
                                    callee: callee.clone(),
                                    callee_param_index: arg_idx,
                                });
                            }
                        }
                    }
                    arg_origins.push(arg_p);
                }

                // Propagate alias origins for slice views and non-scalar `vec_get` projections.
                if base_callee == "vec_as_slice" {
                    return arg_origins.into_iter().next().unwrap_or_default();
                }
                if base_callee == "vec_get" {
                    let elem_ty = explicit_targs.into_iter().next().or_else(|| {
                        args.first()
                            .and_then(|a0| self.infer_expr_type(a0, env))
                            .and_then(|ty| axiom_codec::v70::parse_vec_type(&ty).map(|(_, e)| e))
                    });
                    let elem_is_scalar = elem_ty.as_deref().is_some_and(|t| {
                        let clean = axiom_codec::v70::strip_mut_and_region(t);
                        !axiom_codec::v70::is_owned_collection_type(clean)
                            && (crate::region_escape::is_primitive_scalar_type(clean)
                                || axiom_codec::v70::is_cap_type(clean))
                    });
                    if !elem_is_scalar {
                        return arg_origins.into_iter().next().unwrap_or_default();
                    }
                }
                BTreeSet::new()
            }

            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                self.collect_escapes(l, env, summaries);
                self.collect_escapes(r, env, summaries);
                BTreeSet::new()
            }

            WireExpr::Unary(_, inner) => {
                self.collect_escapes(inner, env, summaries);
                BTreeSet::new()
            }

            WireExpr::Dup(_) => BTreeSet::new(),
        }
    }
}

pub fn infer_borrow_parameters(module: &mut WireModule) -> Result<BorrowSummary, MemoryError> {
    let mut pass = BorrowInference::new();
    pass.infer_module(module)
}

fn is_builtin_borrowed_intrinsic_arg(callee: &str, arg_idx: usize) -> bool {
    if axiom_codec::v70::is_v70_intrinsic(callee) {
        return axiom_codec::v70::is_v70_intrinsic_borrowed_arg(callee, arg_idx);
    }
    if crate::exclusivity::is_slice_read_intrinsic(callee)
        || crate::exclusivity::is_slice_set_intrinsic(callee)
    {
        return true;
    }
    matches!(
        callee,
        "slice_load_f32"
            | "slice_load_f64"
            | "mem_load_u64"
            | "mem_load_f64"
            | "mem_load_f32"
            | "mem_load_u8"
            | "mem_store_u64"
            | "mem_store_f64"
            | "mem_store_f32"
            | "mem_store_u8"
    )
}
