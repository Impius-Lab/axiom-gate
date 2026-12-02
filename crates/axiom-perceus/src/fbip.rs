#![forbid(unsafe_code)]

//! Milestone P2-M3a Pass 3: Perceus Reference Counting & Constructor Reuse Specialization
//! Implements FEAT-P2-14 (dup/drop insertion, Gamma branch compensation) and
//! FEAT-P2-15 (drop_reuse -> reuse specialization) over de Bruijn indexed WireExpr.

use crate::error::MemoryError;
use crate::region_escape::ScopedRegionInstance;
use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};

/// Telemetry metrics recorded during Perceus FBIP pass execution
#[derive(Debug, Default, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FbipStats {
    pub borrowed_params_inferred: usize,
    pub dups_inserted: usize,
    pub drops_inserted: usize,
    pub compensating_drops_inserted: usize,
    pub reuse_pairs_formed: usize,
}

impl FbipStats {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn merge(&mut self, other: &FbipStats) {
        self.borrowed_params_inferred += other.borrowed_params_inferred;
        self.dups_inserted += other.dups_inserted;
        self.drops_inserted += other.drops_inserted;
        self.compensating_drops_inserted += other.compensating_drops_inserted;
        self.reuse_pairs_formed += other.reuse_pairs_formed;
    }
}

/// Variable memory classification for reference-counting sensitivity
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum VarKind {
    /// Scalar primitive (u8..u64, i8..i64, f32, f64, bool, unit) - 0 RC overhead
    Scalar,
    /// Borrowed reference (@borrow parameter) - dup/drop elided
    Borrowed,
    /// Owned heap cell (record, algebraic datatype, heap cell) - participates in RC & reuse
    OwnedHeap,
}

/// Layout information for constructor instances
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeLayout {
    pub name: String,
    pub byte_size: usize,
    pub alignment: usize,
    pub field_count: usize,
    pub field_types: Vec<(String, String)>,
}

/// Module-level table of declared data type layouts
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct LayoutTable {
    layouts: BTreeMap<String, TypeLayout>,
}

impl LayoutTable {
    pub fn from_module(module: &WireModule) -> Self {
        let mut table = Self::default();
        for decl in &module.decls {
            if let WireDecl::TypeDef { name, fields } = decl {
                let mut size = 0usize;
                let mut max_align = 1usize;
                for (_, ty_name) in fields {
                    let (f_size, f_align) = Self::type_size_and_align(ty_name);
                    max_align = max_align.max(f_align);
                    size = (size + f_align - 1) & !(f_align - 1);
                    size += f_size;
                }
                size = (size + max_align - 1) & !(max_align - 1);
                table.layouts.insert(
                    name.clone(),
                    TypeLayout {
                        name: name.clone(),
                        byte_size: size,
                        alignment: max_align,
                        field_count: fields.len(),
                        field_types: fields.clone(),
                    },
                );
            }
        }
        table
    }

    pub fn type_size_and_align(ty: &str) -> (usize, usize) {
        let clean = axiom_codec::v70::strip_mut_and_region(ty);
        if axiom_codec::v70::is_cap_type(clean) {
            return (0, 1);
        }
        if axiom_codec::v70::is_owned_collection_type(clean) {
            return (24, 8);
        }
        if crate::exclusivity::is_slice_type(clean) {
            return (16, 8);
        }
        match clean {
            "u8" | "i8" | "bool" => (1, 1),
            "u16" | "i16" => (2, 2),
            "u32" | "i32" | "f32" => (4, 4),
            "u64" | "i64" | "f64" => (8, 8),
            "unit" | "()" => (0, 1),
            _ => (8, 8), // Pointer / heap reference size
        }
    }

    pub fn is_heap_type(&self, ty: &str) -> bool {
        let clean_ty = axiom_codec::v70::strip_mut_and_region(ty);
        if crate::exclusivity::is_slice_type(clean_ty) || axiom_codec::v70::is_cap_type(clean_ty) {
            return false;
        }
        if axiom_codec::v70::is_owned_collection_type(clean_ty) {
            return true;
        }
        let clean_ty = clean_ty.trim_start_matches("ctor_");
        !matches!(
            clean_ty,
            "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64" | "f32" | "f64"
                | "bool" | "unit" | "()"
        )
    }

    pub fn get_field_type(&self, type_name: &str, field_name: &str) -> Option<&str> {
        let clean_name = axiom_codec::v70::strip_mut_and_region(type_name)
            .trim_start_matches("ctor_");
        self.layouts.get(clean_name).and_then(|layout| {
            layout
                .field_types
                .iter()
                .find(|(f, _)| f == field_name)
                .map(|(_, ty)| ty.as_str())
        })
    }

    pub fn get_field_type_owned(&self, type_name: &str, field_name: &str) -> Option<String> {
        if field_name == "__axiom_enum_tag" {
            return Some("u64".to_string());
        }
        if let Some(direct) = self.get_field_type(type_name, field_name) {
            return Some(direct.to_string());
        }
        let clean = axiom_codec::v70::strip_mut_and_region(type_name)
            .trim_start_matches("ctor_");
        let (base, targs) = axiom_codec::wire::ast::split_generic_header(clean);
        if base == "Option" && targs.len() == 1 && (field_name == "val" || field_name.ends_with("__val")) {
            return Some(targs[0].clone());
        }
        if base == "Result" && targs.len() == 2 {
            if field_name == "val" || field_name.ends_with("__val") {
                return Some(targs[0].clone());
            }
            if field_name == "err" || field_name.ends_with("__err") {
                return Some(targs[1].clone());
            }
        }
        if !targs.is_empty() {
            for (decl_name, layout) in &self.layouts {
                let (dbase, dparams) = axiom_codec::wire::ast::split_generic_header(decl_name);
                if dbase == base && dparams.len() == targs.len() {
                    if let Some((_, raw_ty)) = layout.field_types.iter().find(|(f, _)| f == field_name) {
                        let mut out = raw_ty.clone();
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

    pub fn are_layout_compatible(&self, ctor_a: &str, ctor_b: &str) -> bool {
        if ctor_a == ctor_b {
            return true;
        }
        match (self.layouts.get(ctor_a), self.layouts.get(ctor_b)) {
            (Some(la), Some(lb)) => {
                la.byte_size == lb.byte_size
                    && la.alignment == lb.alignment
                    && la.field_count == lb.field_count
            }
            _ => false,
        }
    }
}

/// Canonical De Bruijn Level (absolute nesting index from root of function)
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VarLevel(pub usize);

/// Environment tracking variable kinds, types, and regions across lexical nesting
#[derive(Debug, Default, Clone)]
pub struct LexicalTypeEnv {
    levels: Vec<VarKind>,
    type_names: Vec<String>,
    regions: Vec<Option<ScopedRegionInstance>>, // None = Heap, Some(inst) = Scoped Region
    active_regions: Vec<ScopedRegionInstance>,
    scope_counter: usize,
}

impl LexicalTypeEnv {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push(
        &mut self,
        kind: VarKind,
        type_name: impl Into<String>,
        region: Option<ScopedRegionInstance>,
    ) {
        self.levels.push(kind);
        self.type_names.push(type_name.into());
        self.regions.push(region);
    }

    pub fn pop(&mut self) {
        self.levels.pop();
        self.type_names.pop();
        self.regions.pop();
    }

    pub fn depth(&self) -> usize {
        self.levels.len()
    }

    pub fn kind(&self, level: VarLevel) -> VarKind {
        self.levels.get(level.0).copied().unwrap_or(VarKind::Scalar)
    }

    pub fn type_name(&self, level: VarLevel) -> Option<&str> {
        self.type_names.get(level.0).map(|s| s.as_str())
    }

    pub fn region(&self, level: VarLevel) -> Option<&str> {
        self.regions
            .get(level.0)
            .and_then(|r| r.as_ref().map(|inst| inst.region.as_str()))
    }

    pub fn region_instance(&self, level: VarLevel) -> Option<ScopedRegionInstance> {
        self.regions.get(level.0).cloned().flatten()
    }

    pub fn enter_region_scope(&mut self, region: &str) -> ScopedRegionInstance {
        self.scope_counter += 1;
        let inst = ScopedRegionInstance {
            region: region.to_string(),
            scope_id: self.scope_counter,
        };
        self.active_regions.push(inst.clone());
        inst
    }

    pub fn exit_region_scope(&mut self) {
        self.active_regions.pop();
    }

    pub fn current_region_instance(&self, region: &str) -> Option<ScopedRegionInstance> {
        self.active_regions
            .iter()
            .rev()
            .find(|inst| inst.region == region)
            .cloned()
    }

    /// Converts a de Bruijn index at current depth to a canonical VarLevel
    pub fn index_to_level(&self, idx: u32) -> Option<VarLevel> {
        let i = idx as usize;
        let d = self.depth();
        if i < d {
            Some(VarLevel(d - 1 - i))
        } else {
            None
        }
    }

    /// Converts a canonical VarLevel to a de Bruijn index at current depth
    pub fn level_to_index(&self, level: VarLevel) -> Option<u32> {
        let d = self.depth();
        if level.0 < d {
            Some((d - 1 - level.0) as u32)
        } else {
            None
        }
    }
}

/// Context bundled for FBIP backward transformation
struct TransformCtx<'a> {
    env: &'a mut LexicalTypeEnv,
    layout: &'a LayoutTable,
    func_borrows: &'a BTreeMap<String, Vec<bool>>,
    func_mut_vec_params: &'a BTreeMap<String, Vec<bool>>,
    signatures: &'a BTreeMap<String, String>,
    stats: &'a mut FbipStats,
}

/// Perceus FBIP static transformation pass
pub struct FbipPass;

impl FbipPass {
    /// Executes Pass 3 across all functions in a WireModule
    pub fn transform_module(module: &mut WireModule) -> Result<FbipStats, MemoryError> {
        let layout_table = LayoutTable::from_module(module);
        let mut func_borrows = BTreeMap::new();
        let mut func_mut_vec_params = BTreeMap::new();
        let mut signatures = BTreeMap::new();
        for decl in &module.decls {
            if let WireDecl::Func(f) = decl {
                func_borrows.insert(f.name.clone(), f.param_borrows.clone());
                func_mut_vec_params.insert(
                    f.name.clone(),
                    f.params
                        .iter()
                        .map(|p| axiom_codec::v70::is_mut_vec_type(p))
                        .collect(),
                );
                signatures.insert(f.name.clone(), f.ret_type.clone());
            }
        }

        let mut total_stats = FbipStats::new();

        for decl in &mut module.decls {
            if let WireDecl::Func(func) = decl {
                let stats = Self::transform_func_internal(
                    func,
                    &layout_table,
                    &func_borrows,
                    &func_mut_vec_params,
                    &signatures,
                )?;
                total_stats.merge(&stats);
            }
        }

        Ok(total_stats)
    }

    /// Transforms a single function: inserts precise dups, drops, and pairs reuses
    pub fn transform_func(
        func: &mut WireFunc,
        layout_table: &LayoutTable,
        func_borrows: &BTreeMap<String, Vec<bool>>,
    ) -> Result<FbipStats, MemoryError> {
        let mut signatures = BTreeMap::new();
        signatures.insert(func.name.clone(), func.ret_type.clone());
        Self::transform_func_with_signatures(func, layout_table, func_borrows, &signatures)
    }

    /// Transforms a single function with module-wide function signatures table
    pub fn transform_func_with_signatures(
        func: &mut WireFunc,
        layout_table: &LayoutTable,
        func_borrows: &BTreeMap<String, Vec<bool>>,
        signatures: &BTreeMap<String, String>,
    ) -> Result<FbipStats, MemoryError> {
        let mut func_mut_vec_params = BTreeMap::new();
        func_mut_vec_params.insert(
            func.name.clone(),
            func.params
                .iter()
                .map(|p| axiom_codec::v70::is_mut_vec_type(p))
                .collect(),
        );
        Self::transform_func_internal(
            func,
            layout_table,
            func_borrows,
            &func_mut_vec_params,
            signatures,
        )
    }

    fn transform_func_internal(
        func: &mut WireFunc,
        layout_table: &LayoutTable,
        func_borrows: &BTreeMap<String, Vec<bool>>,
        func_mut_vec_params: &BTreeMap<String, Vec<bool>>,
        signatures: &BTreeMap<String, String>,
    ) -> Result<FbipStats, MemoryError> {
        let mut stats = FbipStats::new();
        let mut env = LexicalTypeEnv::new();

        // 1. Initialize function parameters
        for (i, param_ty) in func.params.iter().enumerate() {
            let is_borrow = func.param_borrows.get(i).copied().unwrap_or(false)
                || axiom_codec::v70::is_mut_vec_type(param_ty);
            let region = if param_ty.contains('@') {
                let r_name = param_ty.split('@').nth(1).unwrap().trim().to_string();
                Some(ScopedRegionInstance {
                    region: r_name,
                    scope_id: 0,
                })
            } else {
                None
            };
            let base_type = axiom_codec::v70::strip_mut_and_region(param_ty).to_string();
            let kind = if is_borrow {
                VarKind::Borrowed
            } else if layout_table.is_heap_type(&base_type) {
                VarKind::OwnedHeap
            } else {
                VarKind::Scalar
            };
            env.push(kind, base_type, region);
        }

        let initial_depth = env.depth();
        let live_out = BTreeSet::new();
        let consumed_out = BTreeSet::new();

        let mut ctx = TransformCtx {
            env: &mut env,
            layout: layout_table,
            func_borrows,
            func_mut_vec_params,
            signatures,
            stats: &mut stats,
        };

        // 2. Perform backward liveness and RC transformation
        let (mut transformed_body, live_entry, consumed_entry) =
            Self::transform_expr_backward(&func.body, live_out, consumed_out, true, &mut ctx)?;

        // 3. Drop unused owned parameters at function entry & read-only owned parameters at exit
        let mut exit_drops = Vec::new();
        for i in 0..initial_depth {
            let level = VarLevel(i);
            if env.kind(level) == VarKind::OwnedHeap {
                if !live_entry.contains(&level) {
                    if let Some(idx) = env.level_to_index(level) {
                        transformed_body = Self::prepend_expr(WireExpr::Drop(idx), transformed_body);
                        stats.drops_inserted += 1;
                    }
                } else if !consumed_entry.contains(&level) {
                    if let Some(idx) = env.level_to_index(level) {
                        exit_drops.push(WireExpr::Drop(idx + 1));
                        stats.drops_inserted += 1;
                    }
                }
            }
        }
        if !exit_drops.is_empty() {
            exit_drops.push(WireExpr::Var(0));
            transformed_body = WireExpr::Let(
                Box::new(transformed_body),
                Box::new(WireExpr::Block(exit_drops)),
            );
        }

        // 4. Perform constructor reuse specialization (drop_reuse -> reuse pairing)
        env.active_regions.clear();
        env.scope_counter = 0;
        transformed_body = Self::specialize_reuse(
            transformed_body,
            &func.name,
            layout_table,
            signatures,
            &mut env,
            &mut stats,
        )?;

        func.body = transformed_body;
        Ok(stats)
    }

    /// Core backward transformation over a WireExpr term
    fn transform_expr_backward(
        expr: &WireExpr,
        live_out: BTreeSet<VarLevel>,
        consumed_out: BTreeSet<VarLevel>,
        is_consuming: bool,
        ctx: &mut TransformCtx<'_>,
    ) -> Result<(WireExpr, BTreeSet<VarLevel>, BTreeSet<VarLevel>), MemoryError> {
        match expr {
            WireExpr::Var(idx) => {
                let mut live = live_out;
                let mut consumed = consumed_out;
                if let Some(level) = ctx.env.index_to_level(*idx) {
                    if ctx.env.kind(level) == VarKind::OwnedHeap {
                        if is_consuming {
                            if live.contains(&level) {
                                // Downstream still needs `level`: Dup (+1) balances this consume (-1),
                                // leaving net consumption unchanged (`consumed` stays `consumed_out`).
                                ctx.stats.dups_inserted += 1;
                                let dup_expr = WireExpr::Block(vec![
                                    WireExpr::Dup(*idx),
                                    WireExpr::Var(*idx),
                                ]);
                                return Ok((dup_expr, live, consumed));
                            } else {
                                // Last use and consuming: ownership is transferred (-1).
                                live.insert(level);
                                consumed.insert(level);
                            }
                        } else {
                            // Non-consuming read (FieldAccess receiver or @borrow arg): 0 RC delta.
                            live.insert(level);
                        }
                    }
                }
                Ok((WireExpr::Var(*idx), live, consumed))
            }

            WireExpr::Let(val, body) => {
                let val_type = Self::infer_expr_type(val, ctx.env, ctx.layout, ctx.signatures);
                let val_reg = Self::infer_expr_region(val, ctx.env);
                let val_kind = if ctx.layout.is_heap_type(&val_type) {
                    VarKind::OwnedHeap
                } else {
                    VarKind::Scalar
                };

                // Enter binder: bound variable has canonical level = current depth
                let bound_level = VarLevel(ctx.env.depth());
                ctx.env.push(val_kind, val_type, val_reg);

                let (body_transformed, mut live_body, mut consumed_body) =
                    Self::transform_expr_backward(body, live_out, consumed_out, is_consuming, ctx)?;

                ctx.env.pop();

                let body_final = if val_kind == VarKind::OwnedHeap && !live_body.contains(&bound_level) {
                    // Variable was never used at all: dead-on-arrival! Prepend Drop(0) to body
                    ctx.stats.drops_inserted += 1;
                    Self::prepend_expr(WireExpr::Drop(0), body_transformed)
                } else if val_kind == VarKind::OwnedHeap && !consumed_body.contains(&bound_level) {
                    // Variable was used non-consumingly, but NEVER consumed:
                    // Insert Drop at scope exit after evaluating body!
                    ctx.stats.drops_inserted += 1;
                    WireExpr::Let(
                        Box::new(body_transformed),
                        Box::new(WireExpr::Block(vec![
                            WireExpr::Drop(1),
                            WireExpr::Var(0),
                        ])),
                    )
                } else {
                    body_transformed
                };

                live_body.remove(&bound_level);
                consumed_body.remove(&bound_level);

                let (val_transformed, live_in, consumed_in) =
                    Self::transform_expr_backward(val, live_body, consumed_body, true, ctx)?;

                Ok((
                    WireExpr::Let(Box::new(val_transformed), Box::new(body_final)),
                    live_in,
                    consumed_in,
                ))
            }

            WireExpr::LetMut(val, body) => {
                let val_type = Self::infer_expr_type(val, ctx.env, ctx.layout, ctx.signatures);
                let val_reg = Self::infer_expr_region(val, ctx.env);
                let val_kind = if ctx.layout.is_heap_type(&val_type) {
                    VarKind::OwnedHeap
                } else {
                    VarKind::Scalar
                };

                let bound_level = VarLevel(ctx.env.depth());
                ctx.env.push(val_kind, val_type, val_reg);

                let (body_transformed, mut live_body, mut consumed_body) =
                    Self::transform_expr_backward(body, live_out, consumed_out, is_consuming, ctx)?;

                ctx.env.pop();

                let body_final = if val_kind == VarKind::OwnedHeap && !live_body.contains(&bound_level) {
                    ctx.stats.drops_inserted += 1;
                    Self::prepend_expr(WireExpr::Drop(0), body_transformed)
                } else if val_kind == VarKind::OwnedHeap && !consumed_body.contains(&bound_level) {
                    ctx.stats.drops_inserted += 1;
                    WireExpr::Let(
                        Box::new(body_transformed),
                        Box::new(WireExpr::Block(vec![
                            WireExpr::Drop(1),
                            WireExpr::Var(0),
                        ])),
                    )
                } else {
                    body_transformed
                };

                live_body.remove(&bound_level);
                consumed_body.remove(&bound_level);

                let (val_transformed, live_in, consumed_in) =
                    Self::transform_expr_backward(val, live_body, consumed_body, true, ctx)?;

                Ok((
                    WireExpr::LetMut(Box::new(val_transformed), Box::new(body_final)),
                    live_in,
                    consumed_in,
                ))
            }

            WireExpr::AssignMut(idx, val, body) => {
                let (body_transformed, live_body, consumed_body) =
                    Self::transform_expr_backward(body, live_out, consumed_out, is_consuming, ctx)?;

                if let Some(target_level) = ctx.env.index_to_level(*idx) {
                    if ctx.env.kind(target_level) == VarKind::OwnedHeap {
                        let new_val_consumed = consumed_body.contains(&target_level);
                        let mut live_for_val = live_body;
                        let mut consumed_for_val = consumed_body;
                        live_for_val.remove(&target_level);
                        consumed_for_val.remove(&target_level);

                        let (mut val_transformed, mut live_in, mut consumed_in) =
                            Self::transform_expr_backward(val, live_for_val, consumed_for_val, true, ctx)?;

                        if !consumed_in.contains(&target_level) {
                            // Old heap cell in `frame[*idx]` was not consumed by `val`:
                            // evaluate `val`, drop the overwritten cell, then store the new value.
                            ctx.stats.drops_inserted += 1;
                            val_transformed = WireExpr::Let(
                                Box::new(val_transformed),
                                Box::new(WireExpr::Block(vec![
                                    WireExpr::Drop(*idx + 1),
                                    WireExpr::Var(0),
                                ])),
                            );
                        }

                        live_in.insert(target_level);
                        if new_val_consumed {
                            consumed_in.insert(target_level);
                        } else {
                            consumed_in.remove(&target_level);
                        }

                        return Ok((
                            WireExpr::AssignMut(
                                *idx,
                                Box::new(val_transformed),
                                Box::new(body_transformed),
                            ),
                            live_in,
                            consumed_in,
                        ));
                    }
                }

                let (val_transformed, live_in, consumed_in) =
                    Self::transform_expr_backward(val, live_body, consumed_body, true, ctx)?;
                Ok((
                    WireExpr::AssignMut(*idx, Box::new(val_transformed), Box::new(body_transformed)),
                    live_in,
                    consumed_in,
                ))
            }

            WireExpr::Gamma(cond, then_arm, else_arm) => {
                let (then_transformed, live_then, mut consumed_then) = Self::transform_expr_backward(
                    then_arm,
                    live_out.clone(),
                    consumed_out.clone(),
                    is_consuming,
                    ctx,
                )?;
                let (else_transformed, live_else, mut consumed_else) = Self::transform_expr_backward(
                    else_arm,
                    live_out.clone(),
                    consumed_out,
                    is_consuming,
                    ctx,
                )?;

                let mut all_levels = BTreeSet::new();
                all_levels.extend(live_then.iter().copied());
                all_levels.extend(live_else.iter().copied());
                all_levels.extend(consumed_then.iter().copied());
                all_levels.extend(consumed_else.iter().copied());

                let mut comp_then = then_transformed;
                let mut comp_else = else_transformed;
                let mut post_drops_then: Vec<WireExpr> = Vec::new();
                let mut post_drops_else: Vec<WireExpr> = Vec::new();

                for level in all_levels {
                    if ctx.env.kind(level) != VarKind::OwnedHeap || live_out.contains(&level) {
                        continue;
                    }
                    let Some(idx) = ctx.env.level_to_index(level) else {
                        continue;
                    };

                    let c_then = consumed_then.contains(&level);
                    let c_else = consumed_else.contains(&level);
                    let l_then = live_then.contains(&level);
                    let l_else = live_else.contains(&level);

                    if c_then && !c_else {
                        if l_else {
                            post_drops_else.push(WireExpr::Drop(idx + 1));
                        } else {
                            comp_else = Self::prepend_expr(WireExpr::Drop(idx), comp_else);
                        }
                        ctx.stats.compensating_drops_inserted += 1;
                        ctx.stats.drops_inserted += 1;
                        consumed_else.insert(level);
                    } else if c_else && !c_then {
                        if l_then {
                            post_drops_then.push(WireExpr::Drop(idx + 1));
                        } else {
                            comp_then = Self::prepend_expr(WireExpr::Drop(idx), comp_then);
                        }
                        ctx.stats.compensating_drops_inserted += 1;
                        ctx.stats.drops_inserted += 1;
                        consumed_then.insert(level);
                    } else if !c_then && !c_else && l_then != l_else {
                        if l_then {
                            post_drops_then.push(WireExpr::Drop(idx + 1));
                            comp_else = Self::prepend_expr(WireExpr::Drop(idx), comp_else);
                        } else {
                            post_drops_else.push(WireExpr::Drop(idx + 1));
                            comp_then = Self::prepend_expr(WireExpr::Drop(idx), comp_then);
                        }
                        ctx.stats.compensating_drops_inserted += 1;
                        ctx.stats.drops_inserted += 2;
                        consumed_then.insert(level);
                        consumed_else.insert(level);
                    }
                }

                if !post_drops_then.is_empty() {
                    post_drops_then.push(WireExpr::Var(0));
                    comp_then = WireExpr::Let(
                        Box::new(comp_then),
                        Box::new(WireExpr::Block(post_drops_then)),
                    );
                }
                if !post_drops_else.is_empty() {
                    post_drops_else.push(WireExpr::Var(0));
                    comp_else = WireExpr::Let(
                        Box::new(comp_else),
                        Box::new(WireExpr::Block(post_drops_else)),
                    );
                }

                // Merged live & consumed sets entering branches
                let mut live_branches = live_then;
                live_branches.extend(live_else);

                let mut consumed_branches = consumed_then;
                consumed_branches.extend(consumed_else);

                let (cond_transformed, live_in, consumed_in) =
                    Self::transform_expr_backward(cond, live_branches, consumed_branches, true, ctx)?;

                Ok((
                    WireExpr::Gamma(
                        Box::new(cond_transformed),
                        Box::new(comp_then),
                        Box::new(comp_else),
                    ),
                    live_in,
                    consumed_in,
                ))
            }

            WireExpr::Block(stmts) => {
                let mut live = live_out;
                let mut consumed = consumed_out;
                let mut transformed_stmts = Vec::with_capacity(stmts.len());

                for (idx, stmt) in stmts.iter().enumerate().rev() {
                    let stmt_consuming = if idx == stmts.len() - 1 {
                        is_consuming
                    } else {
                        false
                    };
                    let (s_trans, s_live, s_consumed) =
                        Self::transform_expr_backward(stmt, live, consumed, stmt_consuming, ctx)?;
                    transformed_stmts.push(s_trans);
                    live = s_live;
                    consumed = s_consumed;
                }

                transformed_stmts.reverse();
                Ok((WireExpr::Block(transformed_stmts), live, consumed))
            }

            WireExpr::Call(name, args) => {
                let (base_name, _) = axiom_codec::wire::ast::split_generic_header(name);
                let call_ret_ty = if base_name == "vec_get" {
                    Some(Self::infer_expr_type(expr, ctx.env, ctx.layout, ctx.signatures))
                } else {
                    None
                };

                let mut live = live_out;
                let mut consumed = consumed_out;
                let mut transformed_args = Vec::with_capacity(args.len());
                let mut temp_drop_positions: Vec<usize> = Vec::new();

                for (arg_idx, arg) in args.iter().enumerate().rev() {
                    let is_borrowed = ctx
                        .func_borrows
                        .get(name)
                        .and_then(|b| b.get(arg_idx))
                        .copied()
                        .unwrap_or_else(|| {
                            axiom_codec::v70::is_v70_intrinsic_non_consuming_arg(name, arg_idx)
                        });
                    let is_mut_vec_arg = ctx
                        .func_mut_vec_params
                        .get(name)
                        .and_then(|m| m.get(arg_idx))
                        .copied()
                        .unwrap_or(false);
                    let arg_consuming = !(is_borrowed || is_mut_vec_arg);
                    let is_fresh_borrowed_temp = !arg_consuming
                        && Self::is_fresh_owned_heap_temp(arg, ctx.env, ctx.layout, ctx.signatures);
                    if is_fresh_borrowed_temp {
                        temp_drop_positions.push(arg_idx);
                    }

                    // A freshly allocated heap temp passed to a borrowed param must be evaluated
                    // in consuming mode so its own sub-expressions produce an owned value that we
                    // drop immediately after the call completes.
                    let (a_trans, a_live, a_consumed) = Self::transform_expr_backward(
                        arg,
                        live,
                        consumed,
                        arg_consuming || is_fresh_borrowed_temp,
                        ctx,
                    )?;
                    transformed_args.push(a_trans);
                    live = a_live;
                    consumed = a_consumed;
                }

                transformed_args.reverse();
                temp_drop_positions.reverse();

                let call_expr = if temp_drop_positions.is_empty() {
                    WireExpr::Call(name.clone(), transformed_args)
                } else {
                    // Hoist arguments into strict left-to-right `Let` bindings so each fresh
                    // heap temporary passed to a `@borrow` param is dropped right after the call.
                    let k = transformed_args.len();
                    let call_arg_vars: Vec<WireExpr> = (0..k)
                        .map(|i| WireExpr::Var((k - 1 - i) as u32))
                        .collect();
                    let inner_call = WireExpr::Call(name.clone(), call_arg_vars);
                    let mut post_stmts = Vec::with_capacity(temp_drop_positions.len() + 1);
                    for &pos in temp_drop_positions.iter().rev() {
                        // Inside `Let(inner_call, Block(...))`, arg `pos` sits at index `(k - 1 - pos) + 1`
                        post_stmts.push(WireExpr::Drop((k - pos) as u32));
                        ctx.stats.drops_inserted += 1;
                    }
                    post_stmts.push(WireExpr::Var(0));
                    let mut wrapped = WireExpr::Let(
                        Box::new(inner_call),
                        Box::new(WireExpr::Block(post_stmts)),
                    );
                    for (i, arg_expr) in transformed_args.into_iter().enumerate().rev() {
                        let shifted = if i == 0 {
                            arg_expr
                        } else {
                            Self::shift_expr_debruijn(&arg_expr, i as u32, 0)
                        };
                        wrapped = WireExpr::Let(Box::new(shifted), Box::new(wrapped));
                    }
                    wrapped
                };

                // Projected heap handle returned by `vec_get` in a consuming context shares
                // ownership with the backing `Vec` and must increment RC (+1), mirroring SWM-009.
                if is_consuming
                    && call_ret_ty
                        .as_deref()
                        .is_some_and(|t| ctx.layout.is_heap_type(t))
                {
                    ctx.stats.dups_inserted += 1;
                    let dup_elem = WireExpr::Let(
                        Box::new(call_expr),
                        Box::new(WireExpr::Block(vec![WireExpr::Dup(0), WireExpr::Var(0)])),
                    );
                    Ok((dup_elem, live, consumed))
                } else {
                    Ok((call_expr, live, consumed))
                }
            }

            WireExpr::Add(l, r) => Self::transform_binary_op(l, r, WireExpr::Add, live_out, consumed_out, ctx),
            WireExpr::Sub(l, r) => Self::transform_binary_op(l, r, WireExpr::Sub, live_out, consumed_out, ctx),
            WireExpr::Mul(l, r) => Self::transform_binary_op(l, r, WireExpr::Mul, live_out, consumed_out, ctx),
            WireExpr::Le(l, r) => Self::transform_binary_op(l, r, WireExpr::Le, live_out, consumed_out, ctx),
            WireExpr::Eq(l, r) => Self::transform_binary_op(l, r, WireExpr::Eq, live_out, consumed_out, ctx),
            WireExpr::Binary(op, l, r) => {
                let op_clone = op.clone();
                Self::transform_binary_op(
                    l,
                    r,
                    move |a, b| WireExpr::Binary(op_clone.clone(), a, b),
                    live_out,
                    consumed_out,
                    ctx,
                )
            }

            WireExpr::Unary(op, inner) => {
                let (inner_trans, live_in, consumed_in) =
                    Self::transform_expr_backward(inner, live_out, consumed_out, true, ctx)?;
                Ok((WireExpr::Unary(op.clone(), Box::new(inner_trans)), live_in, consumed_in))
            }

            WireExpr::Ret(inner) => {
                let (inner_trans, live_in, consumed_in) =
                    Self::transform_expr_backward(inner, live_out, consumed_out, true, ctx)?;
                Ok((WireExpr::Ret(Box::new(inner_trans)), live_in, consumed_in))
            }

            WireExpr::FieldAccess(inner, field) => {
                let field_ty = Self::infer_expr_type(expr, ctx.env, ctx.layout, ctx.signatures);
                let (inner_trans, live_in, consumed_in) =
                    Self::transform_expr_backward(inner, live_out, consumed_out, false, ctx)?;
                let fa_expr = WireExpr::FieldAccess(Box::new(inner_trans), field.clone());
                if is_consuming && ctx.layout.is_heap_type(&field_ty) {
                    // SWM-009: Projected heap handle in consuming context must increment RC (+1)
                    // so dropping the projected binding never frees the child while parent is live.
                    ctx.stats.dups_inserted += 1;
                    let dup_proj = WireExpr::Let(
                        Box::new(fa_expr),
                        Box::new(WireExpr::Block(vec![WireExpr::Dup(0), WireExpr::Var(0)])),
                    );
                    Ok((dup_proj, live_in, consumed_in))
                } else {
                    Ok((fa_expr, live_in, consumed_in))
                }
            }

            WireExpr::RegionScope(region, body) => {
                ctx.env.enter_region_scope(region);
                let (body_trans, live_in, consumed_in) =
                    Self::transform_expr_backward(body, live_out, consumed_out, is_consuming, ctx)?;
                ctx.env.exit_region_scope();
                Ok((WireExpr::RegionScope(region.clone(), Box::new(body_trans)), live_in, consumed_in))
            }

            WireExpr::RegionAlloc(region, ctor, args) => {
                let mut live = live_out;
                let mut consumed = consumed_out;
                let mut transformed_args = Vec::with_capacity(args.len());

                for arg in args.iter().rev() {
                    let (a_trans, a_live, a_consumed) =
                        Self::transform_expr_backward(arg, live, consumed, true, ctx)?;
                    transformed_args.push(a_trans);
                    live = a_live;
                    consumed = a_consumed;
                }

                transformed_args.reverse();
                Ok((WireExpr::RegionAlloc(region.clone(), ctor.clone(), transformed_args), live, consumed))
            }

            WireExpr::DialectOp { dialect, op, args, attrs } => {
                if dialect == "core" && op == "theta" && args.len() >= 2 {
                    let k = args.len() - 2;
                    let base_depth = ctx.env.depth();
                    for init_e in &args[..k] {
                        let init_ty =
                            Self::infer_expr_type(init_e, ctx.env, ctx.layout, ctx.signatures);
                        let init_reg = Self::infer_expr_region(init_e, ctx.env);
                        let init_kind = if ctx.layout.is_heap_type(&init_ty) {
                            VarKind::Borrowed
                        } else {
                            VarKind::Scalar
                        };
                        ctx.env.push(init_kind, init_ty, init_reg);
                    }

                    let body_res = (|| -> Result<_, MemoryError> {
                        let (step_trans, s_live, s_consumed) = Self::transform_expr_backward(
                            &args[k + 1],
                            live_out,
                            consumed_out,
                            true,
                            ctx,
                        )?;
                        let (cond_trans, c_live, c_consumed) = Self::transform_expr_backward(
                            &args[k],
                            s_live,
                            s_consumed,
                            true,
                            ctx,
                        )?;
                        Ok((cond_trans, step_trans, c_live, c_consumed))
                    })();

                    for _ in 0..k {
                        ctx.env.pop();
                    }

                    let (cond_trans, step_trans, mut live, mut consumed) = body_res?;
                    for lvl in base_depth..(base_depth + k) {
                        live.remove(&VarLevel(lvl));
                        consumed.remove(&VarLevel(lvl));
                    }

                    let mut init_rev = Vec::with_capacity(k);
                    for init_e in args[..k].iter().rev() {
                        let (i_trans, i_live, i_consumed) =
                            Self::transform_expr_backward(init_e, live, consumed, true, ctx)?;
                        init_rev.push(i_trans);
                        live = i_live;
                        consumed = i_consumed;
                    }
                    init_rev.reverse();
                    init_rev.push(cond_trans);
                    init_rev.push(step_trans);

                    return Ok((
                        WireExpr::DialectOp {
                            dialect: dialect.clone(),
                            op: op.clone(),
                            args: init_rev,
                            attrs: attrs.clone(),
                        },
                        live,
                        consumed,
                    ));
                }

                let mut live = live_out;
                let mut consumed = consumed_out;
                let mut transformed_args = Vec::with_capacity(args.len());

                for arg in args.iter().rev() {
                    let (a_trans, a_live, a_consumed) =
                        Self::transform_expr_backward(arg, live, consumed, true, ctx)?;
                    transformed_args.push(a_trans);
                    live = a_live;
                    consumed = a_consumed;
                }

                transformed_args.reverse();
                Ok((
                    WireExpr::DialectOp {
                        dialect: dialect.clone(),
                        op: op.clone(),
                        args: transformed_args,
                        attrs: attrs.clone(),
                    },
                    live,
                    consumed,
                ))
            }

            // Passive or leaf nodes
            WireExpr::ConstU64(_)
            | WireExpr::ConstI64(_)
            | WireExpr::ConstF64(_)
            | WireExpr::ConstBool(_)
            | WireExpr::ConstUnit
            | WireExpr::StringLit(_)
            | WireExpr::FreeVar(_) => Ok((expr.clone(), live_out, consumed_out)),

            // Existing memory ops
            WireExpr::Dup(idx) => Ok((WireExpr::Dup(*idx), live_out, consumed_out)),
            WireExpr::Drop(idx) => {
                let mut live = live_out;
                let mut consumed = consumed_out;
                if let Some(level) = ctx.env.index_to_level(*idx) {
                    if ctx.env.kind(level) == VarKind::OwnedHeap {
                        live.insert(level);
                        consumed.insert(level);
                    }
                }
                Ok((WireExpr::Drop(*idx), live, consumed))
            }
            WireExpr::DropReuse(idx) => {
                let mut live = live_out;
                let mut consumed = consumed_out;
                if let Some(level) = ctx.env.index_to_level(*idx) {
                    if ctx.env.kind(level) == VarKind::OwnedHeap {
                        live.insert(level);
                        consumed.insert(level);
                    }
                }
                Ok((WireExpr::DropReuse(*idx), live, consumed))
            }
            WireExpr::Reuse(tok, ctor, args) => {
                let mut live = live_out;
                let mut consumed = consumed_out;
                let mut transformed_args = Vec::with_capacity(args.len());

                for arg in args.iter().rev() {
                    let (a_trans, a_live, a_consumed) =
                        Self::transform_expr_backward(arg, live, consumed, true, ctx)?;
                    transformed_args.push(a_trans);
                    live = a_live;
                    consumed = a_consumed;
                }

                transformed_args.reverse();
                Ok((WireExpr::Reuse(*tok, ctor.clone(), transformed_args), live, consumed))
            }
        }
    }

    /// Helper for standard binary operations
    fn transform_binary_op<F>(
        lhs: &WireExpr,
        rhs: &WireExpr,
        constructor: F,
        live_out: BTreeSet<VarLevel>,
        consumed_out: BTreeSet<VarLevel>,
        ctx: &mut TransformCtx<'_>,
    ) -> Result<(WireExpr, BTreeSet<VarLevel>, BTreeSet<VarLevel>), MemoryError>
    where
        F: FnOnce(Box<WireExpr>, Box<WireExpr>) -> WireExpr,
    {
        // Right-to-left evaluation order
        let (r_trans, live_r, cons_r) = Self::transform_expr_backward(rhs, live_out, consumed_out, true, ctx)?;
        let (l_trans, live_l, cons_l) = Self::transform_expr_backward(lhs, live_r, cons_r, true, ctx)?;
        Ok((constructor(Box::new(l_trans), Box::new(r_trans)), live_l, cons_l))
    }

    /// Prepend an expression before another expression
    fn prepend_expr(prefix: WireExpr, target: WireExpr) -> WireExpr {
        match target {
            WireExpr::Block(mut stmts) => {
                stmts.insert(0, prefix);
                WireExpr::Block(stmts)
            }
            other => WireExpr::Block(vec![prefix, other]),
        }
    }

    /// Returns true if `expr` allocates/returns a fresh owned heap handle (not a borrowed local var
    /// or region-scoped value) that would leak if passed directly to a non-consuming `@borrow` arg.
    fn is_fresh_owned_heap_temp(
        expr: &WireExpr,
        env: &LexicalTypeEnv,
        layout: &LayoutTable,
        signatures: &BTreeMap<String, String>,
    ) -> bool {
        if Self::infer_expr_region(expr, env).is_some() {
            return false;
        }
        let ty = Self::infer_expr_type(expr, env, layout, signatures);
        if !layout.is_heap_type(&ty) {
            return false;
        }
        match expr {
            WireExpr::Call(callee, _) => {
                let (base, _) = axiom_codec::wire::ast::split_generic_header(callee);
                base != "vec_get"
            }
            WireExpr::Reuse(..) => true,
            WireExpr::DialectOp { dialect, op, .. } => dialect == "core" && op.starts_with("ctor_"),
            _ => false,
        }
    }

    /// Shifts free de Bruijn indices `>= cutoff` upward by `delta`.
    fn shift_expr_debruijn(expr: &WireExpr, delta: u32, cutoff: u32) -> WireExpr {
        if delta == 0 {
            return expr.clone();
        }
        let shift_idx = |i: u32, c: u32| if i >= c { i + delta } else { i };
        match expr {
            WireExpr::Var(i) => WireExpr::Var(shift_idx(*i, cutoff)),
            WireExpr::Dup(i) => WireExpr::Dup(shift_idx(*i, cutoff)),
            WireExpr::Drop(i) => WireExpr::Drop(shift_idx(*i, cutoff)),
            WireExpr::DropReuse(i) => WireExpr::DropReuse(shift_idx(*i, cutoff)),
            WireExpr::AssignMut(i, val, body) => WireExpr::AssignMut(
                shift_idx(*i, cutoff),
                Box::new(Self::shift_expr_debruijn(val, delta, cutoff)),
                Box::new(Self::shift_expr_debruijn(body, delta, cutoff)),
            ),
            WireExpr::Reuse(tok, ctor, args) => WireExpr::Reuse(
                shift_idx(*tok, cutoff),
                ctor.clone(),
                args.iter()
                    .map(|a| Self::shift_expr_debruijn(a, delta, cutoff))
                    .collect(),
            ),
            WireExpr::Let(val, body) => WireExpr::Let(
                Box::new(Self::shift_expr_debruijn(val, delta, cutoff)),
                Box::new(Self::shift_expr_debruijn(body, delta, cutoff + 1)),
            ),
            WireExpr::LetMut(val, body) => WireExpr::LetMut(
                Box::new(Self::shift_expr_debruijn(val, delta, cutoff)),
                Box::new(Self::shift_expr_debruijn(body, delta, cutoff + 1)),
            ),
            WireExpr::Gamma(c, t, e) => WireExpr::Gamma(
                Box::new(Self::shift_expr_debruijn(c, delta, cutoff)),
                Box::new(Self::shift_expr_debruijn(t, delta, cutoff)),
                Box::new(Self::shift_expr_debruijn(e, delta, cutoff)),
            ),
            WireExpr::Block(stmts) => WireExpr::Block(
                stmts
                    .iter()
                    .map(|s| Self::shift_expr_debruijn(s, delta, cutoff))
                    .collect(),
            ),
            WireExpr::Call(name, args) => WireExpr::Call(
                name.clone(),
                args.iter()
                    .map(|a| Self::shift_expr_debruijn(a, delta, cutoff))
                    .collect(),
            ),
            WireExpr::RegionAlloc(r, ctor, args) => WireExpr::RegionAlloc(
                r.clone(),
                ctor.clone(),
                args.iter()
                    .map(|a| Self::shift_expr_debruijn(a, delta, cutoff))
                    .collect(),
            ),
            WireExpr::DialectOp {
                dialect,
                op,
                args,
                attrs,
            } => {
                if dialect == "core" && op == "theta" && args.len() >= 2 {
                    let k = args.len() - 2;
                    let mut shifted = Vec::with_capacity(args.len());
                    for init_e in &args[..k] {
                        shifted.push(Self::shift_expr_debruijn(init_e, delta, cutoff));
                    }
                    for body_e in &args[k..] {
                        shifted.push(Self::shift_expr_debruijn(
                            body_e,
                            delta,
                            cutoff + k as u32,
                        ));
                    }
                    WireExpr::DialectOp {
                        dialect: dialect.clone(),
                        op: op.clone(),
                        args: shifted,
                        attrs: attrs.clone(),
                    }
                } else {
                    WireExpr::DialectOp {
                        dialect: dialect.clone(),
                        op: op.clone(),
                        args: args
                            .iter()
                            .map(|a| Self::shift_expr_debruijn(a, delta, cutoff))
                            .collect(),
                        attrs: attrs.clone(),
                    }
                }
            }
            WireExpr::Add(l, r) => WireExpr::Add(
                Box::new(Self::shift_expr_debruijn(l, delta, cutoff)),
                Box::new(Self::shift_expr_debruijn(r, delta, cutoff)),
            ),
            WireExpr::Sub(l, r) => WireExpr::Sub(
                Box::new(Self::shift_expr_debruijn(l, delta, cutoff)),
                Box::new(Self::shift_expr_debruijn(r, delta, cutoff)),
            ),
            WireExpr::Mul(l, r) => WireExpr::Mul(
                Box::new(Self::shift_expr_debruijn(l, delta, cutoff)),
                Box::new(Self::shift_expr_debruijn(r, delta, cutoff)),
            ),
            WireExpr::Le(l, r) => WireExpr::Le(
                Box::new(Self::shift_expr_debruijn(l, delta, cutoff)),
                Box::new(Self::shift_expr_debruijn(r, delta, cutoff)),
            ),
            WireExpr::Eq(l, r) => WireExpr::Eq(
                Box::new(Self::shift_expr_debruijn(l, delta, cutoff)),
                Box::new(Self::shift_expr_debruijn(r, delta, cutoff)),
            ),
            WireExpr::Binary(op, l, r) => WireExpr::Binary(
                op.clone(),
                Box::new(Self::shift_expr_debruijn(l, delta, cutoff)),
                Box::new(Self::shift_expr_debruijn(r, delta, cutoff)),
            ),
            WireExpr::Unary(op, inner) => WireExpr::Unary(
                op.clone(),
                Box::new(Self::shift_expr_debruijn(inner, delta, cutoff)),
            ),
            WireExpr::Ret(inner) => {
                WireExpr::Ret(Box::new(Self::shift_expr_debruijn(inner, delta, cutoff)))
            }
            WireExpr::FieldAccess(inner, field) => WireExpr::FieldAccess(
                Box::new(Self::shift_expr_debruijn(inner, delta, cutoff)),
                field.clone(),
            ),
            WireExpr::RegionScope(r, body) => WireExpr::RegionScope(
                r.clone(),
                Box::new(Self::shift_expr_debruijn(body, delta, cutoff)),
            ),
            WireExpr::ConstU64(_)
            | WireExpr::ConstI64(_)
            | WireExpr::ConstF64(_)
            | WireExpr::ConstBool(_)
            | WireExpr::ConstUnit
            | WireExpr::StringLit(_)
            | WireExpr::FreeVar(_) => expr.clone(),
        }
    }

    /// Phase B: In-place constructor reuse specialization
    fn specialize_reuse(
        expr: WireExpr,
        func_name: &str,
        layout: &LayoutTable,
        signatures: &BTreeMap<String, String>,
        env: &mut LexicalTypeEnv,
        stats: &mut FbipStats,
    ) -> Result<WireExpr, MemoryError> {
        match expr {
            WireExpr::Block(stmts) => {
                let mut new_stmts = Vec::new();
                let mut i = 0;
                while i < stmts.len() {
                    // Check for [Drop(x), CtorAlloc(C, args)] pair
                    if i + 1 < stmts.len() {
                        if let WireExpr::Drop(drop_idx) = &stmts[i] {
                            if let Some((alloc_reg, ctor_name, args)) =
                                Self::as_ctor_alloc(&stmts[i + 1], layout, signatures)
                            {
                                let (dropped_type, dropped_reg) = if let Some(level) = env.index_to_level(*drop_idx) {
                                    (
                                        env.type_name(level).unwrap_or("").to_string(),
                                        env.region_instance(level),
                                    )
                                } else {
                                    (String::new(), None)
                                };

                                let regions_compatible = dropped_reg == alloc_reg;
                                let layout_compatible = layout.are_layout_compatible(&dropped_type, &ctor_name);
                                let drop_not_in_args =
                                    !args.iter().any(|a| Self::expr_uses_var(a, *drop_idx));

                                if regions_compatible && layout_compatible && drop_not_in_args {
                                    stats.reuse_pairs_formed += 1;
                                    let mut spec_args = Vec::with_capacity(args.len());
                                    for arg in args {
                                        spec_args.push(Self::specialize_reuse(
                                            arg,
                                            func_name,
                                            layout,
                                            signatures,
                                            env,
                                            stats,
                                        )?);
                                    }
                                    new_stmts.push(WireExpr::DropReuse(*drop_idx));
                                    new_stmts.push(WireExpr::Reuse(*drop_idx, ctor_name, spec_args));
                                    i += 2;
                                    continue;
                                }
                            }
                        }
                    }
                    let specialized = Self::specialize_reuse(
                        stmts[i].clone(),
                        func_name,
                        layout,
                        signatures,
                        env,
                        stats,
                    )?;
                    new_stmts.push(specialized);
                    i += 1;
                }
                Ok(WireExpr::Block(new_stmts))
            }

            WireExpr::Let(val, body) => {
                let s_val = Self::specialize_reuse(*val, func_name, layout, signatures, env, stats)?;
                let val_type = Self::infer_expr_type(&s_val, env, layout, signatures);
                let val_reg = Self::infer_expr_region(&s_val, env);
                let val_kind = if layout.is_heap_type(&val_type) {
                    VarKind::OwnedHeap
                } else {
                    VarKind::Scalar
                };

                env.push(val_kind, val_type, val_reg);
                let s_body = Self::specialize_reuse(*body, func_name, layout, signatures, env, stats)?;
                env.pop();

                Ok(WireExpr::Let(Box::new(s_val), Box::new(s_body)))
            }

            WireExpr::LetMut(val, body) => {
                let s_val = Self::specialize_reuse(*val, func_name, layout, signatures, env, stats)?;
                let val_type = Self::infer_expr_type(&s_val, env, layout, signatures);
                let val_reg = Self::infer_expr_region(&s_val, env);
                let val_kind = if layout.is_heap_type(&val_type) {
                    VarKind::OwnedHeap
                } else {
                    VarKind::Scalar
                };

                env.push(val_kind, val_type, val_reg);
                let s_body = Self::specialize_reuse(*body, func_name, layout, signatures, env, stats)?;
                env.pop();

                Ok(WireExpr::LetMut(Box::new(s_val), Box::new(s_body)))
            }

            WireExpr::AssignMut(idx, val, body) => {
                let s_val = Self::specialize_reuse(*val, func_name, layout, signatures, env, stats)?;
                let s_body = Self::specialize_reuse(*body, func_name, layout, signatures, env, stats)?;
                Ok(WireExpr::AssignMut(idx, Box::new(s_val), Box::new(s_body)))
            }

            WireExpr::Gamma(cond, then_arm, else_arm) => {
                let s_cond = Self::specialize_reuse(*cond, func_name, layout, signatures, env, stats)?;
                let mut then_env = env.clone();
                let s_then = Self::specialize_reuse(
                    *then_arm,
                    func_name,
                    layout,
                    signatures,
                    &mut then_env,
                    stats,
                )?;
                let mut else_env = env.clone();
                else_env.scope_counter = then_env.scope_counter;
                let s_else = Self::specialize_reuse(
                    *else_arm,
                    func_name,
                    layout,
                    signatures,
                    &mut else_env,
                    stats,
                )?;
                env.scope_counter = else_env.scope_counter;
                Ok(WireExpr::Gamma(Box::new(s_cond), Box::new(s_then), Box::new(s_else)))
            }

            WireExpr::RegionScope(region, body) => {
                env.enter_region_scope(&region);
                let s_body = Self::specialize_reuse(*body, func_name, layout, signatures, env, stats)?;
                env.exit_region_scope();
                Ok(WireExpr::RegionScope(region, Box::new(s_body)))
            }

            WireExpr::Ret(inner) => {
                let s_inner = Self::specialize_reuse(*inner, func_name, layout, signatures, env, stats)?;
                Ok(WireExpr::Ret(Box::new(s_inner)))
            }

            WireExpr::FieldAccess(inner, field) => {
                let s_inner = Self::specialize_reuse(*inner, func_name, layout, signatures, env, stats)?;
                Ok(WireExpr::FieldAccess(Box::new(s_inner), field))
            }

            WireExpr::Unary(op, inner) => {
                let s_inner = Self::specialize_reuse(*inner, func_name, layout, signatures, env, stats)?;
                Ok(WireExpr::Unary(op, Box::new(s_inner)))
            }

            WireExpr::Add(l, r) => {
                let s_l = Self::specialize_reuse(*l, func_name, layout, signatures, env, stats)?;
                let s_r = Self::specialize_reuse(*r, func_name, layout, signatures, env, stats)?;
                Ok(WireExpr::Add(Box::new(s_l), Box::new(s_r)))
            }
            WireExpr::Sub(l, r) => {
                let s_l = Self::specialize_reuse(*l, func_name, layout, signatures, env, stats)?;
                let s_r = Self::specialize_reuse(*r, func_name, layout, signatures, env, stats)?;
                Ok(WireExpr::Sub(Box::new(s_l), Box::new(s_r)))
            }
            WireExpr::Mul(l, r) => {
                let s_l = Self::specialize_reuse(*l, func_name, layout, signatures, env, stats)?;
                let s_r = Self::specialize_reuse(*r, func_name, layout, signatures, env, stats)?;
                Ok(WireExpr::Mul(Box::new(s_l), Box::new(s_r)))
            }
            WireExpr::Le(l, r) => {
                let s_l = Self::specialize_reuse(*l, func_name, layout, signatures, env, stats)?;
                let s_r = Self::specialize_reuse(*r, func_name, layout, signatures, env, stats)?;
                Ok(WireExpr::Le(Box::new(s_l), Box::new(s_r)))
            }
            WireExpr::Eq(l, r) => {
                let s_l = Self::specialize_reuse(*l, func_name, layout, signatures, env, stats)?;
                let s_r = Self::specialize_reuse(*r, func_name, layout, signatures, env, stats)?;
                Ok(WireExpr::Eq(Box::new(s_l), Box::new(s_r)))
            }
            WireExpr::Binary(op, l, r) => {
                let s_l = Self::specialize_reuse(*l, func_name, layout, signatures, env, stats)?;
                let s_r = Self::specialize_reuse(*r, func_name, layout, signatures, env, stats)?;
                Ok(WireExpr::Binary(op, Box::new(s_l), Box::new(s_r)))
            }

            WireExpr::Call(name, args) => {
                let mut s_args = Vec::with_capacity(args.len());
                for a in args {
                    s_args.push(Self::specialize_reuse(
                        a,
                        func_name,
                        layout,
                        signatures,
                        env,
                        stats,
                    )?);
                }
                Ok(WireExpr::Call(name, s_args))
            }

            WireExpr::RegionAlloc(region, ctor, args) => {
                let mut s_args = Vec::with_capacity(args.len());
                for a in args {
                    s_args.push(Self::specialize_reuse(
                        a,
                        func_name,
                        layout,
                        signatures,
                        env,
                        stats,
                    )?);
                }
                Ok(WireExpr::RegionAlloc(region, ctor, s_args))
            }

            WireExpr::Reuse(tok, ctor, args) => {
                // Validation of explicit Reuse nodes (E0405)
                if let Some(level) = env.index_to_level(tok) {
                    let tok_type = env.type_name(level).unwrap_or("");
                    if !layout.are_layout_compatible(tok_type, &ctor) {
                        return Err(MemoryError::InvalidReuse {
                            function_name: func_name.to_string(),
                            token: format!("v_{tok}"),
                            reason: format!(
                                "Layout mismatch: token 'v_{tok}' of type '{tok_type}' is incompatible with constructor '{ctor}'"
                            ),
                            actionable_guidance: Some(
                                "Ensure reuse token matches constructor byte size and alignment in the same region".to_string(),
                            ),
                        });
                    }
                }
                let mut s_args = Vec::with_capacity(args.len());
                for a in args {
                    s_args.push(Self::specialize_reuse(
                        a,
                        func_name,
                        layout,
                        signatures,
                        env,
                        stats,
                    )?);
                }
                Ok(WireExpr::Reuse(tok, ctor, s_args))
            }

            WireExpr::DialectOp { dialect, op, args, attrs } => {
                if dialect == "core" && op == "theta" && args.len() >= 2 {
                    let k = args.len() - 2;
                    let mut s_args = Vec::with_capacity(args.len());
                    let mut carrier_meta = Vec::with_capacity(k);
                    for init_e in args.iter().take(k).cloned() {
                        let s_init = Self::specialize_reuse(
                            init_e,
                            func_name,
                            layout,
                            signatures,
                            env,
                            stats,
                        )?;
                        let init_ty = Self::infer_expr_type(&s_init, env, layout, signatures);
                        let init_reg = Self::infer_expr_region(&s_init, env);
                        let init_kind = if layout.is_heap_type(&init_ty) {
                            VarKind::Borrowed
                        } else {
                            VarKind::Scalar
                        };
                        carrier_meta.push((init_kind, init_ty, init_reg));
                        s_args.push(s_init);
                    }
                    for (kind, ty, reg) in carrier_meta {
                        env.push(kind, ty, reg);
                    }
                    let body_res = (|| -> Result<(WireExpr, WireExpr), MemoryError> {
                        let s_cond = Self::specialize_reuse(
                            args[k].clone(),
                            func_name,
                            layout,
                            signatures,
                            env,
                            stats,
                        )?;
                        let s_step = Self::specialize_reuse(
                            args[k + 1].clone(),
                            func_name,
                            layout,
                            signatures,
                            env,
                            stats,
                        )?;
                        Ok((s_cond, s_step))
                    })();
                    for _ in 0..k {
                        env.pop();
                    }
                    let (s_cond, s_step) = body_res?;
                    s_args.push(s_cond);
                    s_args.push(s_step);
                    return Ok(WireExpr::DialectOp {
                        dialect,
                        op,
                        args: s_args,
                        attrs,
                    });
                }

                let mut s_args = Vec::with_capacity(args.len());
                for a in args {
                    s_args.push(Self::specialize_reuse(
                        a,
                        func_name,
                        layout,
                        signatures,
                        env,
                        stats,
                    )?);
                }
                Ok(WireExpr::DialectOp { dialect, op, args: s_args, attrs })
            }

            other => Ok(other),
        }
    }

    /// Checks if an expression is a heap constructor allocation and extracts (region, ctor_name, args).
    /// Note (SWM-025): `WireExpr::RegionAlloc` is intentionally excluded so linear-arena allocations
    /// are never promoted onto `FbipHeap` via `Reuse`.
    fn as_ctor_alloc(
        expr: &WireExpr,
        layout: &LayoutTable,
        signatures: &BTreeMap<String, String>,
    ) -> Option<(Option<ScopedRegionInstance>, String, Vec<WireExpr>)> {
        match expr {
            WireExpr::DialectOp { dialect, op, args, .. }
                if dialect == "core" && op.starts_with("ctor_") =>
            {
                let ctor = op.trim_start_matches("ctor_").to_string();
                Some((None, ctor, args.clone()))
            }
            WireExpr::Call(callee, args)
                if !signatures.contains_key(callee) && layout.layouts.contains_key(callee) =>
            {
                Some((None, callee.clone(), args.clone()))
            }
            _ => None,
        }
    }

    /// Returns true if `target_idx` occurs free in `expr` (accounting for de Bruijn shifts).
    fn expr_uses_var(expr: &WireExpr, target_idx: u32) -> bool {
        match expr {
            WireExpr::Var(idx)
            | WireExpr::Dup(idx)
            | WireExpr::Drop(idx)
            | WireExpr::DropReuse(idx) => *idx == target_idx,

            WireExpr::AssignMut(idx, val, body) => {
                *idx == target_idx
                    || Self::expr_uses_var(val, target_idx)
                    || Self::expr_uses_var(body, target_idx)
            }

            WireExpr::Reuse(tok, _, args) => {
                *tok == target_idx || args.iter().any(|a| Self::expr_uses_var(a, target_idx))
            }

            WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
                Self::expr_uses_var(val, target_idx)
                    || Self::expr_uses_var(body, target_idx + 1)
            }

            WireExpr::Gamma(c, t, e) => {
                Self::expr_uses_var(c, target_idx)
                    || Self::expr_uses_var(t, target_idx)
                    || Self::expr_uses_var(e, target_idx)
            }

            WireExpr::Block(stmts) => stmts.iter().any(|s| Self::expr_uses_var(s, target_idx)),

            WireExpr::Call(_, args) | WireExpr::RegionAlloc(_, _, args) => {
                args.iter().any(|a| Self::expr_uses_var(a, target_idx))
            }

            WireExpr::DialectOp { dialect, op, args, .. } => {
                if dialect == "core" && op == "theta" && args.len() >= 2 {
                    let n = args.len();
                    let state_count = (n - 2) as u32;
                    args[..n - 2]
                        .iter()
                        .any(|a| Self::expr_uses_var(a, target_idx))
                        || args[n - 2..]
                            .iter()
                            .any(|a| Self::expr_uses_var(a, target_idx + state_count))
                } else {
                    args.iter().any(|a| Self::expr_uses_var(a, target_idx))
                }
            }

            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                Self::expr_uses_var(l, target_idx) || Self::expr_uses_var(r, target_idx)
            }

            WireExpr::Unary(_, e)
            | WireExpr::Ret(e)
            | WireExpr::FieldAccess(e, _)
            | WireExpr::RegionScope(_, e) => Self::expr_uses_var(e, target_idx),

            WireExpr::ConstU64(_)
            | WireExpr::ConstI64(_)
            | WireExpr::ConstF64(_)
            | WireExpr::ConstBool(_)
            | WireExpr::ConstUnit
            | WireExpr::StringLit(_)
            | WireExpr::FreeVar(_) => false,
        }
    }

    /// Conservative region inference for local expressions
    fn infer_expr_region(expr: &WireExpr, env: &LexicalTypeEnv) -> Option<ScopedRegionInstance> {
        match expr {
            WireExpr::RegionAlloc(r, _, _) => {
                Some(env.current_region_instance(r).unwrap_or_else(|| ScopedRegionInstance {
                    region: r.clone(),
                    scope_id: usize::MAX,
                }))
            }
            WireExpr::Var(idx) => {
                if let Some(level) = env.index_to_level(*idx) {
                    env.region_instance(level)
                } else {
                    None
                }
            }
            WireExpr::Reuse(tok, _, _) => {
                if let Some(level) = env.index_to_level(*tok) {
                    env.region_instance(level)
                } else {
                    None
                }
            }
            WireExpr::FieldAccess(base, _) => Self::infer_expr_region(base, env),
            WireExpr::Block(stmts) => stmts.last().and_then(|s| Self::infer_expr_region(s, env)),
            WireExpr::Gamma(_, then_arm, else_arm) => {
                Self::infer_expr_region(then_arm, env)
                    .or_else(|| Self::infer_expr_region(else_arm, env))
            }
            WireExpr::Let(_, body) | WireExpr::LetMut(_, body) => {
                Self::infer_expr_region(body, env)
            }
            WireExpr::Ret(inner) => Self::infer_expr_region(inner, env),
            _ => None,
        }
    }

    /// Conservative type inference for local expressions
    pub fn infer_expr_type(
        expr: &WireExpr,
        env: &LexicalTypeEnv,
        layout: &LayoutTable,
        signatures: &BTreeMap<String, String>,
    ) -> String {
        match expr {
            WireExpr::ConstU64(_) => "u64".into(),
            WireExpr::ConstI64(_) => "i64".into(),
            WireExpr::ConstF64(_) => "f64".into(),
            WireExpr::ConstBool(_) => "bool".into(),
            WireExpr::ConstUnit => "unit".into(),
            WireExpr::StringLit(_) => "string".into(),
            WireExpr::Var(idx) => {
                if let Some(level) = env.index_to_level(*idx) {
                    env.type_name(level).unwrap_or("unit").to_string()
                } else {
                    "unit".into()
                }
            }
            WireExpr::DialectOp { dialect, op, args, .. } => {
                if dialect == "core" && op == "theta" && args.len() >= 3 {
                    let k = args.len() - 2;
                    return Self::infer_expr_type(&args[k - 1], env, layout, signatures);
                }
                if op.starts_with("ctor_") {
                    return op.trim_start_matches("ctor_").to_string();
                }
                "unit".into()
            }
            WireExpr::RegionAlloc(_, ctor, _) => ctor.clone(),
            WireExpr::Reuse(_, ctor, _) => ctor.clone(),
            WireExpr::FieldAccess(base, field_name) => {
                let base_ty = Self::infer_expr_type(base, env, layout, signatures);
                layout
                    .get_field_type_owned(&base_ty, field_name)
                    .unwrap_or_else(|| "unit".into())
            }
            WireExpr::Call(callee, args) => {
                if let Some(spec) = axiom_codec::v70::lookup_v70_intrinsic(callee) {
                    let vec_elem = if spec.kind == axiom_codec::v70::V70IntrinsicKind::Vec {
                        let (_, targs) = axiom_codec::wire::ast::split_generic_header(callee);
                        targs.into_iter().next().or_else(|| {
                            args.first()
                                .map(|a0| Self::infer_expr_type(a0, env, layout, signatures))
                                .and_then(|ty| axiom_codec::v70::parse_vec_type(&ty).map(|(_, e)| e))
                        })
                    } else {
                        None
                    };
                    if let Some(ret) =
                        axiom_codec::v70::resolve_v70_intrinsic_ret_type(callee, vec_elem.as_deref())
                    {
                        return ret;
                    }
                }
                signatures
                    .get(callee)
                    .cloned()
                    .or_else(|| {
                        crate::exclusivity::builtin_slice_intrinsic_ret_type(callee)
                            .map(|s| s.to_string())
                    })
                    .or_else(|| {
                        if layout.layouts.contains_key(callee) {
                            Some(callee.clone())
                        } else {
                            None
                        }
                    })
                    .unwrap_or_else(|| "unit".into())
            }
            WireExpr::Block(stmts) => {
                if let Some(tail) = stmts.last() {
                    Self::infer_expr_type(tail, env, layout, signatures)
                } else {
                    "unit".into()
                }
            }
            WireExpr::Gamma(_cond, then_arm, else_arm) => {
                let then_ty = Self::infer_expr_type(then_arm, env, layout, signatures);
                if layout.is_heap_type(&then_ty) || then_ty != "unit" {
                    then_ty
                } else {
                    Self::infer_expr_type(else_arm, env, layout, signatures)
                }
            }
            WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
                let mut inner_env = env.clone();
                let val_ty = Self::infer_expr_type(val, &inner_env, layout, signatures);
                let val_reg = Self::infer_expr_region(val, &inner_env);
                let val_kind = if layout.is_heap_type(&val_ty) {
                    VarKind::OwnedHeap
                } else {
                    VarKind::Scalar
                };
                inner_env.push(val_kind, val_ty, val_reg);
                Self::infer_expr_type(body, &inner_env, layout, signatures)
            }
            WireExpr::RegionScope(_, body) => {
                Self::infer_expr_type(body, env, layout, signatures)
            }
            WireExpr::Ret(inner) => {
                Self::infer_expr_type(inner, env, layout, signatures)
            }
            WireExpr::Add(..) | WireExpr::Sub(..) | WireExpr::Mul(..) => "i64".into(),
            WireExpr::Le(..) | WireExpr::Eq(..) => "bool".into(),
            WireExpr::Binary(op, ..) => {
                match op.as_str() {
                    "==" | "!=" | "<" | "<=" | ">" | ">=" => "bool".into(),
                    _ => "i64".into(),
                }
            }
            WireExpr::Unary(op, ..) => {
                match op.as_str() {
                    "!" | "not" => "bool".into(),
                    _ => "i64".into(),
                }
            }
            _ => "unit".into(),
        }
    }
}

pub fn insert_perceus_dup_drop_and_reuse(module: &mut WireModule) -> Result<FbipStats, MemoryError> {
    FbipPass::transform_module(module)
}

#[cfg(test)]
mod v40_theta_scope_tests {
    use crate::pipeline::run_memory_passes;
    use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};

    #[test]
    fn test_multicarrier_core_theta_preserves_outer_de_bruijn_scope() {
        // Function `sum_with_box(b: BoxedPair, n: u64) -> u64`
        // Inside `core.theta` with k=3 carriers (i=0, step=1, acc=0), `b` is at Var(4) and `n` is at Var(3).
        let loop_expr = WireExpr::DialectOp {
            dialect: "core".to_string(),
            op: "theta".to_string(),
            args: vec![
                WireExpr::ConstU64(0),
                WireExpr::ConstU64(1),
                WireExpr::ConstU64(0),
                // cond: i (Var(2)) < n (Var(3))
                WireExpr::Binary(
                    "<".to_string(),
                    Box::new(WireExpr::Var(2)),
                    Box::new(WireExpr::Var(3)),
                ),
                // step: tuple(i + step, step, acc + b.x)
                WireExpr::DialectOp {
                    dialect: "core".to_string(),
                    op: "tuple".to_string(),
                    args: vec![
                        WireExpr::Add(Box::new(WireExpr::Var(2)), Box::new(WireExpr::Var(1))),
                        WireExpr::Var(1),
                        WireExpr::Add(
                            Box::new(WireExpr::Var(0)),
                            Box::new(WireExpr::FieldAccess(
                                Box::new(WireExpr::Var(4)),
                                "x".to_string(),
                            )),
                        ),
                    ],
                    attrs: vec![],
                },
            ],
            attrs: vec![],
        };

        let mut func = WireFunc::new(
            "sum_with_box",
            vec!["BoxedPair".to_string(), "u64".to_string()],
            "u64",
            vec!["pure".to_string()],
            loop_expr,
        );
        func.param_borrows = vec![false, false];

        let mut module = WireModule {
            hash: [0u8; 32],
            decls: vec![
                WireDecl::TypeDef {
                    name: "BoxedPair".to_string(),
                    fields: vec![
                        ("x".to_string(), "u64".to_string()),
                        ("y".to_string(), "u64".to_string()),
                    ],
                },
                WireDecl::Func(func),
            ],
        };

        let report = run_memory_passes(&mut module).expect("Perceus passes must succeed on k=3 core.theta");
        assert_eq!(report.borrows_inferred, 2);
        assert_eq!(report.drops_inserted, 0);
        if let WireDecl::Func(f) = &module.decls[1] {
            assert_eq!(f.param_borrows, vec![true, true]);
        } else {
            panic!("Expected Func decl");
        }
    }
}
