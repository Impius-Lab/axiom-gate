#![forbid(unsafe_code)]

//! Milestone P2-M3a Pass 4: Mutable Value Semantics (MVS) Law of Exclusivity Checker
//! Enforces:
//! 1. All in-place mutations (AssignMut) target exclusively `let mut` bindings (E0403).
//! 2. Concurrent accesses across function call sites are mutually exclusive (p1 ⟂ p2)
//!    whenever at least one access is a write (E0402).
//! 3. Distinct record field projections (x.left vs x.right) are disjoint and permitted.

use crate::error::MemoryError;
use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// Root of a projection path
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum PathRoot {
    Var(u32),
    Named(String),
}

/// A single step in a projection path
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum ProjectionStep {
    Field(String),
    Index(u32),
}

/// A structured memory projection path: Root . step1 . step2 ...
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ProjectionPath {
    pub root: PathRoot,
    pub steps: Vec<ProjectionStep>,
}

impl ProjectionPath {
    pub fn new_var(idx: u32) -> Self {
        Self {
            root: PathRoot::Var(idx),
            steps: Vec::new(),
        }
    }

    pub fn new_named(name: impl Into<String>) -> Self {
        Self {
            root: PathRoot::Named(name.into()),
            steps: Vec::new(),
        }
    }

    pub fn field(mut self, field: impl Into<String>) -> Self {
        self.steps.push(ProjectionStep::Field(field.into()));
        self
    }

    /// Law of Exclusivity: returns true iff self and other are mutually exclusive (p1 ⟂ p2)
    pub fn is_disjoint_from(&self, other: &Self) -> bool {
        // Distinct base roots are independent under Mutable Value Semantics
        if self.root != other.root {
            return true;
        }

        // Compare step by step: if steps diverge at any field or index, they are disjoint
        let min_len = self.steps.len().min(other.steps.len());
        for i in 0..min_len {
            if self.steps[i] != other.steps[i] {
                return true;
            }
        }

        // One path is a prefix of the other (or identical) -> overlapping!
        false
    }

    pub fn overlaps(&self, other: &Self) -> bool {
        !self.is_disjoint_from(other)
    }

    pub fn shift(&self, delta: u32) -> Self {
        match &self.root {
            PathRoot::Var(idx) => Self {
                root: PathRoot::Var(idx + delta),
                steps: self.steps.clone(),
            },
            PathRoot::Named(_) => self.clone(),
        }
    }
}

impl std::fmt::Display for ProjectionPath {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match &self.root {
            PathRoot::Var(idx) => write!(f, "v_{idx}")?,
            PathRoot::Named(name) => write!(f, "{name}")?,
        }
        for step in &self.steps {
            match step {
                ProjectionStep::Field(name) => write!(f, ".{name}")?,
                ProjectionStep::Index(i) => write!(f, "[{i}]")?,
            }
        }
        Ok(())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AccessKind {
    Read,
    Write,
}

impl std::fmt::Display for AccessKind {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Read => write!(f, "read"),
            Self::Write => write!(f, "write"),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AccessRecord {
    pub path: ProjectionPath,
    pub kind: AccessKind,
    pub site: String,
    pub arg_index: Option<usize>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize, Default)]
pub struct ExclusivitySummary {
    pub functions_checked: usize,
    pub call_sites_verified: usize,
    pub assign_muts_verified: usize,
    pub disjoint_projections_allowed: usize,
}

const MAX_ORIGIN_STEPS: usize = 8;
const MAX_FIELD_SUMMARY_DEPTH: usize = 4;

fn strip_region_ty(ty: &str) -> &str {
    axiom_codec::v70::strip_mut_and_region(ty)
}

fn resolve_projected_type<'a>(
    base_ty: &str,
    steps: &[ProjectionStep],
    type_defs: &'a HashMap<String, Vec<(String, String)>>,
) -> Option<&'a str> {
    let mut cur = strip_region_ty(base_ty);
    let mut resolved: Option<&'a str> = None;
    for step in steps {
        match step {
            ProjectionStep::Field(fname) => {
                let fields = type_defs.get(cur)?;
                let (_, fty) = fields.iter().find(|(n, _)| n == fname)?;
                cur = strip_region_ty(fty);
                resolved = Some(fty.as_str());
            }
            ProjectionStep::Index(_) => return None,
        }
    }
    resolved
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ExprAliasSummary {
    /// Conservative may-alias set of canonical `(stack_level, projected_steps)` origins.
    pub origins: BTreeSet<(usize, Vec<ProjectionStep>)>,
    /// `Some(true)` for `&mut [T]`, `Some(false)` if any possible value is `&[T]`, `None` otherwise.
    pub slice_mutability: Option<bool>,
    /// True if any branch/assignment feeding this value may evaluate to an immutable `&[T]` slice.
    pub tainted_imm_slice: bool,
    /// True if this value is (or may be) an immutable slice view derived from `vec_as_slice(v)`.
    pub is_vec_slice_view: bool,
    /// If `Some(site)`, this slice view was invalidated by a subsequent mutation to its backing `Vec`.
    pub invalidated_by: Option<String>,
    /// Optional nominal `TypeDef` / `EnumDef` / `Vec<T>` / `Str` type name.
    pub type_name: Option<String>,
    /// Per-field value summaries for constructed records / enum variants (`ctor_*`, `Reuse`, `RegionAlloc`).
    pub field_summaries: BTreeMap<String, ExprAliasSummary>,
}

impl ExprAliasSummary {
    pub fn join_with_types(
        &self,
        other: &Self,
        type_defs: &HashMap<String, Vec<(String, String)>>,
        depth: usize,
    ) -> Self {
        let mut origins = self.origins.clone();
        origins.extend(other.origins.iter().cloned());
        let tainted_imm_slice = self.tainted_imm_slice
            || other.tainted_imm_slice
            || self.slice_mutability == Some(false)
            || other.slice_mutability == Some(false);
        let slice_mutability = if tainted_imm_slice {
            Some(false)
        } else if self.slice_mutability == Some(true) && other.slice_mutability == Some(true) {
            Some(true)
        } else {
            None
        };
        let is_vec_slice_view = self.is_vec_slice_view || other.is_vec_slice_view;
        let invalidated_by = self
            .invalidated_by
            .clone()
            .or_else(|| other.invalidated_by.clone());
        let type_name = match (&self.type_name, &other.type_name) {
            (Some(a), Some(b)) if a == b => Some(a.clone()),
            (Some(a), None) => Some(a.clone()),
            (None, Some(b)) => Some(b.clone()),
            _ => None,
        };
        let mut field_summaries = BTreeMap::new();
        if depth < MAX_FIELD_SUMMARY_DEPTH
            && (!self.field_summaries.is_empty() || !other.field_summaries.is_empty())
        {
            let mut keys: BTreeSet<String> = self.field_summaries.keys().cloned().collect();
            keys.extend(other.field_summaries.keys().cloned());
            for k in keys {
                let lhs = self
                    .field_summaries
                    .get(&k)
                    .cloned()
                    .unwrap_or_else(|| self.project_field(&k, type_defs));
                let rhs = other
                    .field_summaries
                    .get(&k)
                    .cloned()
                    .unwrap_or_else(|| other.project_field(&k, type_defs));
                field_summaries.insert(k, lhs.join_with_types(&rhs, type_defs, depth + 1));
            }
        }
        Self {
            origins,
            slice_mutability,
            tainted_imm_slice,
            is_vec_slice_view,
            invalidated_by,
            type_name,
            field_summaries,
        }
    }

    pub fn filter_depth(&mut self, max_depth: usize) {
        self.origins.retain(|(lvl, _)| *lvl < max_depth);
        for fsum in self.field_summaries.values_mut() {
            fsum.filter_depth(max_depth);
        }
    }

    pub fn project_field(
        &self,
        field: &str,
        type_defs: &HashMap<String, Vec<(String, String)>>,
    ) -> Self {
        if let Some(fsum) = self.field_summaries.get(field) {
            return fsum.clone();
        }
        let mut origins = BTreeSet::new();
        for (lvl, steps) in &self.origins {
            let mut next_steps = steps.clone();
            if next_steps.len() < MAX_ORIGIN_STEPS {
                next_steps.push(ProjectionStep::Field(field.to_string()));
            }
            origins.insert((*lvl, next_steps));
        }
        let mut slice_mutability = None;
        let mut tainted_imm_slice = false;
        let mut next_type_name = None;
        if let Some(tname) = &self.type_name {
            let clean_t = strip_region_ty(tname);
            if let Some(fields) = type_defs.get(clean_t) {
                if let Some((_, fty)) = fields.iter().find(|(n, _)| n == field) {
                    let clean_f = strip_region_ty(fty);
                    next_type_name = Some(clean_f.to_string());
                    if let Some((is_m, _)) = parse_slice_type(clean_f) {
                        slice_mutability = Some(is_m);
                        tainted_imm_slice = !is_m;
                    }
                }
            }
        }
        Self {
            origins,
            slice_mutability,
            tainted_imm_slice,
            is_vec_slice_view: false,
            invalidated_by: None,
            type_name: next_type_name,
            field_summaries: BTreeMap::new(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BindingState {
    pub is_mut: bool,
    pub name: Option<String>,
    /// `Some(true)` for `&mut [T]`, `Some(false)` for `&[T]`, `None` for non-slice bindings.
    pub slice_mutability: Option<bool>,
    /// True if any branch/assignment into this binding may hold an immutable `&[T]` slice.
    pub tainted_imm_slice: bool,
    /// True if this binding holds (or may hold) a slice view from `vec_as_slice(v)`.
    pub is_vec_slice_view: bool,
    /// Non-`None` once any backing `Vec` origin of this slice view is mutated.
    pub invalidated_by: Option<String>,
    /// Conservative may-alias set of canonical `(stack_level, projected_steps)` origins.
    pub alias_origins: BTreeSet<(usize, Vec<ProjectionStep>)>,
    /// Optional nominal `TypeDef` / `EnumDef` / `Vec<T>` / `Str` type name.
    pub type_name: Option<String>,
    /// Per-field value summaries for constructed records / enum variants.
    pub field_summaries: BTreeMap<String, ExprAliasSummary>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ExclusivityEnv {
    stack: Vec<BindingState>,
}

impl ExclusivityEnv {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn push(&mut self, is_mut: bool, name: Option<String>) {
        let level = self.stack.len();
        self.stack.push(BindingState {
            is_mut,
            name,
            slice_mutability: None,
            tainted_imm_slice: false,
            is_vec_slice_view: false,
            invalidated_by: None,
            alias_origins: BTreeSet::from([(level, Vec::new())]),
            type_name: None,
            field_summaries: BTreeMap::new(),
        });
    }

    pub fn push_param(
        &mut self,
        is_mut: bool,
        name: Option<String>,
        slice_mutability: Option<bool>,
        type_name: Option<String>,
    ) {
        let level = self.stack.len();
        self.stack.push(BindingState {
            is_mut,
            name,
            slice_mutability,
            tainted_imm_slice: slice_mutability == Some(false),
            is_vec_slice_view: false,
            invalidated_by: None,
            alias_origins: BTreeSet::from([(level, Vec::new())]),
            type_name,
            field_summaries: BTreeMap::new(),
        });
    }

    pub fn push_with_summary(
        &mut self,
        is_mut: bool,
        name: Option<String>,
        summary: ExprAliasSummary,
    ) {
        let level = self.stack.len();
        let origins = if summary.origins.is_empty() {
            BTreeSet::from([(level, Vec::new())])
        } else {
            summary.origins
        };
        let tainted = summary.tainted_imm_slice || summary.slice_mutability == Some(false);
        let slice_mutability = if tainted {
            Some(false)
        } else {
            summary.slice_mutability
        };
        self.stack.push(BindingState {
            is_mut,
            name,
            slice_mutability,
            tainted_imm_slice: tainted,
            is_vec_slice_view: summary.is_vec_slice_view,
            invalidated_by: summary.invalidated_by,
            alias_origins: origins,
            type_name: summary.type_name,
            field_summaries: summary.field_summaries,
        });
    }

    pub fn assign_slot_summary(&mut self, de_bruijn_idx: u32, summary: ExprAliasSummary) {
        let idx = de_bruijn_idx as usize;
        if idx < self.stack.len() {
            let pos = self.stack.len() - 1 - idx;
            let origins = if summary.origins.is_empty() {
                BTreeSet::from([(pos, Vec::new())])
            } else {
                summary.origins
            };
            let tainted = summary.tainted_imm_slice || summary.slice_mutability == Some(false);
            self.stack[pos].alias_origins = origins;
            self.stack[pos].tainted_imm_slice = tainted;
            self.stack[pos].is_vec_slice_view = summary.is_vec_slice_view;
            self.stack[pos].invalidated_by = summary.invalidated_by;
            self.stack[pos].slice_mutability = if tainted {
                Some(false)
            } else {
                summary.slice_mutability
            };
            if summary.type_name.is_some() {
                self.stack[pos].type_name = summary.type_name;
            }
            self.stack[pos].field_summaries = summary.field_summaries;
        }
    }

    pub fn union_slot_summary(
        &mut self,
        level: usize,
        summary: &ExprAliasSummary,
        type_defs: &HashMap<String, Vec<(String, String)>>,
    ) {
        if level < self.stack.len() {
            let cur = self.lookup_level_summary(level);
            let joined = cur.join_with_types(summary, type_defs, 0);
            let slot = &mut self.stack[level];
            if joined.origins.is_empty() {
                slot.alias_origins.insert((level, Vec::new()));
            } else {
                slot.alias_origins = joined.origins;
            }
            slot.tainted_imm_slice = joined.tainted_imm_slice;
            slot.slice_mutability = joined.slice_mutability;
            slot.is_vec_slice_view = joined.is_vec_slice_view;
            slot.invalidated_by = joined.invalidated_by;
            if slot.type_name.is_none() {
                slot.type_name = joined.type_name;
            }
            slot.field_summaries = joined.field_summaries;
        }
    }

    pub fn join_from(
        &mut self,
        other: &Self,
        type_defs: &HashMap<String, Vec<(String, String)>>,
    ) {
        let len = self.stack.len().min(other.stack.len());
        for i in 0..len {
            let lhs = self.lookup_level_summary(i);
            let rhs = other.lookup_level_summary(i);
            let joined = lhs.join_with_types(&rhs, type_defs, 0);
            let s = &mut self.stack[i];
            s.alias_origins = joined.origins;
            s.tainted_imm_slice = joined.tainted_imm_slice;
            s.slice_mutability = joined.slice_mutability;
            s.is_vec_slice_view = joined.is_vec_slice_view;
            s.invalidated_by = joined.invalidated_by;
            if s.type_name.is_none() {
                s.type_name = joined.type_name;
            }
            s.field_summaries = joined.field_summaries;
        }
    }

    pub fn pop(&mut self) -> Option<BindingState> {
        self.stack.pop()
    }

    pub fn depth(&self) -> usize {
        self.stack.len()
    }

    pub fn is_mutable(&self, de_bruijn_idx: u32) -> bool {
        let idx = de_bruijn_idx as usize;
        if idx < self.stack.len() {
            // In de Bruijn notation, idx 0 is the most recently pushed binding
            let pos = self.stack.len() - 1 - idx;
            self.stack[pos].is_mut
        } else {
            false
        }
    }

    pub fn slice_mutability(&self, de_bruijn_idx: u32) -> Option<bool> {
        let idx = de_bruijn_idx as usize;
        if idx < self.stack.len() {
            let pos = self.stack.len() - 1 - idx;
            self.stack[pos].slice_mutability
        } else {
            None
        }
    }

    fn lookup_level_summary(&self, pos: usize) -> ExprAliasSummary {
        if pos < self.stack.len() {
            let st = &self.stack[pos];
            ExprAliasSummary {
                origins: st.alias_origins.clone(),
                slice_mutability: st.slice_mutability,
                tainted_imm_slice: st.tainted_imm_slice || st.slice_mutability == Some(false),
                is_vec_slice_view: st.is_vec_slice_view,
                invalidated_by: st.invalidated_by.clone(),
                type_name: st.type_name.clone(),
                field_summaries: st.field_summaries.clone(),
            }
        } else {
            ExprAliasSummary::default()
        }
    }

    pub fn check_not_invalidated(
        &self,
        de_bruijn_idx: u32,
        func_name: &str,
    ) -> Result<(), MemoryError> {
        let idx = de_bruijn_idx as usize;
        if idx < self.stack.len() {
            let pos = self.stack.len() - 1 - idx;
            if let Some(site) = &self.stack[pos].invalidated_by {
                let var_name = self.stack[pos]
                    .name
                    .clone()
                    .unwrap_or_else(|| format!("v_{de_bruijn_idx}"));
                return Err(MemoryError::ExclusivityViolation {
                    function_name: func_name.to_string(),
                    path1: var_name.clone(),
                    access1: "read".to_string(),
                    path2: site.clone(),
                    access2: "write".to_string(),
                    site: format!("UseAfterVecMutation({var_name})"),
                    message: format!(
                        "Law of Exclusivity violation in '{func_name}': slice view '{var_name}' derived from 'vec_as_slice' was invalidated by mutation '{site}'"
                    ),
                    actionable_guidance: Some(
                        "Finish reading the slice view before mutating the backing Vec, or re-borrow via vec_as_slice after mutation".to_string(),
                    ),
                });
            }
        }
        Ok(())
    }

    pub fn invalidate_vec_slice_views(
        &mut self,
        mutated_origins: &BTreeSet<(usize, Vec<ProjectionStep>)>,
        mutation_site: &str,
    ) {
        if mutated_origins.is_empty() {
            return;
        }
        for slot in &mut self.stack {
            if !slot.is_vec_slice_view || slot.invalidated_by.is_some() {
                continue;
            }
            let overlaps = slot.alias_origins.iter().any(|(s_lvl, s_steps)| {
                mutated_origins.iter().any(|(m_lvl, m_steps)| {
                    if s_lvl != m_lvl {
                        return false;
                    }
                    let min_len = s_steps.len().min(m_steps.len());
                    (0..min_len).all(|k| s_steps[k] == m_steps[k])
                })
            });
            if overlaps {
                slot.invalidated_by = Some(mutation_site.to_string());
            }
        }
    }

    pub fn origin_disallows_vec_write(
        &self,
        root_lvl: usize,
        steps: &[ProjectionStep],
        type_defs: &HashMap<String, Vec<(String, String)>>,
    ) -> bool {
        if root_lvl >= self.stack.len() {
            return true;
        }
        let st = &self.stack[root_lvl];
        if !st.is_mut {
            return true;
        }
        if !steps.is_empty() {
            if let Some(root_ty) = &st.type_name {
                if let Some(fty) = resolve_projected_type(root_ty, steps, type_defs) {
                    if is_imm_slice_type(fty) {
                        return true;
                    }
                }
            }
        }
        false
    }

    pub fn lookup_var_summary(&self, de_bruijn_idx: u32) -> ExprAliasSummary {
        let idx = de_bruijn_idx as usize;
        if idx < self.stack.len() {
            self.lookup_level_summary(self.stack.len() - 1 - idx)
        } else {
            ExprAliasSummary::default()
        }
    }

    pub fn get_name(&self, de_bruijn_idx: u32) -> Option<String> {
        let idx = de_bruijn_idx as usize;
        if idx < self.stack.len() {
            let pos = self.stack.len() - 1 - idx;
            self.stack[pos].name.clone()
        } else {
            None
        }
    }

    pub fn origin_to_path(&self, root_lvl: usize, steps: &[ProjectionStep]) -> Option<ProjectionPath> {
        if root_lvl < self.stack.len() {
            let canonical_idx = (self.stack.len() - 1 - root_lvl) as u32;
            Some(ProjectionPath {
                root: PathRoot::Var(canonical_idx),
                steps: steps.to_vec(),
            })
        } else {
            None
        }
    }

    pub fn resolve_all_canonical_paths(&self, path: &ProjectionPath) -> Vec<ProjectionPath> {
        match &path.root {
            PathRoot::Var(de_bruijn_idx) => {
                let idx = *de_bruijn_idx as usize;
                if idx < self.stack.len() {
                    let pos = self.stack.len() - 1 - idx;
                    if path.steps.len() == 1 {
                        if let ProjectionStep::Field(fname) = &path.steps[0] {
                            if let Some(fsum) = self.stack[pos].field_summaries.get(fname) {
                                let mut out = Vec::new();
                                for (rl, rs) in &fsum.origins {
                                    if let Some(p) = self.origin_to_path(*rl, rs) {
                                        out.push(p);
                                    }
                                }
                                if !out.is_empty() {
                                    return out;
                                }
                            }
                        }
                    }
                    let mut out = Vec::new();
                    for (root_lvl, base_steps) in &self.stack[pos].alias_origins {
                        if *root_lvl < self.stack.len() {
                            let canonical_idx = (self.stack.len() - 1 - *root_lvl) as u32;
                            let mut steps = base_steps.clone();
                            for s in &path.steps {
                                if steps.len() < MAX_ORIGIN_STEPS {
                                    steps.push(s.clone());
                                }
                            }
                            out.push(ProjectionPath {
                                root: PathRoot::Var(canonical_idx),
                                steps,
                            });
                        }
                    }
                    if !out.is_empty() {
                        return out;
                    }
                }
                vec![path.clone()]
            }
            PathRoot::Named(_) => vec![path.clone()],
        }
    }

    pub fn origin_is_imm_slice(
        &self,
        root_lvl: usize,
        steps: &[ProjectionStep],
        type_defs: &HashMap<String, Vec<(String, String)>>,
    ) -> bool {
        if root_lvl >= self.stack.len() {
            return false;
        }
        let st = &self.stack[root_lvl];
        if steps.is_empty() {
            st.tainted_imm_slice || st.slice_mutability == Some(false)
        } else if let Some(root_ty) = &st.type_name {
            matches!(
                resolve_projected_type(root_ty, steps, type_defs).and_then(parse_slice_type),
                Some((false, _))
            )
        } else {
            false
        }
    }

    pub fn origin_disallows_slice_write(
        &self,
        root_lvl: usize,
        steps: &[ProjectionStep],
        type_defs: &HashMap<String, Vec<(String, String)>>,
    ) -> bool {
        if root_lvl >= self.stack.len() {
            return false;
        }
        let st = &self.stack[root_lvl];
        if steps.is_empty() {
            st.tainted_imm_slice
                || st.slice_mutability == Some(false)
                || (st.slice_mutability.is_none() && !st.is_mut)
        } else if let Some(root_ty) = &st.type_name {
            match resolve_projected_type(root_ty, steps, type_defs).and_then(parse_slice_type) {
                Some((true, _)) => false,
                Some((false, _)) => true,
                None => !st.is_mut,
            }
        } else {
            !st.is_mut
        }
    }
    pub fn is_vec_slice_view_path(&self, path: &ProjectionPath) -> bool {
        match &path.root {
            PathRoot::Var(de_bruijn_idx) => {
                let idx = *de_bruijn_idx as usize;
                if idx < self.stack.len() {
                    let pos = self.stack.len() - 1 - idx;
                    self.stack[pos].is_vec_slice_view
                } else {
                    false
                }
            }
            PathRoot::Named(_) => false,
        }
    }
}

pub struct ExclusivityChecker<'a> {
    func_name: &'a str,
    func_signatures: &'a HashMap<String, Vec<bool>>, // fn_name -> param_is_mut
    func_slice_params: &'a HashMap<String, Vec<Option<bool>>>, // fn_name -> param_slice_mut
    func_mut_vec_params: Option<&'a HashMap<String, Vec<bool>>>, // fn_name -> param_is_mut_vec
    func_ret_slice: &'a HashMap<String, Option<bool>>, // fn_name -> ret_slice_mut
    func_ret_types: &'a HashMap<String, String>,     // fn_name -> clean ret_type
    type_defs: &'a HashMap<String, Vec<(String, String)>>,
    summary: ExclusivitySummary,
    record_metrics: bool,
}

impl<'a> ExclusivityChecker<'a> {
    pub fn new(
        func_name: &'a str,
        func_signatures: &'a HashMap<String, Vec<bool>>,
        func_slice_params: &'a HashMap<String, Vec<Option<bool>>>,
        func_ret_slice: &'a HashMap<String, Option<bool>>,
        func_ret_types: &'a HashMap<String, String>,
        type_defs: &'a HashMap<String, Vec<(String, String)>>,
    ) -> Self {
        Self {
            func_name,
            func_signatures,
            func_slice_params,
            func_mut_vec_params: None,
            func_ret_slice,
            func_ret_types,
            type_defs,
            summary: ExclusivitySummary::default(),
            record_metrics: true,
        }
    }

    pub fn with_mut_vec_params(
        mut self,
        func_mut_vec_params: &'a HashMap<String, Vec<bool>>,
    ) -> Self {
        self.func_mut_vec_params = Some(func_mut_vec_params);
        self
    }

    pub fn check_func(
        func: &WireFunc,
        func_signatures: &HashMap<String, Vec<bool>>,
        func_slice_params: &HashMap<String, Vec<Option<bool>>>,
        func_ret_slice: &HashMap<String, Option<bool>>,
        func_ret_types: &HashMap<String, String>,
        type_defs: &HashMap<String, Vec<(String, String)>>,
    ) -> Result<ExclusivitySummary, MemoryError> {
        Self::check_func_internal(
            func,
            func_signatures,
            func_slice_params,
            None,
            func_ret_slice,
            func_ret_types,
            type_defs,
        )
    }

    fn check_func_internal(
        func: &WireFunc,
        func_signatures: &HashMap<String, Vec<bool>>,
        func_slice_params: &HashMap<String, Vec<Option<bool>>>,
        func_mut_vec_params: Option<&HashMap<String, Vec<bool>>>,
        func_ret_slice: &HashMap<String, Option<bool>>,
        func_ret_types: &HashMap<String, String>,
        type_defs: &HashMap<String, Vec<(String, String)>>,
    ) -> Result<ExclusivitySummary, MemoryError> {
        let mut checker = ExclusivityChecker::new(
            &func.name,
            func_signatures,
            func_slice_params,
            func_ret_slice,
            func_ret_types,
            type_defs,
        );
        checker.func_mut_vec_params = func_mut_vec_params;
        let mut env = ExclusivityEnv::new();

        // Push parameters in de Bruijn order
        for (i, p_ty) in func.params.iter().enumerate() {
            let is_mut = is_param_mutable(p_ty);
            let slice_mut = parse_slice_type(p_ty).map(|(m, _)| m);
            let clean_ty = strip_region_ty(p_ty).to_string();
            env.push_param(is_mut, Some(format!("p_{i}")), slice_mut, Some(clean_ty));
        }

        checker.check_expr(&func.body, &mut env)?;
        checker.summary.functions_checked = 1;
        Ok(checker.summary)
    }

    fn build_ctor_summary(
        &self,
        ctor_name: &str,
        attrs: &[(String, String)],
        sub_summaries: Vec<ExprAliasSummary>,
    ) -> ExprAliasSummary {
        let clean_ctor = ctor_name.trim_start_matches("ctor_");
        let type_name = if clean_ctor.is_empty() || clean_ctor == "record" {
            None
        } else {
            Some(clean_ctor.to_string())
        };
        let mut field_summaries = BTreeMap::new();
        let attr_fields: Vec<&str> = attrs
            .iter()
            .filter_map(|(k, v)| (k == "field").then_some(v.as_str()))
            .collect();
        if attr_fields.len() == sub_summaries.len() && !attr_fields.is_empty() {
            for (fname, fsum) in attr_fields.into_iter().zip(sub_summaries) {
                field_summaries.insert(fname.to_string(), fsum);
            }
        } else if let Some(td_fields) = self.type_defs.get(clean_ctor) {
            for ((fname, _), fsum) in td_fields.iter().zip(sub_summaries) {
                field_summaries.insert(fname.clone(), fsum);
            }
        }
        ExprAliasSummary {
            origins: BTreeSet::new(),
            slice_mutability: None,
            tainted_imm_slice: false,
            is_vec_slice_view: false,
            invalidated_by: None,
            type_name,
            field_summaries,
        }
    }

    fn unpack_theta_step_summaries(
        &self,
        step_expr: &WireExpr,
        step_sum: &ExprAliasSummary,
        k: usize,
        env: &ExclusivityEnv,
    ) -> Vec<ExprAliasSummary> {
        if k == 0 {
            return Vec::new();
        }
        if k == 1 {
            return vec![step_sum.clone()];
        }
        if let WireExpr::DialectOp { dialect, op, args, .. } = step_expr {
            if dialect == "core" && op == "tuple" && args.len() == k {
                return args
                    .iter()
                    .map(|a| self.quick_expr_summary(a, env))
                    .collect();
            }
        }
        let mut out = vec![ExprAliasSummary::default(); k - 1];
        out.push(step_sum.clone());
        out
    }

    fn quick_expr_summary(&self, expr: &WireExpr, env: &ExclusivityEnv) -> ExprAliasSummary {
        match expr {
            WireExpr::Var(idx) | WireExpr::Dup(idx) => env.lookup_var_summary(*idx),
            WireExpr::FieldAccess(inner, field) => {
                self.quick_expr_summary(inner, env)
                    .project_field(field, self.type_defs)
            }
            WireExpr::Call(callee, args) => {
                let (base, _) = axiom_codec::wire::ast::split_generic_header(callee);
                if base == "vec_as_slice" {
                    let arg0_sum = args
                        .first()
                        .map(|a| self.quick_expr_summary(a, env))
                        .unwrap_or_default();
                    let ret_ty = arg0_sum
                        .type_name
                        .as_deref()
                        .and_then(|t| axiom_codec::v70::parse_vec_type(t).map(|(_, e)| format!("&[{e}]")));
                    return ExprAliasSummary {
                        origins: arg0_sum.origins,
                        slice_mutability: Some(false),
                        tainted_imm_slice: true,
                        is_vec_slice_view: true,
                        invalidated_by: None,
                        type_name: ret_ty,
                        field_summaries: BTreeMap::new(),
                    };
                }
                ExprAliasSummary::default()
            }
            WireExpr::Gamma(_, t_b, e_b) => self
                .quick_expr_summary(t_b, env)
                .join_with_types(&self.quick_expr_summary(e_b, env), self.type_defs, 0),
            WireExpr::Block(stmts) => stmts
                .last()
                .map(|last| self.quick_expr_summary(last, env))
                .unwrap_or_default(),
            _ => ExprAliasSummary::default(),
        }
    }

    fn check_expr(
        &mut self,
        expr: &WireExpr,
        env: &mut ExclusivityEnv,
    ) -> Result<ExprAliasSummary, MemoryError> {
        match expr {
            WireExpr::Var(idx) | WireExpr::Dup(idx) => {
                env.check_not_invalidated(*idx, self.func_name)?;
                Ok(env.lookup_var_summary(*idx))
            }
            WireExpr::Let(val, body) => {
                let val_sum = self.check_expr(val, env)?;
                env.push_with_summary(false, None, val_sum);
                let mut body_sum = self.check_expr(body, env)?;
                env.pop();
                body_sum.filter_depth(env.depth());
                Ok(body_sum)
            }
            WireExpr::LetMut(val, body) => {
                let val_sum = self.check_expr(val, env)?;
                env.push_with_summary(true, None, val_sum);
                let mut body_sum = self.check_expr(body, env)?;
                env.pop();
                body_sum.filter_depth(env.depth());
                Ok(body_sum)
            }
            WireExpr::AssignMut(idx, val, body) => {
                let val_sum = self.check_expr(val, env)?;

                // 1. Check target mutability (E0403)
                if !env.is_mutable(*idx) {
                    let var_name = env.get_name(*idx).unwrap_or_else(|| format!("v_{idx}"));
                    return Err(MemoryError::ImmutableMutation {
                        function_name: self.func_name.to_string(),
                        variable: var_name,
                        target_index: *idx,
                        site: format!("AssignMut({idx})"),
                        message: format!(
                            "Cannot assign to immutable variable '{idx}' in function '{}'. Variable was declared with 'let', not 'let mut'",
                            self.func_name
                        ),
                        actionable_guidance: Some("Declare variable with 'let mut' to permit in-place mutation".to_string()),
                    });
                }

                // 1b. Invalidate any active `vec_as_slice` views aliasing the overwritten target.
                let old_origins = env.lookup_var_summary(*idx).origins;
                env.invalidate_vec_slice_views(&old_origins, &format!("AssignMut({idx})"));

                // 2. Update slot alias origins & immutable-slice taint in place
                env.assign_slot_summary(*idx, val_sum);
                if self.record_metrics {
                    self.summary.assign_muts_verified += 1;
                }
                self.check_expr(body, env)
            }
            WireExpr::Call(callee, args) => {
                // Evaluate all arguments and capture their conservative alias/taint summaries
                let mut arg_summaries = Vec::with_capacity(args.len());
                for arg in args {
                    arg_summaries.push(self.check_expr(arg, env)?);
                }

                // Verify slice/Vec mutability & simultaneous arguments under Law of Exclusivity
                self.verify_call_exclusivity_with_env(callee, args, &arg_summaries, env)?;
                if self.record_metrics {
                    self.summary.call_sites_verified += 1;
                }

                // Invalidate any live `vec_as_slice` views whose backing `Vec` is mutated by this call
                if axiom_codec::v70::is_vec_mut_intrinsic(callee) {
                    if let Some(target_sum) = arg_summaries.first() {
                        env.invalidate_vec_slice_views(
                            &target_sum.origins,
                            &format!("Call({callee})"),
                        );
                    }
                } else if let Some(muts) = self.func_signatures.get(callee) {
                    for (i, is_mut_p) in muts.iter().enumerate() {
                        if *is_mut_p {
                            if let Some(arg_sum) = arg_summaries.get(i) {
                                env.invalidate_vec_slice_views(
                                    &arg_sum.origins,
                                    &format!("Call({callee}) arg_{i}"),
                                );
                            }
                        }
                    }
                }

                let (base_callee, _) = axiom_codec::wire::ast::split_generic_header(callee);
                if base_callee == "vec_as_slice" {
                    let origins = arg_summaries
                        .first()
                        .map(|s| s.origins.clone())
                        .unwrap_or_default();
                    let vec_elem = arg_summaries
                        .first()
                        .and_then(|s| s.type_name.as_deref())
                        .and_then(|t| axiom_codec::v70::parse_vec_type(t).map(|(_, e)| e));
                    let ret_ty =
                        axiom_codec::v70::resolve_v70_intrinsic_ret_type(callee, vec_elem.as_deref());
                    return Ok(ExprAliasSummary {
                        origins,
                        slice_mutability: Some(false),
                        tainted_imm_slice: true,
                        is_vec_slice_view: true,
                        invalidated_by: None,
                        type_name: ret_ty,
                        field_summaries: BTreeMap::new(),
                    });
                }

                if axiom_codec::v70::is_v70_intrinsic(callee) {
                    let vec_elem = arg_summaries
                        .first()
                        .and_then(|s| s.type_name.as_deref())
                        .and_then(|t| axiom_codec::v70::parse_vec_type(t).map(|(_, e)| e));
                    let ret_ty =
                        axiom_codec::v70::resolve_v70_intrinsic_ret_type(callee, vec_elem.as_deref());
                    let ret_slice = ret_ty.as_deref().and_then(parse_slice_type).map(|(m, _)| m);
                    return Ok(ExprAliasSummary {
                        origins: BTreeSet::new(),
                        slice_mutability: ret_slice,
                        tainted_imm_slice: ret_slice == Some(false),
                        is_vec_slice_view: false,
                        invalidated_by: None,
                        type_name: ret_ty,
                        field_summaries: BTreeMap::new(),
                    });
                }

                let ret_slice = self.func_ret_slice.get(callee).copied().flatten();
                let ret_ty = self.func_ret_types.get(callee).cloned();
                Ok(ExprAliasSummary {
                    origins: BTreeSet::new(),
                    slice_mutability: ret_slice,
                    tainted_imm_slice: ret_slice == Some(false),
                    is_vec_slice_view: false,
                    invalidated_by: None,
                    type_name: ret_ty,
                    field_summaries: BTreeMap::new(),
                })
            }
            WireExpr::Gamma(cond, then_b, else_b) => {
                self.check_expr(cond, env)?;
                // Branches are mutually exclusive in time; evaluate on isolated copies, then join!
                let mut then_env = env.clone();
                let then_sum = self.check_expr(then_b, &mut then_env)?;
                let mut else_env = env.clone();
                let else_sum = self.check_expr(else_b, &mut else_env)?;
                *env = then_env;
                env.join_from(&else_env, self.type_defs);
                Ok(then_sum.join_with_types(&else_sum, self.type_defs, 0))
            }
            WireExpr::Block(exprs) => {
                let mut last_sum = ExprAliasSummary::default();
                for e in exprs {
                    last_sum = self.check_expr(e, env)?;
                }
                Ok(last_sum)
            }
            WireExpr::FieldAccess(e, field) => {
                let inner = self.check_expr(e, env)?;
                Ok(inner.project_field(field, self.type_defs))
            }
            WireExpr::Ret(e) | WireExpr::RegionScope(_, e) => self.check_expr(e, env),
            WireExpr::Unary(_, e) => {
                self.check_expr(e, env)?;
                Ok(ExprAliasSummary::default())
            }
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                self.check_expr(l, env)?;
                self.check_expr(r, env)?;
                Ok(ExprAliasSummary::default())
            }
            WireExpr::RegionAlloc(_, ctor_name, args) | WireExpr::Reuse(_, ctor_name, args) => {
                let mut sub = Vec::with_capacity(args.len());
                for arg in args {
                    sub.push(self.check_expr(arg, env)?);
                }
                Ok(self.build_ctor_summary(ctor_name, &[], sub))
            }
            WireExpr::DialectOp {
                dialect,
                op,
                args,
                attrs,
            } => {
                if dialect == "core" && op == "theta" && args.len() >= 2 {
                    let k = args.len() - 2;
                    let outer_depth = env.depth();
                    let mut init_summaries = Vec::with_capacity(k);
                    for init_e in &args[..k] {
                        init_summaries.push(self.check_expr(init_e, env)?);
                    }
                    let mut fp_env = env.clone();
                    for init_sum in init_summaries {
                        fp_env.push_with_summary(true, None, init_sum);
                    }

                    // Converge conservative alias/taint fixed-point across loop iterations first
                    let prev_record = self.record_metrics;
                    self.record_metrics = false;
                    let max_iters = outer_depth + k + 4;
                    for _ in 0..max_iters {
                        let before = fp_env.clone();
                        let mut iter_env = fp_env.clone();
                        self.check_expr(&args[k], &mut iter_env)?;
                        let step_sum = self.check_expr(&args[k + 1], &mut iter_env)?;
                        let carrier_sums =
                            self.unpack_theta_step_summaries(&args[k + 1], &step_sum, k, &iter_env);
                        fp_env.join_from(&iter_env, self.type_defs);
                        for (ci, c_sum) in carrier_sums.iter().enumerate() {
                            fp_env.union_slot_summary(outer_depth + ci, c_sum, self.type_defs);
                        }
                        if fp_env == before {
                            break;
                        }
                    }
                    self.record_metrics = prev_record;

                    // Final verification pass at the fixed-point environment
                    let mut verify_env = fp_env.clone();
                    self.check_expr(&args[k], &mut verify_env)?;
                    let mut step_sum = self.check_expr(&args[k + 1], &mut verify_env)?;
                    let carrier_sums =
                        self.unpack_theta_step_summaries(&args[k + 1], &step_sum, k, &verify_env);
                    fp_env.join_from(&verify_env, self.type_defs);
                    for (ci, c_sum) in carrier_sums.iter().enumerate() {
                        fp_env.union_slot_summary(outer_depth + ci, c_sum, self.type_defs);
                    }

                    let mut exit_sum = if k > 0 {
                        fp_env.lookup_level_summary(outer_depth + k - 1)
                    } else {
                        step_sum.filter_depth(outer_depth);
                        step_sum
                    };
                    for _ in 0..k {
                        fp_env.pop();
                    }
                    env.join_from(&fp_env, self.type_defs);
                    exit_sum.filter_depth(outer_depth);
                    Ok(exit_sum)
                } else {
                    let mut sub_summaries = Vec::with_capacity(args.len());
                    for arg in args {
                        sub_summaries.push(self.check_expr(arg, env)?);
                    }
                    if dialect == "core" && op == "tuple" {
                        Ok(sub_summaries.pop().unwrap_or_default())
                    } else if dialect == "core"
                        && (op.starts_with("ctor_") || op == "record")
                    {
                        Ok(self.build_ctor_summary(op, attrs, sub_summaries))
                    } else {
                        Ok(ExprAliasSummary::default())
                    }
                }
            }
            WireExpr::FreeVar(_)
            | WireExpr::ConstU64(_)
            | WireExpr::ConstI64(_)
            | WireExpr::ConstF64(_)
            | WireExpr::ConstBool(_)
            | WireExpr::ConstUnit
            | WireExpr::StringLit(_)
            | WireExpr::Drop(_)
            | WireExpr::DropReuse(_) => Ok(ExprAliasSummary::default()),
        }
    }

    fn first_origin_var_info(
        summary: &ExprAliasSummary,
        fallback_expr: &WireExpr,
        env: &ExclusivityEnv,
    ) -> (u32, String) {
        if let Some((lvl, _)) = summary.origins.iter().next() {
            if *lvl < env.depth() {
                let idx = (env.depth() - 1 - *lvl) as u32;
                let name = env.get_name(idx).unwrap_or_else(|| format!("v_{idx}"));
                return (idx, name);
            }
        }
        if let Some(path) = Self::extract_projection_path(fallback_expr) {
            if let PathRoot::Var(idx) = path.root {
                let name = env.get_name(idx).unwrap_or_else(|| format!("v_{idx}"));
                return (idx, name);
            }
        }
        (0, "slice_expr".to_string())
    }

    fn verify_call_exclusivity_with_env(
        &mut self,
        callee: &str,
        args: &[WireExpr],
        arg_summaries: &[ExprAliasSummary],
        env: &ExclusivityEnv,
    ) -> Result<(), MemoryError> {
        // 1. Check built-in `slice_set_*` target mutability (E0403 on immutable `&[T]` slices)
        if is_slice_set_intrinsic(callee) {
            if let (Some(target_arg), Some(target_sum)) = (args.first(), arg_summaries.first()) {
                let origin_bad = target_sum
                    .origins
                    .iter()
                    .any(|(lvl, steps)| env.origin_disallows_slice_write(*lvl, steps, self.type_defs));
                let disallowed = target_sum.tainted_imm_slice
                    || target_sum.slice_mutability == Some(false)
                    || origin_bad
                    || (target_sum.origins.is_empty() && target_sum.slice_mutability != Some(true));
                if disallowed {
                    let (idx, var_name) = Self::first_origin_var_info(target_sum, target_arg, env);
                    return Err(MemoryError::ImmutableMutation {
                        function_name: self.func_name.to_string(),
                        variable: var_name,
                        target_index: idx,
                        site: format!("Call({callee})"),
                        message: format!(
                            "Cannot call mutable slice intrinsic '{callee}' on immutable slice '{idx}' in function '{}'. Parameter must be declared '&mut [T]'",
                            self.func_name
                        ),
                        actionable_guidance: Some(
                            "Change parameter type from '&[T]' to '&mut [T]' and declare effect 'mem'".to_string(),
                        ),
                    });
                }
            }

            // Emit Write records for EVERY may-alias origin of target slice `args[0]`
            let mut access_records = Vec::new();
            if let (Some(target_arg), Some(target_sum)) = (args.first(), arg_summaries.first()) {
                if !target_sum.origins.is_empty() {
                    for (lvl, steps) in &target_sum.origins {
                        if let Some(path) = env.origin_to_path(*lvl, steps) {
                            access_records.push(AccessRecord {
                                path,
                                kind: AccessKind::Write,
                                site: "arg_0".to_string(),
                                arg_index: Some(0),
                            });
                        }
                    }
                } else if let Some(path) = Self::extract_projection_path(target_arg) {
                    for cpath in env.resolve_all_canonical_paths(&path) {
                        access_records.push(AccessRecord {
                            path: cpath,
                            kind: AccessKind::Write,
                            site: "arg_0".to_string(),
                            arg_index: Some(0),
                        });
                    }
                }
            }
            for (i, arg) in args.iter().enumerate().skip(1) {
                let mut raw = Vec::new();
                Self::collect_intra_arg_accesses(arg, 0, i, false, &mut raw);
                for rec in raw {
                    if rec.kind == AccessKind::Write {
                        for cpath in env.resolve_all_canonical_paths(&rec.path) {
                            access_records.push(AccessRecord {
                                path: cpath,
                                kind: AccessKind::Write,
                                site: rec.site.clone(),
                                arg_index: rec.arg_index,
                            });
                        }
                    }
                }
            }
            Self::dedup_access_records(&mut access_records);
            return self.check_pairwise_records(callee, &access_records);
        }

        // 1b. Check built-in mutating `Vec<T>` intrinsics (`vec_push`, `vec_pop`, `vec_set`, `vec_clear`, `vec_reserve`)
        if axiom_codec::v70::is_vec_mut_intrinsic(callee) {
            if let (Some(target_arg), Some(target_sum)) = (args.first(), arg_summaries.first()) {
                let direct_imm = match target_arg {
                    WireExpr::Var(idx) | WireExpr::Dup(idx) => !env.is_mutable(*idx),
                    _ => false,
                };
                let origin_bad = target_sum
                    .origins
                    .iter()
                    .any(|(lvl, steps)| env.origin_disallows_vec_write(*lvl, steps, self.type_defs));
                let disallowed = direct_imm || origin_bad || target_sum.origins.is_empty();
                if disallowed {
                    let (idx, var_name) = Self::first_origin_var_info(target_sum, target_arg, env);
                    return Err(MemoryError::ImmutableMutation {
                        function_name: self.func_name.to_string(),
                        variable: var_name,
                        target_index: idx,
                        site: format!("Call({callee})"),
                        message: format!(
                            "Cannot call mutating Vec intrinsic '{callee}' on immutable binding '{idx}' in function '{}'. Binding must be 'let mut' or parameter 'mut Vec<T>'",
                            self.func_name
                        ),
                        actionable_guidance: Some(
                            "Declare the Vec binding as 'let mut' or parameter as 'mut Vec<T>'".to_string(),
                        ),
                    });
                }
            }

            let mut access_records = Vec::new();
            if let (Some(target_arg), Some(target_sum)) = (args.first(), arg_summaries.first()) {
                if !target_sum.origins.is_empty() {
                    for (lvl, steps) in &target_sum.origins {
                        if let Some(path) = env.origin_to_path(*lvl, steps) {
                            access_records.push(AccessRecord {
                                path,
                                kind: AccessKind::Write,
                                site: "arg_0".to_string(),
                                arg_index: Some(0),
                            });
                        }
                    }
                } else if let Some(path) = Self::extract_projection_path(target_arg) {
                    for cpath in env.resolve_all_canonical_paths(&path) {
                        access_records.push(AccessRecord {
                            path: cpath,
                            kind: AccessKind::Write,
                            site: "arg_0".to_string(),
                            arg_index: Some(0),
                        });
                    }
                }
            }
            for (i, arg) in args.iter().enumerate().skip(1) {
                let mut raw = Vec::new();
                Self::collect_intra_arg_accesses(arg, 0, i, false, &mut raw);
                for rec in raw {
                    let is_slice_view_borrow =
                        rec.site == "vec_as_slice" || env.is_vec_slice_view_path(&rec.path);
                    if rec.kind == AccessKind::Write || is_slice_view_borrow {
                        for cpath in env.resolve_all_canonical_paths(&rec.path) {
                            access_records.push(AccessRecord {
                                path: cpath,
                                kind: rec.kind,
                                site: rec.site.clone(),
                                arg_index: rec.arg_index,
                            });
                        }
                    }
                }
            }
            Self::dedup_access_records(&mut access_records);
            return self.check_pairwise_records(callee, &access_records);
        }

        // 2. Reject laundering an immutable `&[T]` slice or immutable `Vec<T>` into a callee `&mut [T]` / `mut Vec<T>` parameter (E0403)
        let param_muts = self.func_signatures.get(callee);
        let param_slices = self.func_slice_params.get(callee);
        let param_mut_vecs = self.func_mut_vec_params.and_then(|m| m.get(callee));
        if let Some(muts) = param_muts {
            for (i, arg) in args.iter().enumerate() {
                let is_mut_param = muts.get(i).copied().unwrap_or(false);
                let expects_mut_slice = param_slices
                    .and_then(|s| s.get(i).copied().flatten())
                    == Some(true);
                let expects_mut_vec = param_mut_vecs
                    .and_then(|v| v.get(i).copied())
                    .unwrap_or(false);
                if is_mut_param {
                    if let Some(arg_sum) = arg_summaries.get(i) {
                        let origin_imm = arg_sum
                            .origins
                            .iter()
                            .any(|(lvl, steps)| env.origin_is_imm_slice(*lvl, steps, self.type_defs));
                        let origin_disallowed = expects_mut_slice
                            && arg_sum.origins.iter().any(|(lvl, steps)| {
                                env.origin_disallows_slice_write(*lvl, steps, self.type_defs)
                            });
                        let imm_laundered = arg_sum.tainted_imm_slice
                            || arg_sum.slice_mutability == Some(false)
                            || origin_imm
                            || origin_disallowed
                            || (expects_mut_slice
                                && arg_sum.origins.is_empty()
                                && arg_sum.slice_mutability != Some(true));
                        if imm_laundered {
                            let (idx, var_name) = Self::first_origin_var_info(arg_sum, arg, env);
                            return Err(MemoryError::ImmutableMutation {
                                function_name: self.func_name.to_string(),
                                variable: var_name,
                                target_index: idx,
                                site: format!("Call({callee}) arg_{i}"),
                                message: format!(
                                    "Cannot pass immutable slice '{idx}' ('&[T]') to mutable parameter {i} of '{callee}' in function '{}'",
                                    self.func_name
                                ),
                                actionable_guidance: Some(
                                    "Declare caller slice parameter as '&mut [T]'".to_string(),
                                ),
                            });
                        }
                        if expects_mut_vec {
                            let direct_imm = match arg {
                                WireExpr::Var(idx) | WireExpr::Dup(idx) => !env.is_mutable(*idx),
                                _ => false,
                            };
                            let vec_origin_bad = arg_sum.origins.iter().any(|(lvl, steps)| {
                                env.origin_disallows_vec_write(*lvl, steps, self.type_defs)
                            });
                            if direct_imm || vec_origin_bad || arg_sum.origins.is_empty() {
                                let (idx, var_name) = Self::first_origin_var_info(arg_sum, arg, env);
                                return Err(MemoryError::ImmutableMutation {
                                    function_name: self.func_name.to_string(),
                                    variable: var_name,
                                    target_index: idx,
                                    site: format!("Call({callee}) arg_{i}"),
                                    message: format!(
                                        "Cannot pass immutable Vec '{idx}' to mutable parameter {i} ('mut Vec<T>') of '{callee}' in function '{}'",
                                        self.func_name
                                    ),
                                    actionable_guidance: Some(
                                        "Declare caller Vec binding as 'let mut' or parameter as 'mut Vec<T>'".to_string(),
                                    ),
                                });
                            }
                        }
                    }
                }
            }
        }

        // 3. Emit Write/Read records across ALL may-alias origins of every call argument
        let mut access_records = Vec::with_capacity(args.len() * 2);

        for (i, arg) in args.iter().enumerate() {
            let is_mut_param = param_muts
                .and_then(|muts| muts.get(i).copied())
                .unwrap_or(false);
            let top_kind = if is_mut_param {
                AccessKind::Write
            } else {
                AccessKind::Read
            };

            if let Some(arg_sum) = arg_summaries.get(i) {
                if !arg_sum.origins.is_empty() {
                    for (lvl, steps) in &arg_sum.origins {
                        if let Some(path) = env.origin_to_path(*lvl, steps) {
                            access_records.push(AccessRecord {
                                path,
                                kind: top_kind,
                                site: format!("arg_{i}"),
                                arg_index: Some(i),
                            });
                        }
                    }
                } else if is_mut_param {
                    if let Some(path) = Self::extract_projection_path(arg) {
                        for cpath in env.resolve_all_canonical_paths(&path) {
                            access_records.push(AccessRecord {
                                path: cpath,
                                kind: AccessKind::Write,
                                site: format!("arg_{i}"),
                                arg_index: Some(i),
                            });
                        }
                    }
                }
            }

            let mut raw = Vec::new();
            Self::collect_intra_arg_accesses(arg, 0, i, is_mut_param, &mut raw);
            for rec in raw {
                for cpath in env.resolve_all_canonical_paths(&rec.path) {
                    access_records.push(AccessRecord {
                        path: cpath,
                        kind: rec.kind,
                        site: rec.site.clone(),
                        arg_index: rec.arg_index,
                    });
                }
            }
        }

        Self::dedup_access_records(&mut access_records);
        self.check_pairwise_records(callee, &access_records)
    }

    fn dedup_access_records(records: &mut Vec<AccessRecord>) {
        let mut unique: Vec<AccessRecord> = Vec::with_capacity(records.len());
        for rec in records.drain(..) {
            if !unique.iter().any(|u| {
                u.arg_index == rec.arg_index && u.kind == rec.kind && u.path == rec.path
            }) {
                unique.push(rec);
            }
        }
        *records = unique;
    }

    fn check_pairwise_records(
        &mut self,
        callee: &str,
        access_records: &[AccessRecord],
    ) -> Result<(), MemoryError> {
        // Pairwise Law of Exclusivity verification across distinct concurrent arguments:
        for i in 0..access_records.len() {
            for j in (i + 1)..access_records.len() {
                let a1 = &access_records[i];
                let a2 = &access_records[j];

                if a1.arg_index == a2.arg_index {
                    continue;
                }

                // Conflict condition: at least one write access to non-disjoint paths
                if (a1.kind == AccessKind::Write || a2.kind == AccessKind::Write)
                    && a1.path.overlaps(&a2.path)
                {
                    return Err(MemoryError::ExclusivityViolation {
                        function_name: self.func_name.to_string(),
                        path1: a1.path.to_string(),
                        access1: a1.kind.to_string(),
                        path2: a2.path.to_string(),
                        access2: a2.kind.to_string(),
                        site: format!(
                            "Call({callee}) arguments {} and {}",
                            a1.arg_index.unwrap(),
                            a2.arg_index.unwrap()
                        ),
                        message: format!(
                            "Law of Exclusivity violation in '{}' during call to '{}': simultaneous {} access to '{}' and {} access to '{}' on overlapping projection paths",
                            self.func_name, callee, a1.kind, a1.path, a2.kind, a2.path
                        ),
                        actionable_guidance: Some(
                            "Ensure mutable projections do not overlap with concurrent argument accesses, or project to distinct record fields".to_string()
                        ),
                    });
                } else if a1.path.root == a2.path.root && a1.path.is_disjoint_from(&a2.path) {
                    self.summary.disjoint_projections_allowed += 1;
                }
            }
        }

        Ok(())
    }

    fn collect_intra_arg_accesses(
        expr: &WireExpr,
        binder_depth: u32,
        arg_idx: usize,
        skip_top_projection: bool,
        out: &mut Vec<AccessRecord>,
    ) {
        if !skip_top_projection {
            if let Some(mut path) = Self::extract_projection_path(expr) {
                let valid = match &mut path.root {
                    PathRoot::Var(v) => {
                        if *v >= binder_depth {
                            *v -= binder_depth;
                            true
                        } else {
                            false
                        }
                    }
                    PathRoot::Named(_) => true,
                };
                if valid {
                    out.push(AccessRecord {
                        path,
                        kind: AccessKind::Read,
                        site: format!("arg_{arg_idx}"),
                        arg_index: Some(arg_idx),
                    });
                }
                if let WireExpr::Block(stmts) = expr {
                    if stmts.len() > 1 {
                        for s in &stmts[..stmts.len() - 1] {
                            Self::collect_intra_arg_accesses(s, binder_depth, arg_idx, false, out);
                        }
                    }
                }
                return;
            }
        } else if let WireExpr::Block(stmts) = expr {
            if stmts.len() > 1 {
                for s in &stmts[..stmts.len() - 1] {
                    Self::collect_intra_arg_accesses(s, binder_depth, arg_idx, false, out);
                }
            }
            return;
        } else if matches!(expr, WireExpr::Var(_) | WireExpr::FreeVar(_) | WireExpr::FieldAccess(..)) {
            return;
        }

        match expr {
            WireExpr::AssignMut(idx, val, body) => {
                if *idx >= binder_depth {
                    out.push(AccessRecord {
                        path: ProjectionPath::new_var(*idx - binder_depth),
                        kind: AccessKind::Write,
                        site: format!("arg_{arg_idx}"),
                        arg_index: Some(arg_idx),
                    });
                }
                Self::collect_intra_arg_accesses(val, binder_depth, arg_idx, false, out);
                Self::collect_intra_arg_accesses(body, binder_depth, arg_idx, false, out);
            }
            WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
                Self::collect_intra_arg_accesses(val, binder_depth, arg_idx, false, out);
                Self::collect_intra_arg_accesses(body, binder_depth + 1, arg_idx, false, out);
            }
            WireExpr::Gamma(cond, then_b, else_b) => {
                Self::collect_intra_arg_accesses(cond, binder_depth, arg_idx, false, out);
                Self::collect_intra_arg_accesses(then_b, binder_depth, arg_idx, false, out);
                Self::collect_intra_arg_accesses(else_b, binder_depth, arg_idx, false, out);
            }
            WireExpr::Block(stmts) => {
                for s in stmts {
                    Self::collect_intra_arg_accesses(s, binder_depth, arg_idx, false, out);
                }
            }
            WireExpr::Call(sub_callee, sub_args) => {
                let (sub_base, _) = axiom_codec::wire::ast::split_generic_header(sub_callee);
                for (sub_i, a) in sub_args.iter().enumerate() {
                    if (is_slice_set_intrinsic(sub_callee)
                        || axiom_codec::v70::is_vec_mut_intrinsic(sub_callee))
                        && sub_i == 0
                    {
                        if let Some(mut path) = Self::extract_projection_path(a) {
                            let valid = match &mut path.root {
                                PathRoot::Var(v) => {
                                    if *v >= binder_depth {
                                        *v -= binder_depth;
                                        true
                                    } else {
                                        false
                                    }
                                }
                                PathRoot::Named(_) => true,
                            };
                            if valid {
                                out.push(AccessRecord {
                                    path,
                                    kind: AccessKind::Write,
                                    site: format!("arg_{arg_idx}"),
                                    arg_index: Some(arg_idx),
                                });
                            }
                        }
                    } else if sub_base == "vec_as_slice" && sub_i == 0 {
                        if let Some(mut path) = Self::extract_projection_path(a) {
                            let valid = match &mut path.root {
                                PathRoot::Var(v) => {
                                    if *v >= binder_depth {
                                        *v -= binder_depth;
                                        true
                                    } else {
                                        false
                                    }
                                }
                                PathRoot::Named(_) => true,
                            };
                            if valid {
                                out.push(AccessRecord {
                                    path,
                                    kind: AccessKind::Read,
                                    site: "vec_as_slice".to_string(),
                                    arg_index: Some(arg_idx),
                                });
                            }
                        }
                    }
                    Self::collect_intra_arg_accesses(a, binder_depth, arg_idx, false, out);
                }
            }
            WireExpr::RegionAlloc(_, _, sub_args) | WireExpr::Reuse(_, _, sub_args) => {
                for a in sub_args {
                    Self::collect_intra_arg_accesses(a, binder_depth, arg_idx, false, out);
                }
            }
            WireExpr::DialectOp { dialect, op, args: sub_args, .. } => {
                if dialect == "core" && op == "theta" && sub_args.len() >= 2 {
                    let n = sub_args.len();
                    let state_count = (n - 2) as u32;
                    for init in &sub_args[..n - 2] {
                        Self::collect_intra_arg_accesses(init, binder_depth, arg_idx, false, out);
                    }
                    for body_part in &sub_args[n - 2..] {
                        Self::collect_intra_arg_accesses(
                            body_part,
                            binder_depth + state_count,
                            arg_idx,
                            false,
                            out,
                        );
                    }
                } else {
                    for a in sub_args {
                        Self::collect_intra_arg_accesses(a, binder_depth, arg_idx, false, out);
                    }
                }
            }
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                Self::collect_intra_arg_accesses(l, binder_depth, arg_idx, false, out);
                Self::collect_intra_arg_accesses(r, binder_depth, arg_idx, false, out);
            }
            WireExpr::Unary(_, e)
            | WireExpr::Ret(e)
            | WireExpr::FieldAccess(e, _)
            | WireExpr::RegionScope(_, e) => {
                Self::collect_intra_arg_accesses(e, binder_depth, arg_idx, false, out);
            }
            WireExpr::Dup(idx) | WireExpr::Drop(idx) | WireExpr::DropReuse(idx) => {
                if *idx >= binder_depth {
                    let kind = if matches!(expr, WireExpr::Dup(_)) {
                        AccessKind::Read
                    } else {
                        AccessKind::Write
                    };
                    out.push(AccessRecord {
                        path: ProjectionPath::new_var(*idx - binder_depth),
                        kind,
                        site: format!("arg_{arg_idx}"),
                        arg_index: Some(arg_idx),
                    });
                }
            }
            WireExpr::Var(_)
            | WireExpr::FreeVar(_)
            | WireExpr::ConstU64(_)
            | WireExpr::ConstI64(_)
            | WireExpr::ConstF64(_)
            | WireExpr::ConstBool(_)
            | WireExpr::ConstUnit
            | WireExpr::StringLit(_) => {}
        }
    }

    pub fn extract_projection_path(expr: &WireExpr) -> Option<ProjectionPath> {
        match expr {
            WireExpr::Var(idx) => Some(ProjectionPath::new_var(*idx)),
            WireExpr::FreeVar(name) => Some(ProjectionPath::new_named(name.clone())),
            WireExpr::FieldAccess(inner, field) => {
                let mut path = Self::extract_projection_path(inner)?;
                path.steps.push(ProjectionStep::Field(field.clone()));
                Some(path)
            }
            WireExpr::Block(stmts) => {
                if let Some(last) = stmts.last() {
                    Self::extract_projection_path(last)
                } else {
                    None
                }
            }
            _ => None,
        }
    }
}

pub fn is_valid_slice_element_type(elem: &str) -> bool {
    matches!(
        elem,
        "u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64" | "f32" | "f64" | "bool"
    )
}

/// Parses a canonical v5.0 slice type (`"&[T]"` or `"&mut [T]"`), returning `Some((is_mut, elem_ty))`.
pub fn parse_slice_type(ty: &str) -> Option<(bool, &str)> {
    let clean = if ty.contains('@') {
        ty.split('@').next().unwrap_or(ty).trim()
    } else {
        ty.trim()
    };
    if let Some(elem) = clean.strip_prefix("&mut [").and_then(|s| s.strip_suffix(']')) {
        let elem = elem.trim();
        if is_valid_slice_element_type(elem) {
            return Some((true, elem));
        }
    }
    if let Some(elem) = clean.strip_prefix("&[").and_then(|s| s.strip_suffix(']')) {
        let elem = elem.trim();
        if is_valid_slice_element_type(elem) {
            return Some((false, elem));
        }
    }
    None
}

pub fn is_slice_type(ty: &str) -> bool {
    parse_slice_type(ty).is_some()
}

pub fn is_mut_slice_type(ty: &str) -> bool {
    matches!(parse_slice_type(ty), Some((true, _)))
}

pub fn is_imm_slice_type(ty: &str) -> bool {
    matches!(parse_slice_type(ty), Some((false, _)))
}

pub fn is_slice_read_intrinsic(callee: &str) -> bool {
    matches!(
        callee,
        "slice_len"
            | "slice_get_u64"
            | "slice_get_i64"
            | "slice_get_f64"
            | "slice_get_f32"
            | "slice_get_u8"
    )
}

pub fn is_slice_set_intrinsic(callee: &str) -> bool {
    matches!(
        callee,
        "slice_set_u64"
            | "slice_set_i64"
            | "slice_set_f64"
            | "slice_set_f32"
            | "slice_set_u8"
    )
}

pub fn builtin_slice_intrinsic_ret_type(callee: &str) -> Option<&'static str> {
    match callee {
        "slice_len" | "slice_get_u64" | "slice_get_u8" | "slice_set_u64" | "slice_set_u8" => {
            Some("u64")
        }
        "slice_get_i64" | "slice_set_i64" => Some("i64"),
        "slice_get_f64" | "slice_set_f64" => Some("f64"),
        "slice_get_f32" | "slice_set_f32" => Some("f32"),
        _ => None,
    }
}

pub fn is_param_mutable(param_type: &str) -> bool {
    let trimmed = param_type.trim();
    trimmed.starts_with("mut ")
        || trimmed.starts_with("&mut ")
        || trimmed == "mut"
        || is_mut_slice_type(trimmed)
}

pub fn check_mvs_exclusivity(module: &WireModule) -> Result<ExclusivitySummary, MemoryError> {
    let mut signatures: HashMap<String, Vec<bool>> = HashMap::new();
    for builtin_set in [
        "slice_set_u64",
        "slice_set_i64",
        "slice_set_f64",
        "slice_set_f32",
        "slice_set_u8",
    ] {
        signatures.insert(builtin_set.to_string(), vec![true, false, false]);
    }
    signatures.insert("slice_len".to_string(), vec![false]);
    for builtin_get in [
        "slice_get_u64",
        "slice_get_i64",
        "slice_get_f64",
        "slice_get_f32",
        "slice_get_u8",
    ] {
        signatures.insert(builtin_get.to_string(), vec![false, false]);
    }

    let mut slice_params: HashMap<String, Vec<Option<bool>>> = HashMap::new();
    let mut mut_vec_params: HashMap<String, Vec<bool>> = HashMap::new();
    let mut ret_slices: HashMap<String, Option<bool>> = HashMap::new();
    let mut ret_types: HashMap<String, String> = HashMap::new();
    let mut type_defs: HashMap<String, Vec<(String, String)>> = HashMap::new();

    // Pass 0: Build TypeDef field index + function parameter mutability & slice/Vec descriptor index
    for decl in &module.decls {
        match decl {
            WireDecl::TypeDef { name, fields } => {
                type_defs.insert(name.clone(), fields.clone());
            }
            WireDecl::Func(f) => {
                let muts: Vec<bool> = f.params.iter().map(|p| is_param_mutable(p)).collect();
                let s_params: Vec<Option<bool>> = f
                    .params
                    .iter()
                    .map(|p| parse_slice_type(p).map(|(m, _)| m))
                    .collect();
                let mv_params: Vec<bool> = f
                    .params
                    .iter()
                    .map(|p| axiom_codec::v70::is_mut_vec_type(p))
                    .collect();
                let s_ret = parse_slice_type(&f.ret_type).map(|(m, _)| m);
                signatures.insert(f.name.clone(), muts);
                slice_params.insert(f.name.clone(), s_params);
                mut_vec_params.insert(f.name.clone(), mv_params);
                ret_slices.insert(f.name.clone(), s_ret);
                ret_types.insert(f.name.clone(), strip_region_ty(&f.ret_type).to_string());
            }
            _ => {}
        }
    }

    let mut total_summary = ExclusivitySummary::default();

    for decl in &module.decls {
        if let WireDecl::Func(f) = decl {
            let summary = ExclusivityChecker::check_func_internal(
                f,
                &signatures,
                &slice_params,
                Some(&mut_vec_params),
                &ret_slices,
                &ret_types,
                &type_defs,
            )?;
            total_summary.functions_checked += summary.functions_checked;
            total_summary.call_sites_verified += summary.call_sites_verified;
            total_summary.assign_muts_verified += summary.assign_muts_verified;
            total_summary.disjoint_projections_allowed += summary.disjoint_projections_allowed;
        }
    }

    Ok(total_summary)
}

pub use axiom_codec::v70::{
    is_mut_vec_type, is_owned_collection_type, is_str_type, is_vec_mut_intrinsic,
    is_vec_read_intrinsic, is_vec_type,
};
