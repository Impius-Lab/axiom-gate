#![forbid(unsafe_code)]

use crate::error::VerificationError;
use crate::tier1::smt::parse_z3_model;
use crate::tier1::vcgen::{
    collect_formula_uf_decls, emit_intrinsic_uf_ground_axioms, formula_has_float_ops,
    infer_term_sort, serialize_formula, DijkstraWpEngine, SmtLogic, SmtSort, SymFormula, SymTerm,
    RECORD_TAG_PREFIX, SLICE_TAG_PREFIX, STRUCT_TAG_PREFIX, STR_TAG_PREFIX, VEC_TAG_PREFIX,
};
use crate::tier1::{SmtVerdict, Z3Config, Z3ProcessDriver};
use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::time::{Duration, Instant};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TotalityStatus {
    TriviallyTotalAcyclic,
    ProvenTotalWithMetric {
        metric: String,
        solver_verdict: String,
    },
    NonTerminatingRefuted {
        metric: String,
        counterexample: Option<String>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FunctionTotalityReport {
    pub is_pure: bool,
    pub is_recursive: bool,
    pub status: TotalityStatus,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct TotalitySummary {
    pub functions: BTreeMap<String, FunctionTotalityReport>,
    pub recursive_cycles_detected: usize,
    pub duration_us: u64,
}

pub trait TotalityChecker {
    fn check_totality(&self, module: &WireModule) -> Result<TotalitySummary, VerificationError>;
}

/// Directed call graph across all function declarations (including `mutual` blocks) in a `WireModule`.
#[derive(Debug, Clone)]
pub struct ModuleCallGraph<'a> {
    pub functions: BTreeMap<String, &'a WireFunc>,
    pub edges: BTreeMap<String, BTreeSet<String>>,
    pub self_loops: BTreeSet<String>,
}

impl<'a> ModuleCallGraph<'a> {
    pub fn build(module: &'a WireModule) -> Self {
        let mut functions = BTreeMap::new();

        for decl in &module.decls {
            if let WireDecl::Func(f) = decl {
                functions.insert(f.name.clone(), f);
            }
        }

        let mut edges = BTreeMap::new();
        let mut self_loops = BTreeSet::new();

        for (name, func) in &functions {
            let mut calls = HashSet::new();
            SmtTotalityChecker::collect_calls(&func.body, &mut calls);

            let mut callee_set = BTreeSet::new();
            for callee in calls {
                if callee == *name {
                    self_loops.insert(name.clone());
                }
                if functions.contains_key(&callee) {
                    callee_set.insert(callee);
                }
            }
            edges.insert(name.clone(), callee_set);
        }

        Self {
            functions,
            edges,
            self_loops,
        }
    }

    pub fn compute_sccs(&self) -> Vec<Vec<String>> {
        struct TarjanState {
            index: usize,
            indices: BTreeMap<String, usize>,
            lowlink: BTreeMap<String, usize>,
            on_stack: BTreeSet<String>,
            stack: Vec<String>,
            sccs: Vec<Vec<String>>,
        }

        fn strongconnect(
            u: &str,
            edges: &BTreeMap<String, BTreeSet<String>>,
            state: &mut TarjanState,
        ) {
            state.indices.insert(u.to_string(), state.index);
            state.lowlink.insert(u.to_string(), state.index);
            state.index += 1;
            state.stack.push(u.to_string());
            state.on_stack.insert(u.to_string());

            if let Some(callees) = edges.get(u) {
                for v in callees {
                    if !state.indices.contains_key(v) {
                        strongconnect(v, edges, state);
                        let v_low = state.lowlink[v];
                        let u_low = state.lowlink.get_mut(u).unwrap();
                        *u_low = (*u_low).min(v_low);
                    } else if state.on_stack.contains(v) {
                        let v_index = state.indices[v];
                        let u_low = state.lowlink.get_mut(u).unwrap();
                        *u_low = (*u_low).min(v_index);
                    }
                }
            }

            if state.lowlink[u] == state.indices[u] {
                let mut scc = Vec::new();
                while let Some(w) = state.stack.pop() {
                    state.on_stack.remove(&w);
                    let done = w == u;
                    scc.push(w);
                    if done {
                        break;
                    }
                }
                scc.sort();
                state.sccs.push(scc);
            }
        }

        let mut state = TarjanState {
            index: 0,
            indices: BTreeMap::new(),
            lowlink: BTreeMap::new(),
            on_stack: BTreeSet::new(),
            stack: Vec::new(),
            sccs: Vec::new(),
        };

        for node in self.functions.keys() {
            if !state.indices.contains_key(node) {
                strongconnect(node, &self.edges, &mut state);
            }
        }

        state.sccs
    }
}

#[derive(Clone)]
struct SymbolicCallSite {
    callee: String,
    path_formula: SymFormula,
    arg_terms: Vec<Option<SymTerm>>,
    raw_arg_count: usize,
    extra_decls: Vec<(String, SmtSort)>,
}

#[derive(Clone)]
struct ThetaLoopSite {
    path_formula: SymFormula,
    sym_env: Vec<SymTerm>,
    extra_decls: Vec<(String, SmtSort)>,
    args: Vec<WireExpr>,
}

pub struct SmtTotalityChecker {
    z3_path: Option<PathBuf>,
    timeout_ms: u64,
    driver: Mutex<Option<Z3ProcessDriver>>,
}

impl Default for SmtTotalityChecker {
    fn default() -> Self {
        Self::new()
    }
}

type PreparedFuncContext = (
    Vec<(String, SmtSort)>,
    SymFormula,
    Vec<SymbolicCallSite>,
    Vec<ThetaLoopSite>,
);

impl SmtTotalityChecker {
    pub fn new() -> Self {
        Self {
            z3_path: Self::discover_z3(),
            timeout_ms: 2000,
            driver: Mutex::new(None),
        }
    }

    pub fn with_z3_path(mut self, path: PathBuf) -> Self {
        self.z3_path = Some(path);
        if let Ok(mut guard) = self.driver.lock() {
            *guard = None;
        }
        self
    }

    pub fn with_timeout_ms(mut self, timeout_ms: u64) -> Self {
        self.timeout_ms = timeout_ms;
        if let Ok(mut guard) = self.driver.lock() {
            *guard = None;
        }
        self
    }

    pub fn discover_z3() -> Option<PathBuf> {
        if let Ok(p) = std::env::var("AXIOM_Z3_PATH") {
            let pb = PathBuf::from(p);
            if pb.is_file() {
                return Some(pb);
            }
        }

        let mut search_roots = Vec::new();
        if let Ok(cd) = std::env::current_dir() {
            search_roots.push(cd);
        }
        if let Ok(md) = std::env::var("CARGO_MANIFEST_DIR") {
            search_roots.push(PathBuf::from(md));
        }

        for root in &search_roots {
            let mut curr = Some(root.as_path());
            for _ in 0..6 {
                if let Some(dir) = curr {
                    let candidates = [
                        dir.join("experiments/.venv/bin/z3.exe"),
                        dir.join("experiments/.venv/Scripts/z3.exe"),
                        dir.join("experiments/.venv/bin/z3"),
                        dir.join(".venv/bin/z3.exe"),
                        dir.join(".venv/Scripts/z3.exe"),
                        dir.join(".venv/bin/z3"),
                    ];
                    for c in &candidates {
                        if c.is_file() {
                            return Some(c.clone());
                        }
                    }
                    curr = dir.parent();
                } else {
                    break;
                }
            }
        }

        if Command::new("z3").arg("-version").output().is_ok() {
            return Some(PathBuf::from("z3"));
        }
        None
    }

    pub fn collect_calls(expr: &WireExpr, calls: &mut HashSet<String>) {
        match expr {
            WireExpr::Call(callee, args) => {
                if callee != "extern_import" {
                    calls.insert(callee.clone());
                }
                for a in args {
                    Self::collect_calls(a, calls);
                }
            }
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                Self::collect_calls(l, calls);
                Self::collect_calls(r, calls);
            }
            WireExpr::Unary(_, inner)
            | WireExpr::Ret(inner)
            | WireExpr::FieldAccess(inner, _)
            | WireExpr::RegionScope(_, inner) => {
                Self::collect_calls(inner, calls);
            }
            WireExpr::Block(exprs) => {
                for e in exprs {
                    Self::collect_calls(e, calls);
                }
            }
            WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
                Self::collect_calls(val, calls);
                Self::collect_calls(body, calls);
            }
            WireExpr::AssignMut(_, val, body) => {
                Self::collect_calls(val, calls);
                Self::collect_calls(body, calls);
            }
            WireExpr::Gamma(cond, then_b, else_b) => {
                Self::collect_calls(cond, calls);
                Self::collect_calls(then_b, calls);
                Self::collect_calls(else_b, calls);
            }
            WireExpr::RegionAlloc(_, _, args)
            | WireExpr::Reuse(_, _, args)
            | WireExpr::DialectOp { args, .. } => {
                for a in args {
                    Self::collect_calls(a, calls);
                }
            }
            _ => {}
        }
    }

    fn has_terminal_arm_scc(expr: &WireExpr, scc_targets: &BTreeSet<String>) -> bool {
        match expr {
            WireExpr::Gamma(_cond, then_b, else_b) => {
                Self::has_terminal_arm_scc(then_b, scc_targets)
                    || Self::has_terminal_arm_scc(else_b, scc_targets)
            }
            WireExpr::Call(callee, args) => {
                if scc_targets.contains(callee) {
                    false
                } else {
                    args.iter()
                        .all(|a| Self::has_terminal_arm_scc(a, scc_targets))
                }
            }
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                Self::has_terminal_arm_scc(l, scc_targets)
                    && Self::has_terminal_arm_scc(r, scc_targets)
            }
            WireExpr::Let(val, body)
            | WireExpr::LetMut(val, body)
            | WireExpr::AssignMut(_, val, body) => {
                Self::has_terminal_arm_scc(val, scc_targets)
                    && Self::has_terminal_arm_scc(body, scc_targets)
            }
            WireExpr::Block(exprs) => {
                for e in exprs {
                    if let WireExpr::Ret(inner) = e {
                        return Self::has_terminal_arm_scc(inner, scc_targets);
                    }
                    if !Self::has_terminal_arm_scc(e, scc_targets) {
                        return false;
                    }
                }
                true
            }
            WireExpr::Ret(inner)
            | WireExpr::Unary(_, inner)
            | WireExpr::FieldAccess(inner, _)
            | WireExpr::RegionScope(_, inner) => Self::has_terminal_arm_scc(inner, scc_targets),
            WireExpr::RegionAlloc(_, _, args)
            | WireExpr::Reuse(_, _, args)
            | WireExpr::DialectOp { args, .. } => args
                .iter()
                .all(|a| Self::has_terminal_arm_scc(a, scc_targets)),
            _ => true,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn collect_symbolic_sites(
        expr: &WireExpr,
        scc_targets: &BTreeSet<String>,
        engine: &DijkstraWpEngine,
        sym_env: &mut Vec<SymTerm>,
        extra_decls: &mut Vec<(String, SmtSort)>,
        tmp_counter: &mut usize,
        path_formula: &SymFormula,
        call_sites: &mut Vec<SymbolicCallSite>,
        theta_sites: &mut Vec<ThetaLoopSite>,
    ) {
        match expr {
            WireExpr::Call(name, args) => {
                for a in args {
                    Self::collect_symbolic_sites(
                        a,
                        scc_targets,
                        engine,
                        sym_env,
                        extra_decls,
                        tmp_counter,
                        path_formula,
                        call_sites,
                        theta_sites,
                    );
                }
                if scc_targets.contains(name) {
                    let mut leaf_terms = Vec::new();
                    let mut all_ok = true;
                    for a in args {
                        match engine.sym_expr_to_term(a, sym_env, None) {
                            Ok(t) => {
                                let mut sub = Vec::new();
                                DijkstraWpEngine::flatten_state_leaves(&t, &mut sub);
                                leaf_terms.extend(sub.into_iter().map(Some));
                            }
                            Err(_) => {
                                all_ok = false;
                                leaf_terms.push(None);
                            }
                        }
                    }
                    if !all_ok && leaf_terms.is_empty() {
                        leaf_terms.push(None);
                    }
                    call_sites.push(SymbolicCallSite {
                        callee: name.clone(),
                        path_formula: path_formula.clone(),
                        arg_terms: leaf_terms,
                        raw_arg_count: args.len(),
                        extra_decls: extra_decls.clone(),
                    });
                }
            }
            WireExpr::Gamma(cond, then_b, else_b) => {
                Self::collect_symbolic_sites(
                    cond,
                    scc_targets,
                    engine,
                    sym_env,
                    extra_decls,
                    tmp_counter,
                    path_formula,
                    call_sites,
                    theta_sites,
                );
                let (then_path, else_path) = match engine.sym_expr_to_formula(cond, sym_env, None) {
                    Ok(cf) => (
                        path_formula.clone().and(cf.clone()),
                        path_formula.clone().and(SymFormula::Not(Box::new(cf))),
                    ),
                    Err(_) => (path_formula.clone(), path_formula.clone()),
                };
                Self::collect_symbolic_sites(
                    then_b,
                    scc_targets,
                    engine,
                    sym_env,
                    extra_decls,
                    tmp_counter,
                    &then_path,
                    call_sites,
                    theta_sites,
                );
                Self::collect_symbolic_sites(
                    else_b,
                    scc_targets,
                    engine,
                    sym_env,
                    extra_decls,
                    tmp_counter,
                    &else_path,
                    call_sites,
                    theta_sites,
                );
            }
            WireExpr::Let(val, body) | WireExpr::LetMut(val, body) => {
                Self::collect_symbolic_sites(
                    val,
                    scc_targets,
                    engine,
                    sym_env,
                    extra_decls,
                    tmp_counter,
                    path_formula,
                    call_sites,
                    theta_sites,
                );
                let pushed_decls_len = extra_decls.len();
                let bound_sym = match engine.sym_expr_to_term(val, sym_env, None) {
                    Ok(t) => t,
                    Err(_) => {
                        let name = format!("__tot_tmp_{}", *tmp_counter);
                        *tmp_counter += 1;
                        let sort = SmtSort::SignedBitVec(64);
                        extra_decls.push((name.clone(), sort));
                        SymTerm::Var(name, sort)
                    }
                };
                sym_env.push(bound_sym);
                Self::collect_symbolic_sites(
                    body,
                    scc_targets,
                    engine,
                    sym_env,
                    extra_decls,
                    tmp_counter,
                    path_formula,
                    call_sites,
                    theta_sites,
                );
                sym_env.pop();
                extra_decls.truncate(pushed_decls_len);
            }
            WireExpr::AssignMut(target, val, body) => {
                Self::collect_symbolic_sites(
                    val,
                    scc_targets,
                    engine,
                    sym_env,
                    extra_decls,
                    tmp_counter,
                    path_formula,
                    call_sites,
                    theta_sites,
                );
                let pushed_decls_len = extra_decls.len();
                let t_idx = *target as usize;
                let saved = if t_idx < sym_env.len() {
                    let pos = sym_env.len() - 1 - t_idx;
                    let new_sym = match engine.sym_expr_to_term(val, sym_env, None) {
                        Ok(t) => t,
                        Err(_) => {
                            let name = format!("__tot_mut_{}", *tmp_counter);
                            *tmp_counter += 1;
                            Self::fresh_symbolic_state_for_term(
                                engine,
                                &sym_env[pos],
                                &name,
                                extra_decls,
                            )
                        }
                    };
                    let prev = std::mem::replace(&mut sym_env[pos], new_sym);
                    Some((pos, prev))
                } else {
                    None
                };
                Self::collect_symbolic_sites(
                    body,
                    scc_targets,
                    engine,
                    sym_env,
                    extra_decls,
                    tmp_counter,
                    path_formula,
                    call_sites,
                    theta_sites,
                );
                if let Some((pos, prev)) = saved {
                    sym_env[pos] = prev;
                }
                extra_decls.truncate(pushed_decls_len);
            }
            WireExpr::Block(exprs) => {
                for e in exprs {
                    Self::collect_symbolic_sites(
                        e,
                        scc_targets,
                        engine,
                        sym_env,
                        extra_decls,
                        tmp_counter,
                        path_formula,
                        call_sites,
                        theta_sites,
                    );
                    if matches!(e, WireExpr::Ret(_)) {
                        break;
                    }
                }
            }
            WireExpr::DialectOp {
                dialect, op, args, ..
            } => {
                if dialect == "core" && op == "theta" {
                    theta_sites.push(ThetaLoopSite {
                        path_formula: path_formula.clone(),
                        sym_env: sym_env.clone(),
                        extra_decls: extra_decls.clone(),
                        args: args.clone(),
                    });
                    if args.len() >= 2 {
                        let n = args.len();
                        for init in &args[..n - 2] {
                            Self::collect_symbolic_sites(
                                init,
                                scc_targets,
                                engine,
                                sym_env,
                                extra_decls,
                                tmp_counter,
                                path_formula,
                                call_sites,
                                theta_sites,
                            );
                        }
                        let base_env_len = sym_env.len();
                        let base_decls_len = extra_decls.len();
                        let k_carriers = n - 2;
                        let cond_e = &args[n - 2];
                        let step_e = &args[n - 1];
                        let mut mut_outer = BTreeSet::new();
                        DijkstraWpEngine::collect_theta_mutated_outer_positions(
                            step_e,
                            base_env_len,
                            k_carriers,
                            &mut mut_outer,
                        );
                        let mut saved_outer = Vec::new();
                        for pos in mut_outer {
                            let mname = format!("__theta_mut_inner_{}", *tmp_counter);
                            *tmp_counter += 1;
                            let fresh = Self::fresh_symbolic_state_for_term(
                                engine,
                                &sym_env[pos],
                                &mname,
                                extra_decls,
                            );
                            let prev = std::mem::replace(&mut sym_env[pos], fresh);
                            saved_outer.push((pos, prev));
                        }
                        for init in &args[..n - 2] {
                            let vname = format!("__theta_inner_{}", *tmp_counter);
                            *tmp_counter += 1;
                            let fresh = match engine.sym_expr_to_term(
                                init,
                                &sym_env[..base_env_len],
                                None,
                            ) {
                                Ok(init_t) => Self::fresh_symbolic_state_for_term(
                                    engine,
                                    &init_t,
                                    &vname,
                                    extra_decls,
                                ),
                                Err(_) => {
                                    let sort = SmtSort::SignedBitVec(64);
                                    extra_decls.push((vname.clone(), sort));
                                    SymTerm::Var(vname, sort)
                                }
                            };
                            sym_env.push(fresh);
                        }
                        Self::collect_symbolic_sites(
                            cond_e,
                            scc_targets,
                            engine,
                            sym_env,
                            extra_decls,
                            tmp_counter,
                            path_formula,
                            call_sites,
                            theta_sites,
                        );
                        let loop_path = match engine.sym_expr_to_formula(cond_e, sym_env, None) {
                            Ok(cf) => path_formula.clone().and(cf),
                            Err(_) => path_formula.clone(),
                        };
                        Self::collect_symbolic_sites(
                            step_e,
                            scc_targets,
                            engine,
                            sym_env,
                            extra_decls,
                            tmp_counter,
                            &loop_path,
                            call_sites,
                            theta_sites,
                        );
                        sym_env.truncate(base_env_len);
                        for (pos, prev) in saved_outer {
                            sym_env[pos] = prev;
                        }
                        extra_decls.truncate(base_decls_len);
                    }
                } else {
                    for a in args {
                        Self::collect_symbolic_sites(
                            a,
                            scc_targets,
                            engine,
                            sym_env,
                            extra_decls,
                            tmp_counter,
                            path_formula,
                            call_sites,
                            theta_sites,
                        );
                    }
                }
            }
            WireExpr::Add(l, r)
            | WireExpr::Sub(l, r)
            | WireExpr::Mul(l, r)
            | WireExpr::Le(l, r)
            | WireExpr::Eq(l, r)
            | WireExpr::Binary(_, l, r) => {
                Self::collect_symbolic_sites(
                    l,
                    scc_targets,
                    engine,
                    sym_env,
                    extra_decls,
                    tmp_counter,
                    path_formula,
                    call_sites,
                    theta_sites,
                );
                Self::collect_symbolic_sites(
                    r,
                    scc_targets,
                    engine,
                    sym_env,
                    extra_decls,
                    tmp_counter,
                    path_formula,
                    call_sites,
                    theta_sites,
                );
            }
            WireExpr::Unary(_, inner)
            | WireExpr::Ret(inner)
            | WireExpr::FieldAccess(inner, _)
            | WireExpr::RegionScope(_, inner) => {
                Self::collect_symbolic_sites(
                    inner,
                    scc_targets,
                    engine,
                    sym_env,
                    extra_decls,
                    tmp_counter,
                    path_formula,
                    call_sites,
                    theta_sites,
                );
            }
            WireExpr::RegionAlloc(_, _, args) | WireExpr::Reuse(_, _, args) => {
                for a in args {
                    Self::collect_symbolic_sites(
                        a,
                        scc_targets,
                        engine,
                        sym_env,
                        extra_decls,
                        tmp_counter,
                        path_formula,
                        call_sites,
                        theta_sites,
                    );
                }
            }
            _ => {}
        }
    }

    pub fn query_z3_verdict(&self, smt_script: &str) -> Result<SmtVerdict, VerificationError> {
        let mut guard = self.driver.lock().map_err(|_| VerificationError::SmtError {
            solver: "z3".into(),
            details: "Failed to acquire lock on persistent Z3 driver".into(),
        })?;

        if guard.is_none() {
            let config = Z3Config {
                custom_binary_path: self.z3_path.clone(),
                timeout_ms: self.timeout_ms,
                ..Default::default()
            };
            if let Ok(driver) = Z3ProcessDriver::new(config) {
                *guard = Some(driver);
            }
        }

        if let Some(drv) = guard.as_mut() {
            match drv.check_sat_raw_script(smt_script) {
                Ok(v) => Ok(v),
                Err(e) => {
                    *guard = None;
                    Err(VerificationError::SmtError {
                        solver: "z3".into(),
                        details: format!("Persistent Z3 driver error: {e}"),
                    })
                }
            }
        } else {
            let raw_out = self.query_z3_oneshot(smt_script)?;
            if raw_out.starts_with("unsat") {
                Ok(SmtVerdict::Unsat)
            } else if raw_out.starts_with("sat") {
                let model = parse_z3_model(&raw_out).unwrap_or_default();
                Ok(SmtVerdict::Sat(model))
            } else {
                Ok(SmtVerdict::Unknown { reason: raw_out })
            }
        }
    }

    pub fn query_z3_oneshot(&self, smt_script: &str) -> Result<String, VerificationError> {
        let z3_bin = self
            .z3_path
            .as_ref()
            .ok_or_else(|| VerificationError::SmtError {
                solver: "z3".into(),
                details: "Z3 binary not found. Set AXIOM_Z3_PATH or ensure experiments/.venv/bin/z3.exe exists".into(),
            })?;

        let mut child = Command::new(z3_bin)
            .arg("-in")
            .arg("-smt2")
            .arg(format!("-t:{}", self.timeout_ms))
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .map_err(|e| VerificationError::SmtError {
                solver: "z3".into(),
                details: format!("Failed to spawn Z3 process: {e}"),
            })?;

        if let Some(mut stdin) = child.stdin.take() {
            stdin
                .write_all(smt_script.as_bytes())
                .map_err(|e| VerificationError::SmtError {
                    solver: "z3".into(),
                    details: format!("Failed to write SMT script to Z3 stdin: {e}"),
                })?;
        }

        let deadline = Instant::now() + Duration::from_millis(self.timeout_ms.saturating_add(1000));
        loop {
            match child.try_wait() {
                Ok(Some(_)) => break,
                Ok(None) => {
                    if Instant::now() >= deadline {
                        let _ = child.kill();
                        let _ = child.wait();
                        return Err(VerificationError::SmtError {
                            solver: "z3".into(),
                            details: format!("Z3 oneshot query timed out after {} ms", self.timeout_ms),
                        });
                    }
                    std::thread::sleep(Duration::from_millis(5));
                }
                Err(e) => {
                    let _ = child.kill();
                    return Err(VerificationError::SmtError {
                        solver: "z3".into(),
                        details: format!("Failed while waiting for Z3 process: {e}"),
                    });
                }
            }
        }

        let output = child
            .wait_with_output()
            .map_err(|e| VerificationError::SmtError {
                solver: "z3".into(),
                details: format!("Failed to read Z3 output: {e}"),
            })?;

        Ok(String::from_utf8_lossy(&output.stdout).trim().to_string())
    }

    pub fn query_z3(&self, smt_script: &str) -> Result<String, VerificationError> {
        match self.query_z3_verdict(smt_script)? {
            SmtVerdict::Unsat => Ok("unsat".to_string()),
            SmtVerdict::Sat(model) => {
                let model_str = model
                    .assignments
                    .iter()
                    .map(|(k, v)| format!("(define-fun {k} () Int {v})"))
                    .collect::<Vec<_>>()
                    .join("\n  ");
                Ok(format!("sat\n(model\n  {model_str}\n)"))
            }
            SmtVerdict::Unknown { reason } => Ok(format!("unknown\n{reason}")),
        }
    }

    fn is_composite_state_term(term: &SymTerm) -> bool {
        match term {
            SymTerm::FuncApp(tag, _, _) => {
                tag.starts_with(STRUCT_TAG_PREFIX)
                    || tag.starts_with(RECORD_TAG_PREFIX)
                    || tag.starts_with(SLICE_TAG_PREFIX)
                    || tag.starts_with(VEC_TAG_PREFIX)
                    || tag.starts_with(STR_TAG_PREFIX)
                    || tag == "__axiom_tuple__"
            }
            SymTerm::Ite(_, t1, t2) => {
                Self::is_composite_state_term(t1) || Self::is_composite_state_term(t2)
            }
            _ => false,
        }
    }

    /// Build a fresh symbolic state term preserving composite descriptor tags (`Vec<T>`, `Str`,
    /// slices `&[T]`/`&mut [T]`, structs, records, tuples, and composite `Ite`s) across loop
    /// carrier / mutated outer-slot transitions.
    fn fresh_symbolic_state_for_term(
        engine: &DijkstraWpEngine,
        template: &SymTerm,
        prefix: &str,
        decls: &mut Vec<(String, SmtSort)>,
    ) -> SymTerm {
        match template {
            SymTerm::FuncApp(tag, args, sort)
                if tag.starts_with(SLICE_TAG_PREFIX) && args.len() == 2 =>
            {
                // Slice writes mutate only the backing array; slice length (`args[1]`) is invariant.
                let fresh_arr = Self::fresh_symbolic_state_for_term(
                    engine,
                    &args[0],
                    &format!("{prefix}_arr"),
                    decls,
                );
                SymTerm::FuncApp(tag.clone(), vec![fresh_arr, args[1].clone()], *sort)
            }
            SymTerm::FuncApp(tag, args, sort)
                if tag.starts_with(VEC_TAG_PREFIX) && args.len() == 3 =>
            {
                let arr_sort = infer_term_sort(&args[0]).unwrap_or(SmtSort::ArrayBv(64));
                let arr_name = format!("{prefix}_vec_arr");
                let len_name = format!("{prefix}_vec_len");
                let cap_name = format!("{prefix}_vec_cap");
                decls.push((arr_name.clone(), arr_sort));
                decls.push((len_name.clone(), SmtSort::BitVec(64)));
                decls.push((cap_name.clone(), SmtSort::BitVec(64)));
                SymTerm::FuncApp(
                    tag.clone(),
                    vec![
                        SymTerm::Var(arr_name, arr_sort),
                        SymTerm::Var(len_name, SmtSort::BitVec(64)),
                        SymTerm::Var(cap_name, SmtSort::BitVec(64)),
                    ],
                    *sort,
                )
            }
            SymTerm::FuncApp(tag, args, sort)
                if tag.starts_with(STR_TAG_PREFIX) && args.len() == 3 =>
            {
                let bytes_name = format!("{prefix}_str_bytes");
                let len_name = format!("{prefix}_str_len");
                let valid_name = format!("{prefix}_str_valid");
                decls.push((bytes_name.clone(), SmtSort::ArrayBv(8)));
                decls.push((len_name.clone(), SmtSort::BitVec(64)));
                decls.push((valid_name.clone(), SmtSort::Bool));
                SymTerm::FuncApp(
                    tag.clone(),
                    vec![
                        SymTerm::Var(bytes_name, SmtSort::ArrayBv(8)),
                        SymTerm::Var(len_name, SmtSort::BitVec(64)),
                        SymTerm::Var(valid_name, SmtSort::Bool),
                    ],
                    *sort,
                )
            }
            SymTerm::FuncApp(tag, args, sort) if tag.starts_with(STRUCT_TAG_PREFIX) => {
                let tname = tag.strip_prefix(STRUCT_TAG_PREFIX).unwrap_or("");
                let decl_mark = decls.len();
                let built = engine.build_var_term_for_type(prefix, tname, true, decls, true);
                if matches!(&built, SymTerm::FuncApp(bt, _, _) if bt.starts_with(STRUCT_TAG_PREFIX))
                {
                    built
                } else {
                    decls.truncate(decl_mark);
                    let sub_args = args
                        .iter()
                        .enumerate()
                        .map(|(i, a)| {
                            Self::fresh_symbolic_state_for_term(
                                engine,
                                a,
                                &format!("{prefix}_f{i}"),
                                decls,
                            )
                        })
                        .collect();
                    SymTerm::FuncApp(tag.clone(), sub_args, *sort)
                }
            }
            SymTerm::FuncApp(tag, args, sort)
                if tag.starts_with(RECORD_TAG_PREFIX) || tag == "__axiom_tuple__" =>
            {
                let sub_args = args
                    .iter()
                    .enumerate()
                    .map(|(i, a)| {
                        Self::fresh_symbolic_state_for_term(
                            engine,
                            a,
                            &format!("{prefix}_f{i}"),
                            decls,
                        )
                    })
                    .collect();
                SymTerm::FuncApp(tag.clone(), sub_args, *sort)
            }
            SymTerm::Ite(cond, t1, t2) if Self::is_composite_state_term(t1) => {
                if let (SymTerm::FuncApp(tag1, _, _), SymTerm::FuncApp(tag2, _, _)) =
                    (t1.as_ref(), t2.as_ref())
                {
                    if tag1 == tag2 {
                        return Self::fresh_symbolic_state_for_term(engine, t1, prefix, decls);
                    }
                }
                if Self::is_composite_state_term(t2) {
                    let ft1 = Self::fresh_symbolic_state_for_term(
                        engine,
                        t1,
                        &format!("{prefix}_t"),
                        decls,
                    );
                    let ft2 = Self::fresh_symbolic_state_for_term(
                        engine,
                        t2,
                        &format!("{prefix}_e"),
                        decls,
                    );
                    return SymTerm::Ite(cond.clone(), Box::new(ft1), Box::new(ft2));
                }
                Self::fresh_symbolic_state_for_term(engine, t1, prefix, decls)
            }
            other => {
                let sort = infer_term_sort(other).unwrap_or(SmtSort::SignedBitVec(64));
                let name = prefix.to_string();
                decls.push((name.clone(), sort));
                SymTerm::Var(name, sort)
            }
        }
    }

    fn collect_havoc_vars_in_term(t: &SymTerm, out: &mut BTreeMap<String, SmtSort>) {
        match t {
            SymTerm::Var(name, sort)
                if name.starts_with("__call_arr_")
                    || name.starts_with("__call_mem_")
                    || name.starts_with("__v70_sym_")
                    || name.starts_with("__opaque_let_")
                    || name.starts_with("__opaque_mut_")
                    || name.starts_with("__opaque_tlet_") =>
            {
                out.entry(name.clone()).or_insert(*sort);
            }
            SymTerm::Add(l, r)
            | SymTerm::Sub(l, r)
            | SymTerm::Mul(l, r)
            | SymTerm::Div(l, r)
            | SymTerm::Mod(l, r)
            | SymTerm::BitAnd(l, r)
            | SymTerm::BitOr(l, r)
            | SymTerm::BitXor(l, r)
            | SymTerm::Shl(l, r)
            | SymTerm::Shr(l, r) => {
                Self::collect_havoc_vars_in_term(l, out);
                Self::collect_havoc_vars_in_term(r, out);
            }
            SymTerm::Neg(e) | SymTerm::BitNot(e) => Self::collect_havoc_vars_in_term(e, out),
            SymTerm::Ite(c, t1, t2) => {
                Self::collect_havoc_vars_in_formula(c, out);
                Self::collect_havoc_vars_in_term(t1, out);
                Self::collect_havoc_vars_in_term(t2, out);
            }
            SymTerm::FuncApp(_, args, _) => {
                for a in args {
                    Self::collect_havoc_vars_in_term(a, out);
                }
            }
            _ => {}
        }
    }

    fn collect_havoc_vars_in_formula(f: &SymFormula, out: &mut BTreeMap<String, SmtSort>) {
        match f {
            SymFormula::True | SymFormula::False => {}
            SymFormula::Eq(l, r)
            | SymFormula::Neq(l, r)
            | SymFormula::Lt(l, r)
            | SymFormula::Le(l, r)
            | SymFormula::Gt(l, r)
            | SymFormula::Ge(l, r) => {
                Self::collect_havoc_vars_in_term(l, out);
                Self::collect_havoc_vars_in_term(r, out);
            }
            SymFormula::Not(inner) => Self::collect_havoc_vars_in_formula(inner, out),
            SymFormula::And(cs) | SymFormula::Or(cs) => {
                for c in cs {
                    Self::collect_havoc_vars_in_formula(c, out);
                }
            }
            SymFormula::Implies(p, q) => {
                Self::collect_havoc_vars_in_formula(p, out);
                Self::collect_havoc_vars_in_formula(q, out);
            }
        }
    }

    fn term_has_array_ops(t: &SymTerm) -> bool {
        match t {
            SymTerm::Var(_, s) if s.is_array_sort() => true,
            SymTerm::Add(l, r)
            | SymTerm::Sub(l, r)
            | SymTerm::Mul(l, r)
            | SymTerm::Div(l, r)
            | SymTerm::Mod(l, r)
            | SymTerm::BitAnd(l, r)
            | SymTerm::BitOr(l, r)
            | SymTerm::BitXor(l, r)
            | SymTerm::Shl(l, r)
            | SymTerm::Shr(l, r) => Self::term_has_array_ops(l) || Self::term_has_array_ops(r),
            SymTerm::Neg(e) | SymTerm::BitNot(e) => Self::term_has_array_ops(e),
            SymTerm::Ite(c, t1, t2) => {
                Self::formula_has_array_ops(c)
                    || Self::term_has_array_ops(t1)
                    || Self::term_has_array_ops(t2)
            }
            SymTerm::FuncApp(name, args, ret_s) => {
                name == "__smt_select"
                    || name == "__smt_store"
                    || ret_s.is_array_sort()
                    || args.iter().any(Self::term_has_array_ops)
            }
            _ => false,
        }
    }

    fn formula_has_array_ops(f: &SymFormula) -> bool {
        match f {
            SymFormula::True | SymFormula::False => false,
            SymFormula::Eq(l, r)
            | SymFormula::Neq(l, r)
            | SymFormula::Lt(l, r)
            | SymFormula::Le(l, r)
            | SymFormula::Gt(l, r)
            | SymFormula::Ge(l, r) => Self::term_has_array_ops(l) || Self::term_has_array_ops(r),
            SymFormula::Not(inner) => Self::formula_has_array_ops(inner),
            SymFormula::And(cs) | SymFormula::Or(cs) => cs.iter().any(Self::formula_has_array_ops),
            SymFormula::Implies(p, q) => {
                Self::formula_has_array_ops(p) || Self::formula_has_array_ops(q)
            }
        }
    }

    fn build_smt_assertion(
        &self,
        decls: &[(String, SmtSort)],
        extra_decls: &[(String, SmtSort)],
        assertion: &SymFormula,
    ) -> String {
        let uf_decls = collect_formula_uf_decls(assertion);
        let mut havoc_vars = BTreeMap::new();
        Self::collect_havoc_vars_in_formula(assertion, &mut havoc_vars);
        let uses_float = decls
            .iter()
            .chain(extra_decls.iter())
            .any(|(_, s)| s.is_float())
            || havoc_vars.values().any(|s| s.is_float())
            || uf_decls
                .values()
                .any(|(args, r)| r.is_float() || args.iter().any(SmtSort::is_float))
            || formula_has_float_ops(assertion);
        let uses_int = decls
            .iter()
            .chain(extra_decls.iter())
            .any(|(_, s)| *s == SmtSort::Int)
            || havoc_vars.values().any(|s| *s == SmtSort::Int);
        let uses_array = decls
            .iter()
            .chain(extra_decls.iter())
            .any(|(_, s)| s.is_array_sort())
            || havoc_vars.values().any(|s| s.is_array_sort())
            || uf_decls
                .values()
                .any(|(args, r)| r.is_array_sort() || args.iter().any(SmtSort::is_array_sort))
            || Self::formula_has_array_ops(assertion);
        let logic = if uses_float || uses_int {
            SmtLogic::All
        } else if uses_array {
            SmtLogic::QfAufbv
        } else if uf_decls.is_empty() {
            SmtLogic::QfBv
        } else {
            SmtLogic::QfUfbv
        };
        let mut script = String::with_capacity(512);
        script.push_str(&format!("(set-logic {})\n", logic.smt_name()));
        script.push_str(&format!("(set-option :timeout {})\n", self.timeout_ms));
        let mut seen = HashSet::new();
        for (name, sort) in decls.iter().chain(extra_decls.iter()) {
            if seen.insert(name.as_str()) {
                script.push_str(&format!("(declare-const {name} {})\n", sort.smt_name()));
            }
        }
        for (name, sort) in &havoc_vars {
            if seen.insert(name.as_str()) {
                script.push_str(&format!("(declare-const {name} {})\n", sort.smt_name()));
            }
        }
        for (fn_name, (arg_sorts, ret_sort)) in &uf_decls {
            let params_str = arg_sorts
                .iter()
                .map(SmtSort::smt_name)
                .collect::<Vec<_>>()
                .join(" ");
            script.push_str(&format!(
                "(declare-fun {fn_name} ({params_str}) {})\n",
                ret_sort.smt_name()
            ));
        }
        emit_intrinsic_uf_ground_axioms(assertion, logic, &uf_decls, &mut script);
        script.push_str("(assert ");
        serialize_formula(assertion, logic, &mut script);
        script.push_str(")\n(check-sat)\n(get-model)\n");
        script
    }

    fn well_founded_decrease_formula(
        mu_curr: &SymTerm,
        mu_next: &SymTerm,
        sort: SmtSort,
    ) -> Option<SymFormula> {
        match sort {
            SmtSort::BitVec(_) => Some(SymFormula::Lt(mu_next.clone(), mu_curr.clone())),
            SmtSort::SignedBitVec(w) => {
                let zero = SymTerm::ConstBv(0, w);
                Some(
                    SymFormula::Ge(mu_curr.clone(), zero.clone())
                        .and(SymFormula::Ge(mu_next.clone(), zero))
                        .and(SymFormula::Lt(mu_next.clone(), mu_curr.clone())),
                )
            }
            _ => None,
        }
    }

    fn verify_theta_loops_in_func(
        &self,
        func: &WireFunc,
        module: &WireModule,
        decls: &[(String, SmtSort)],
        pre_formula: &SymFormula,
        theta_sites: &[ThetaLoopSite],
    ) -> Result<Option<String>, VerificationError> {
        if theta_sites.is_empty() {
            return Ok(None);
        }
        let engine = DijkstraWpEngine::for_func_in_module(func, module);

        for (idx, site) in theta_sites.iter().enumerate() {
            let n = site.args.len();
            if n < 2 {
                return Err(VerificationError::NonTerminatingPureFn {
                    function_name: func.name.clone(),
                    call_site: format!("core.theta loop #{idx} inside {}", func.name),
                    ranking_metric: "theta".into(),
                    counterexample_inputs: None,
                    message: format!(
                        "Totality obligation failed for [pure] function '{}': malformed core.theta loop",
                        func.name
                    ),
                    actionable_guidance: "Ensure core.theta loop has bounded decreasing state or declare 'with [div]'".into(),
                });
            }

            let init_exprs = &site.args[..n - 2];
            let cond_expr = &site.args[n - 2];
            let step_expr = &site.args[n - 1];

            let outer_len = site.sym_env.len();
            let k_carriers = init_exprs.len();
            let mut mut_outer_set = BTreeSet::new();
            DijkstraWpEngine::collect_theta_mutated_outer_positions(
                step_expr,
                outer_len,
                k_carriers,
                &mut mut_outer_set,
            );
            let mut_positions: Vec<usize> = mut_outer_set.into_iter().collect();

            if init_exprs.is_empty() && mut_positions.is_empty() {
                // 0-carrier loop: only total if condition is unreachable/false on entry
                let cond_f = engine
                    .sym_expr_to_formula(cond_expr, &site.sym_env, None)
                    .unwrap_or(SymFormula::True);
                let reachable = site
                    .path_formula
                    .clone()
                    .and(pre_formula.clone())
                    .and(cond_f);
                let script = self.build_smt_assertion(decls, &site.extra_decls, &reachable);
                match self.query_z3_verdict(&script)? {
                    SmtVerdict::Unsat => continue,
                    SmtVerdict::Sat(m) => {
                        return Err(VerificationError::NonTerminatingPureFn {
                            function_name: func.name.clone(),
                            call_site: format!("core.theta loop #{idx} inside {}", func.name),
                            ranking_metric: "none".into(),
                            counterexample_inputs: serde_json::to_value(&m.assignments).ok(),
                            message: format!(
                                "Totality obligation failed for [pure] function '{}': core.theta loop without decreasing state carrier may diverge",
                                func.name
                            ),
                            actionable_guidance: "Pass a strictly decreasing state variable into core.theta or declare 'with [div]'".into(),
                        });
                    }
                    SmtVerdict::Unknown { reason } => {
                        return Err(VerificationError::SmtError {
                            solver: "z3".into(),
                            details: format!("Z3 returned unknown on core.theta check: {reason}"),
                        });
                    }
                }
            }

            // Build symbolic loop carrier variables (including outer LetMut slots mutated inside step_expr!)
            let mut theta_env = site.sym_env.clone();
            let mut loop_decls = site.extra_decls.clone();
            let mut carrier_init_terms = Vec::with_capacity(init_exprs.len());
            let mut carrier_sym_terms = Vec::with_capacity(init_exprs.len());

            for &pos in &mut_positions {
                let init_m = &site.sym_env[pos];
                let mterm = Self::fresh_symbolic_state_for_term(
                    &engine,
                    init_m,
                    &format!("__theta_m_{idx}_{pos}"),
                    &mut loop_decls,
                );
                theta_env[pos] = mterm;
            }

            for (j, init) in init_exprs.iter().enumerate() {
                let init_term = engine.sym_expr_to_term(init, &site.sym_env, None).ok();
                let cterm = match &init_term {
                    Some(t) => Self::fresh_symbolic_state_for_term(
                        &engine,
                        t,
                        &format!("__theta_s_{idx}_{j}"),
                        &mut loop_decls,
                    ),
                    None => {
                        let sort = SmtSort::SignedBitVec(64);
                        let cname = format!("__theta_s_{idx}_{j}");
                        loop_decls.push((cname.clone(), sort));
                        SymTerm::Var(cname, sort)
                    }
                };
                theta_env.push(cterm.clone());
                carrier_sym_terms.push(cterm);
                carrier_init_terms.push(init_term);
            }

            // Refine float-literal (`f64` -> `f32`) or integer-literal (`SignedBitVec` -> `BitVec`) carrier sorts from condition/step
            if let Ok(probe_cond) = engine.sym_expr_to_formula(cond_expr, &theta_env, None) {
                let probe_step = engine.eval_sym_expr_with_mutations(step_expr, &theta_env, None, 0).ok();
                fn partner_sort_in_cond(f: &SymFormula, vname: &str) -> Option<SmtSort> {
                    match f {
                        SymFormula::Lt(l, r)
                        | SymFormula::Le(l, r)
                        | SymFormula::Gt(l, r)
                        | SymFormula::Ge(l, r)
                        | SymFormula::Eq(l, r)
                        | SymFormula::Neq(l, r) => match (l, r) {
                            (SymTerm::Var(n, _), other) if n == vname => infer_term_sort(other),
                            (other, SymTerm::Var(n, _)) if n == vname => infer_term_sort(other),
                            _ => None,
                        },
                        SymFormula::And(cs) | SymFormula::Or(cs) => {
                            cs.iter().find_map(|c| partner_sort_in_cond(c, vname))
                        }
                        SymFormula::Not(i) => partner_sort_in_cond(i, vname),
                        SymFormula::Implies(p, q) => {
                            partner_sort_in_cond(p, vname).or_else(|| partner_sort_in_cond(q, vname))
                        }
                        _ => None,
                    }
                }
                let mut update_decl = |vname: &str, new_sort: SmtSort| {
                    for (dn, ds) in &mut loop_decls {
                        if dn == vname {
                            *ds = new_sort;
                        }
                    }
                };
                for &pos in &mut_positions {
                    if matches!(site.sym_env[pos], SymTerm::ConstInt(n) if n >= 0) {
                        if let SymTerm::Var(vname, cur_s) = &theta_env[pos] {
                            let vn = vname.clone();
                            let step_s = probe_step
                                .as_ref()
                                .and_then(|(_, se)| infer_term_sort(&se[pos]));
                            if let Some(SmtSort::BitVec(w)) =
                                partner_sort_in_cond(&probe_cond, &vn).or(step_s)
                            {
                                if *cur_s != SmtSort::BitVec(w) {
                                    update_decl(&vn, SmtSort::BitVec(w));
                                    theta_env[pos] = SymTerm::Var(vn, SmtSort::BitVec(w));
                                }
                            }
                        }
                    } else if infer_term_sort(&site.sym_env[pos]) == Some(SmtSort::Float64) {
                        if let SymTerm::Var(vname, _) = &theta_env[pos] {
                            let vn = vname.clone();
                            let step_s = probe_step
                                .as_ref()
                                .and_then(|(_, se)| infer_term_sort(&se[pos]));
                            if partner_sort_in_cond(&probe_cond, &vn) == Some(SmtSort::Float32)
                                || step_s == Some(SmtSort::Float32)
                            {
                                update_decl(&vn, SmtSort::Float32);
                                theta_env[pos] = SymTerm::Var(vn, SmtSort::Float32);
                            }
                        }
                    }
                }
                for (j, init_t) in carrier_init_terms.iter().enumerate() {
                    let is_bare_nonneg_int = matches!(init_t, Some(SymTerm::ConstInt(n)) if *n >= 0);
                    let is_fp64_lit = matches!(init_t, Some(SymTerm::FuncApp(n, a, SmtSort::Float64)) if a.is_empty() && n.starts_with("__fp64_const:"));
                    if let SymTerm::Var(vname, _) = &carrier_sym_terms[j] {
                        let vn = vname.clone();
                        let step_s = probe_step.as_ref().and_then(|(sr, _)| {
                            if carrier_sym_terms.len() == 1 {
                                infer_term_sort(sr)
                            } else if let SymTerm::FuncApp(tag, items, _) = sr {
                                if tag == "__axiom_tuple__" {
                                    items.get(j).and_then(infer_term_sort)
                                } else {
                                    None
                                }
                            } else {
                                None
                            }
                        });
                        if is_bare_nonneg_int {
                            if let Some(SmtSort::BitVec(w)) =
                                partner_sort_in_cond(&probe_cond, &vn).or(step_s)
                            {
                                update_decl(&vn, SmtSort::BitVec(w));
                                let nv = SymTerm::Var(vn, SmtSort::BitVec(w));
                                carrier_sym_terms[j] = nv.clone();
                                theta_env[outer_len + j] = nv;
                            }
                        } else if is_fp64_lit
                            && (partner_sort_in_cond(&probe_cond, &vn) == Some(SmtSort::Float32)
                                || step_s == Some(SmtSort::Float32))
                        {
                            update_decl(&vn, SmtSort::Float32);
                            let nv = SymTerm::Var(vn, SmtSort::Float32);
                            carrier_sym_terms[j] = nv.clone();
                            theta_env[outer_len + j] = nv;
                        }
                    }
                }
            }

            let cond_f = engine
                .sym_expr_to_formula(cond_expr, &theta_env, None)
                .map_err(|e| VerificationError::NonTerminatingPureFn {
                    function_name: func.name.clone(),
                    call_site: format!("core.theta loop #{idx} inside {}", func.name),
                    ranking_metric: "theta_state".into(),
                    counterexample_inputs: None,
                    message: format!("Unsupported core.theta condition in '{}': {e}", func.name),
                    actionable_guidance: "Use arithmetic/boolean condition in [pure] loop".into(),
                })?;

            // Fast-check: if loop never enters on initial values, it executes 0 iterations!
            if carrier_init_terms.iter().all(Option::is_some) {
                let mut init_env = site.sym_env.clone();
                for it in &carrier_init_terms {
                    init_env.push(it.clone().unwrap());
                }
                if let Ok(cond_init) = engine.sym_expr_to_formula(cond_expr, &init_env, None) {
                    let entry_sat = site
                        .path_formula
                        .clone()
                        .and(pre_formula.clone())
                        .and(cond_init);
                    let entry_script =
                        self.build_smt_assertion(decls, &site.extra_decls, &entry_sat);
                    if matches!(self.query_z3_verdict(&entry_script)?, SmtVerdict::Unsat) {
                        continue;
                    }
                }
            }

            let (step_sym, stepped_env) = engine
                .eval_sym_expr_with_mutations(step_expr, &theta_env, None, 0)
                .map_err(|e| VerificationError::NonTerminatingPureFn {
                    function_name: func.name.clone(),
                    call_site: format!("core.theta loop #{idx} inside {}", func.name),
                    ranking_metric: "theta_state".into(),
                    counterexample_inputs: None,
                    message: format!("Unsupported core.theta step in '{}': {e}", func.name),
                    actionable_guidance:
                        "Ensure [pure] loop step strictly progresses towards termination".into(),
                })?;

            let k = carrier_sym_terms.len();
            let next_carriers: Vec<SymTerm> = if k == 0 {
                Vec::new()
            } else if k == 1 {
                vec![step_sym]
            } else if let SymTerm::FuncApp(tag, items, _) = &step_sym {
                if tag == "__axiom_tuple__" && items.len() == k {
                    items.clone()
                } else {
                    let mut nc = carrier_sym_terms.clone();
                    nc[k - 1] = step_sym;
                    nc
                }
            } else {
                let mut nc = carrier_sym_terms.clone();
                nc[k - 1] = step_sym;
                nc
            };

            let mut curr_leaves = Vec::new();
            let mut next_leaves = Vec::new();
            for c in &carrier_sym_terms {
                DijkstraWpEngine::flatten_state_leaves(c, &mut curr_leaves);
            }
            for &pos in &mut_positions {
                DijkstraWpEngine::flatten_state_leaves(&theta_env[pos], &mut curr_leaves);
            }
            for c in &next_carriers {
                DijkstraWpEngine::flatten_state_leaves(c, &mut next_leaves);
            }
            for &pos in &mut_positions {
                DijkstraWpEngine::flatten_state_leaves(&stepped_env[pos], &mut next_leaves);
            }

            let base_ant = site
                .path_formula
                .clone()
                .and(pre_formula.clone())
                .and(cond_f);
            let mut callee_ens = SymFormula::True;
            let mut dummy_aux = Vec::new();
            let _ = engine.collect_theta_callee_obligations_and_ens(
                cond_expr,
                &theta_env,
                &site.path_formula.clone().and(pre_formula.clone()),
                false,
                &mut dummy_aux,
                &mut callee_ens,
                0,
            );
            let _ = engine.collect_theta_callee_obligations_and_ens(
                step_expr,
                &theta_env,
                &base_ant,
                false,
                &mut dummy_aux,
                &mut callee_ens,
                0,
            );
            let antecedent = base_ant.and(callee_ens);

            let mut proven = false;
            let mut last_cex = None;

            for (s_var, step_leaf) in curr_leaves.iter().zip(next_leaves.iter()) {
                let Some(s_sort) = infer_term_sort(s_var) else {
                    continue;
                };
                if s_sort == SmtSort::Bool || s_sort.is_array_sort() {
                    continue;
                }

                // Candidate A: Well-founded countdown (`step < s` and `>= 0` on signed)
                if let Some(dec_f) = Self::well_founded_decrease_formula(s_var, step_leaf, s_sort) {
                    let ob = antecedent.clone().and(SymFormula::Not(Box::new(dec_f)));
                    let script = self.build_smt_assertion(decls, &loop_decls, &ob);
                    match self.query_z3_verdict(&script)? {
                        SmtVerdict::Unsat => {
                            proven = true;
                            break;
                        }
                        SmtVerdict::Sat(m) => {
                            if last_cex.is_none() {
                                last_cex = serde_json::to_value(&m.assignments).ok();
                            }
                        }
                        SmtVerdict::Unknown { reason } => {
                            return Err(VerificationError::SmtError {
                                solver: "z3".into(),
                                details: format!("Z3 unknown on core.theta countdown: {reason}"),
                            });
                        }
                    }
                }

                // Candidate B: Strict finite-bitvector count-up (`s < step` with zero wraparound under `cond`)
                if !proven && s_sort.bit_width().is_some() {
                    let inc_f = SymFormula::Lt(s_var.clone(), step_leaf.clone());
                    let ob = antecedent.clone().and(SymFormula::Not(Box::new(inc_f)));
                    let script = self.build_smt_assertion(decls, &loop_decls, &ob);
                    match self.query_z3_verdict(&script)? {
                        SmtVerdict::Unsat => {
                            proven = true;
                            break;
                        }
                        SmtVerdict::Sat(m) => {
                            if last_cex.is_none() {
                                last_cex = serde_json::to_value(&m.assignments).ok();
                            }
                        }
                        SmtVerdict::Unknown { reason } => {
                            return Err(VerificationError::SmtError {
                                solver: "z3".into(),
                                details: format!("Z3 unknown on core.theta count-up: {reason}"),
                            });
                        }
                    }
                }
            }

            // Candidate C: Pairwise interval-span decrease `(b_next - a_next) < (b - a)` (e.g. binary search `hi - lo`)
            if !proven && curr_leaves.len() >= 2 {
                'span_search: for i in 0..curr_leaves.len() {
                    let Some(si) = infer_term_sort(&curr_leaves[i]) else {
                        continue;
                    };
                    if !si.is_bv_sort() {
                        continue;
                    }
                    for j in 0..curr_leaves.len() {
                        if i == j || infer_term_sort(&curr_leaves[j]) != Some(si) {
                            continue;
                        }
                        if curr_leaves[i] == next_leaves[i] && curr_leaves[j] == next_leaves[j] {
                            continue;
                        }
                        let span_curr = SymTerm::Sub(
                            Box::new(curr_leaves[j].clone()),
                            Box::new(curr_leaves[i].clone()),
                        );
                        let span_next = SymTerm::Sub(
                            Box::new(next_leaves[j].clone()),
                            Box::new(next_leaves[i].clone()),
                        );
                        if let Some(dec_f) =
                            Self::well_founded_decrease_formula(&span_curr, &span_next, si)
                        {
                            let ob = antecedent.clone().and(SymFormula::Not(Box::new(dec_f)));
                            let script = self.build_smt_assertion(decls, &loop_decls, &ob);
                            if matches!(self.query_z3_verdict(&script)?, SmtVerdict::Unsat) {
                                proven = true;
                                break 'span_search;
                            }
                        }
                    }
                }
            }

            if !proven {
                return Err(VerificationError::NonTerminatingPureFn {
                    function_name: func.name.clone(),
                    call_site: format!("core.theta loop #{idx} inside {}", func.name),
                    ranking_metric: "theta_state".into(),
                    counterexample_inputs: last_cex,
                    message: format!(
                        "Totality obligation failed for [pure] function '{}': core.theta loop #{idx} state does not strictly progress without overflow",
                        func.name
                    ),
                    actionable_guidance: "Ensure core.theta loop state strictly decreases or strictly increases below a non-wrapping upper bound, or declare 'with [div]'".into(),
                });
            }
        }

        Ok(Some("theta_state".into()))
    }

    fn prepare_func_context(
        &self,
        func: &WireFunc,
        module: &WireModule,
        scc_targets: &BTreeSet<String>,
    ) -> Result<PreparedFuncContext, VerificationError> {
        let mut engine = DijkstraWpEngine::for_func_in_module(func, module);
        engine.prefer_bitvectors = true;
        let (_logic, decls, mut sym_env, _ret_sort) = engine.build_func_declarations(func);

        // Only structural slice length bounds (`<= 33,554,432`) and user-declared `requires` go into `pre_formula`
        let mut pre_formula = DijkstraWpEngine::slice_length_bounds_formula(&decls);
        for req in &func.requires {
            let f = engine.sym_expr_to_formula(req, &sym_env, None).map_err(|e| {
                VerificationError::NonTerminatingPureFn {
                    function_name: func.name.clone(),
                    call_site: format!("Precondition inside {}", func.name),
                    ranking_metric: "v_1".into(),
                    counterexample_inputs: None,
                    message: format!("Failed to lower precondition in '{}': {e}", func.name),
                    actionable_guidance: "Ensure preconditions are valid boolean formulas".into(),
                }
            })?;
            pre_formula = pre_formula.and(f);
        }

        let mut extra_decls = Vec::new();
        let mut tmp_counter = 0usize;
        let mut call_sites = Vec::new();
        let mut theta_sites = Vec::new();
        Self::collect_symbolic_sites(
            &func.body,
            scc_targets,
            &engine,
            &mut sym_env,
            &mut extra_decls,
            &mut tmp_counter,
            &SymFormula::True,
            &mut call_sites,
            &mut theta_sites,
        );

        Ok((decls, pre_formula, call_sites, theta_sites))
    }

    fn verify_pure_scc(
        &self,
        funcs: &[&WireFunc],
        module: &WireModule,
        scc_targets: &BTreeSet<String>,
    ) -> Result<TotalityStatus, VerificationError> {
        let primary_fn = funcs[0];

        // Prepare symbolic call & theta loop contexts for every function in the SCC
        let mut contexts = Vec::with_capacity(funcs.len());
        let mut total_scc_calls = 0usize;
        let mut last_theta_metric = None;

        for f in funcs {
            let (decls, pre_f, call_sites, theta_sites) =
                self.prepare_func_context(f, module, scc_targets)?;
            if let Some(m) =
                self.verify_theta_loops_in_func(f, module, &decls, &pre_f, &theta_sites)?
            {
                last_theta_metric = Some(m);
            }
            total_scc_calls += call_sites.len();
            contexts.push((f, decls, pre_f, call_sites));
        }

        if total_scc_calls == 0 {
            return Ok(match last_theta_metric {
                Some(metric) => TotalityStatus::ProvenTotalWithMetric {
                    metric,
                    solver_verdict: "unsat (PROVEN_TOTAL)".into(),
                },
                None => TotalityStatus::TriviallyTotalAcyclic,
            });
        }

        // At least one function in the SCC must have a non-SCC base case exit arm
        if !funcs
            .iter()
            .any(|f| Self::has_terminal_arm_scc(&f.body, scc_targets))
        {
            return Err(VerificationError::NonTerminatingPureFn {
                function_name: primary_fn.name.clone(),
                call_site: format!("SCC {scc_targets:?} has no base case terminal branch"),
                ranking_metric: "v_1".into(),
                counterexample_inputs: None,
                message: format!(
                    "Totality obligation failed for [pure] function '{}': missing non-recursive base case branch",
                    primary_fn.name
                ),
                actionable_guidance: "Provide at least one terminal base case branch that exits the recursion".into(),
            });
        }

        let min_leaves = contexts
            .iter()
            .map(|(_, decls, _, _)| decls.len())
            .min()
            .unwrap_or(0);
        if min_leaves == 0 {
            return Err(VerificationError::NonTerminatingPureFn {
                function_name: primary_fn.name.clone(),
                call_site: format!("Recursive call inside {}", primary_fn.name),
                ranking_metric: "none".into(),
                counterexample_inputs: None,
                message: format!(
                    "Totality obligation failed for [pure] function '{}': 0-parameter recursive function cannot decrease",
                    primary_fn.name
                ),
                actionable_guidance: "Add a decreasing parameter towards base case, or declare 'with [div]'".into(),
            });
        }

        // Search candidate scalar leaf index `leaf_idx` (including struct fields `v_1__n`) that strictly decreases across ALL SCC edges
        let mut first_failure: Option<VerificationError> = None;

        'metric_search: for leaf_idx in 0..min_leaves {
            let (ref metric_name, candidate_sort) = contexts[0].1[leaf_idx];
            if candidate_sort.bit_width().is_none() {
                continue;
            }
            if contexts
                .iter()
                .any(|(_, decls, _, _)| decls[leaf_idx].1 != candidate_sort)
            {
                continue;
            }

            for (f, decls, pre_f, call_sites) in &contexts {
                let (ref local_metric_name, _) = decls[leaf_idx];
                let mu_curr = SymTerm::Var(local_metric_name.clone(), candidate_sort);
                for (site_idx, site) in call_sites.iter().enumerate() {
                    if site.raw_arg_count == 0 || site.arg_terms.len() <= leaf_idx {
                        first_failure.get_or_insert_with(|| VerificationError::NonTerminatingPureFn {
                            function_name: f.name.clone(),
                            call_site: format!("Recursive call to '{}' (#{site_idx}) inside {}", site.callee, f.name),
                            ranking_metric: metric_name.clone(),
                            counterexample_inputs: None,
                            message: format!(
                                "Totality obligation failed for [pure] function '{}': recursive call passes too few arguments",
                                f.name
                            ),
                            actionable_guidance: "Pass decreasing arguments towards base case".into(),
                        });
                        continue 'metric_search;
                    }

                    let Some(ref mu_next) = site.arg_terms[leaf_idx] else {
                        first_failure.get_or_insert_with(|| VerificationError::NonTerminatingPureFn {
                            function_name: f.name.clone(),
                            call_site: format!("Recursive call to '{}' (#{site_idx}) inside {}", site.callee, f.name),
                            ranking_metric: metric_name.clone(),
                            counterexample_inputs: None,
                            message: format!(
                                "Totality obligation failed for [pure] function '{}': recursive argument at site #{site_idx} is not a pure arithmetic expression",
                                f.name
                            ),
                            actionable_guidance: "Ensure recursive arguments are well-founded arithmetic expressions".into(),
                        });
                        continue 'metric_search;
                    };

                    let Some(decrease_wf) =
                        Self::well_founded_decrease_formula(&mu_curr, mu_next, candidate_sort)
                    else {
                        continue 'metric_search;
                    };

                    let antecedent = site.path_formula.clone().and(pre_f.clone());
                    let obligation = antecedent.and(SymFormula::Not(Box::new(decrease_wf)));
                    let script = self.build_smt_assertion(decls, &site.extra_decls, &obligation);

                    match self.query_z3_verdict(&script)? {
                        SmtVerdict::Unsat => {}
                        SmtVerdict::Sat(model_map) => {
                            let ce_inputs = if model_map.assignments.is_empty() {
                                None
                            } else {
                                serde_json::to_value(&model_map.assignments).ok()
                            };
                            first_failure.get_or_insert_with(|| VerificationError::NonTerminatingPureFn {
                                function_name: f.name.clone(),
                                call_site: format!(
                                    "Recursive call to '{}' (#{site_idx}) inside {}",
                                    site.callee, f.name
                                ),
                                ranking_metric: metric_name.clone(),
                                counterexample_inputs: ce_inputs,
                                message: format!(
                                    "Totality obligation failed for [pure] function '{}': ranking metric '{}' does not strictly decrease at call to '{}' (#{site_idx})",
                                    f.name, metric_name, site.callee
                                ),
                                actionable_guidance: "All recursive call sites in pure functions must pass strictly smaller well-founded arguments, or declare 'with [div]'".into(),
                            });
                            continue 'metric_search;
                        }
                        SmtVerdict::Unknown { reason } => {
                            return Err(VerificationError::SmtError {
                                solver: "z3".into(),
                                details: format!(
                                    "Z3 solver returned unexpected verdict for totality check in '{}': {reason}",
                                    f.name
                                ),
                            });
                        }
                    }
                }
            }

            return Ok(TotalityStatus::ProvenTotalWithMetric {
                metric: metric_name.clone(),
                solver_verdict: "unsat (PROVEN_TOTAL)".into(),
            });
        }

        Err(first_failure.unwrap_or_else(|| VerificationError::NonTerminatingPureFn {
            function_name: primary_fn.name.clone(),
            call_site: format!("Recursive cycle in {}", primary_fn.name),
            ranking_metric: "none".into(),
            counterexample_inputs: None,
            message: format!(
                "Totality obligation failed for [pure] function '{}': no decreasing well-founded integer parameter found",
                primary_fn.name
            ),
            actionable_guidance: "Add a decreasing integer parameter or declare 'with [div]'".into(),
        }))
    }
}

fn is_declared_pure(f: &WireFunc) -> bool {
    f.effects.is_empty() || f.effects.iter().any(|s| s.trim() == "pure")
}

impl TotalityChecker for SmtTotalityChecker {
    fn check_totality(&self, module: &WireModule) -> Result<TotalitySummary, VerificationError> {
        let start = Instant::now();
        let call_graph = ModuleCallGraph::build(module);
        let sccs = call_graph.compute_sccs();

        let mut reports = BTreeMap::new();
        let mut rec_count = 0;

        for scc in &sccs {
            let scc_set: BTreeSet<String> = scc.iter().cloned().collect();
            let scc_funcs: Vec<&WireFunc> = scc
                .iter()
                .filter_map(|name| call_graph.functions.get(name).copied())
                .collect();

            if scc.len() > 1 {
                rec_count += 1;
                let any_pure = scc_funcs.iter().any(|f| is_declared_pure(f));

                if any_pure {
                    if !scc_funcs.iter().all(|f| is_declared_pure(f)) {
                        let pure_f = scc_funcs.iter().find(|f| is_declared_pure(f)).unwrap();
                        let cycle_desc = scc.join(" <-> ");
                        return Err(VerificationError::NonTerminatingPureFn {
                            function_name: pure_f.name.clone(),
                            call_site: format!("Mutual recursion cycle: {cycle_desc}"),
                            ranking_metric: "none".into(),
                            counterexample_inputs: None,
                            message: format!(
                                "Totality obligation failed for [pure] function '{}': mutual recursion cycle '{}' mixes [pure] and impure functions",
                                pure_f.name, cycle_desc
                            ),
                            actionable_guidance: "Ensure all functions in a pure mutual recursion block are [pure] with a decreasing ranking metric, or declare 'with [div]'".into(),
                        });
                    }

                    let status = self.verify_pure_scc(&scc_funcs, module, &scc_set)?;
                    for f in scc_funcs {
                        reports.insert(
                            f.name.clone(),
                            FunctionTotalityReport {
                                is_pure: true,
                                is_recursive: true,
                                status: status.clone(),
                            },
                        );
                    }
                } else {
                    for f in scc_funcs {
                        reports.insert(
                            f.name.clone(),
                            FunctionTotalityReport {
                                is_pure: false,
                                is_recursive: true,
                                status: TotalityStatus::TriviallyTotalAcyclic,
                            },
                        );
                    }
                }
            } else if let Some(&f) = scc_funcs.first() {
                let is_pure = is_declared_pure(f);
                let is_self_recursive = call_graph.self_loops.contains(&f.name);
                if is_self_recursive {
                    rec_count += 1;
                }

                if is_pure {
                    let single_targets = if is_self_recursive {
                        scc_set
                    } else {
                        BTreeSet::new()
                    };
                    let status = self.verify_pure_scc(&[f], module, &single_targets)?;
                    reports.insert(
                        f.name.clone(),
                        FunctionTotalityReport {
                            is_pure: true,
                            is_recursive: is_self_recursive,
                            status,
                        },
                    );
                } else {
                    reports.insert(
                        f.name.clone(),
                        FunctionTotalityReport {
                            is_pure: false,
                            is_recursive: is_self_recursive,
                            status: TotalityStatus::TriviallyTotalAcyclic,
                        },
                    );
                }
            }
        }

        Ok(TotalitySummary {
            functions: reports,
            recursive_cycles_detected: rec_count,
            duration_us: start.elapsed().as_micros() as u64,
        })
    }
}
