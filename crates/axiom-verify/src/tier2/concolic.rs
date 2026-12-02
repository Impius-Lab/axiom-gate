#![forbid(unsafe_code)]

use crate::tier1::counterexample::{coerce_bv_to_param_type, eval_binop, ConcreteVal};
use crate::tier1::smt::{SmtValue, SmtVerdict, Z3Config, Z3ProcessDriver};
use crate::tier1::vcgen::{
    infer_term_sort, serialize_formula, DijkstraWpEngine, SmtSort, SymFormula, SymTerm,
};
use axiom_codec::wire::ast::{WireExpr, WireFunc};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

/// Single dynamic branch decision recorded during concolic execution.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BranchDecision {
    pub gamma_id: usize,
    pub branch_name: String,
    pub condition_formula: SymFormula,
    pub taken: bool,
}

/// Identifies a specific directional branch in the AST.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct BranchPoint {
    pub gamma_id: usize,
    pub direction: bool,
}

/// A path constraint is an ordered sequence of branch decisions taken along a dynamic path.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
pub struct PathConstraint {
    pub decisions: Vec<BranchDecision>,
}

impl PathConstraint {
    pub fn new() -> Self {
        Self {
            decisions: Vec::new(),
        }
    }

    pub fn push(&mut self, decision: BranchDecision) {
        self.decisions.push(decision);
    }

    pub fn negated_prefix(&self, k: usize) -> Option<SymFormula> {
        if k >= self.decisions.len() {
            return None;
        }
        let mut clauses = Vec::new();
        for d in self.decisions.iter().take(k) {
            if d.taken {
                clauses.push(d.condition_formula.clone());
            } else {
                clauses.push(SymFormula::Not(Box::new(d.condition_formula.clone())));
            }
        }
        let target = &self.decisions[k];
        if target.taken {
            clauses.push(SymFormula::Not(Box::new(target.condition_formula.clone())));
        } else {
            clauses.push(target.condition_formula.clone());
        }

        Some(if clauses.is_empty() {
            SymFormula::True
        } else if clauses.len() == 1 {
            clauses.pop().unwrap()
        } else {
            SymFormula::And(clauses)
        })
    }
}

/// Detailed coverage report produced by the Concolic Fuzzing Engine.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct BranchCoverageReport {
    pub function_name: String,
    pub total_branches: usize,
    pub covered_branches: usize,
    pub coverage_ratio: f64,
    pub all_branches: Vec<String>,
    pub covered_branch_names: Vec<String>,
    pub uncovered_branch_names: Vec<String>,
    pub total_iterations: usize,
    pub explored_inputs: Vec<BTreeMap<String, ConcreteVal>>,
    pub execution_paths_count: usize,
}

/// Configuration for concolic fuzzing.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ConcolicConfig {
    pub max_iterations: usize,
    pub target_coverage: u32,
    pub solver_timeout_ms: u64,
}

impl Default for ConcolicConfig {
    fn default() -> Self {
        Self {
            max_iterations: 100,
            target_coverage: 95,
            solver_timeout_ms: 5000,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConcolicError {
    Smt(String),
    Vc(String),
    Eval(String),
}

impl fmt::Display for ConcolicError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Smt(s) => write!(f, "SMT solver error: {s}"),
            Self::Vc(s) => write!(f, "VC generation error: {s}"),
            Self::Eval(s) => write!(f, "Evaluation error: {s}"),
        }
    }
}

impl std::error::Error for ConcolicError {}

enum ConcolicFlow {
    Val(ConcreteVal, SymTerm),
    Return,
}

/// Dynamic Symbolic / Concolic Fuzzing Engine.
pub struct ConcolicEngine {
    pub config: ConcolicConfig,
}

impl Default for ConcolicEngine {
    fn default() -> Self {
        Self::new(ConcolicConfig::default())
    }
}

impl ConcolicEngine {
    pub fn new(config: ConcolicConfig) -> Self {
        Self { config }
    }

    pub fn fuzz_function(&self, func: &WireFunc) -> Result<BranchCoverageReport, ConcolicError> {
        let mut prover = Z3ProcessDriver::new(Z3Config {
            timeout_ms: self.config.solver_timeout_ms,
            ..Default::default()
        })
        .map_err(|e| ConcolicError::Smt(e.to_string()))?;

        self.fuzz_with_prover(func, &mut prover)
    }

    pub fn fuzz_with_prover(
        &self,
        func: &WireFunc,
        prover: &mut Z3ProcessDriver,
    ) -> Result<BranchCoverageReport, ConcolicError> {
        let param_count = func.params.len();
        let param_names: Vec<String> = (1..=param_count).map(|i| format!("v_{i}")).collect();

        let mut branch_names = Vec::new();
        let total_branches = Self::enumerate_branches(&func.body, &mut branch_names);
        let actual_total = if total_branches == 0 { 1 } else { total_branches };

        let mut initial_inputs = BTreeMap::new();
        for (i, p_ty) in func.params.iter().enumerate() {
            let val = match p_ty.trim() {
                "bool" => ConcreteVal::Bool(false),
                "unit" => ConcreteVal::Unit,
                "u8" | "u16" | "u32" | "u64" | "usize" | "f32" | "f64" => ConcreteVal::U64(0),
                _ => ConcreteVal::I64(0),
            };
            initial_inputs.insert(param_names[i].clone(), val);
        }

        let wp_engine = DijkstraWpEngine::for_func(func);
        let (logic, declarations, init_sym_env, _) = wp_engine.build_func_declarations(func);

        let mut worklist: Vec<BTreeMap<String, ConcreteVal>> = vec![initial_inputs];
        let mut explored_inputs: BTreeSet<BTreeMap<String, ConcreteVal>> = BTreeSet::new();
        let mut covered_branches: BTreeSet<BranchPoint> = BTreeSet::new();
        let mut explored_input_list: Vec<BTreeMap<String, ConcreteVal>> = Vec::new();
        let mut iterations = 0;

        while let Some(current_input) = worklist.pop() {
            if explored_inputs.contains(&current_input) {
                continue;
            }
            explored_inputs.insert(current_input.clone());
            explored_input_list.push(current_input.clone());
            iterations += 1;

            let concrete_vec: Vec<ConcreteVal> = param_names
                .iter()
                .map(|p| current_input.get(p).cloned().unwrap_or(ConcreteVal::I64(0)))
                .collect();

            let mut path_constraint = PathConstraint::new();
            let mut env = concrete_vec;
            let mut sym_env = init_sym_env.clone();

            let _ = Self::eval_concolic(
                &func.body,
                &mut env,
                &mut sym_env,
                &mut path_constraint,
                0,
                &mut covered_branches,
            );

            if total_branches == 0 {
                covered_branches.insert(BranchPoint {
                    gamma_id: 0,
                    direction: true,
                });
            }

            let current_coverage = (covered_branches.len() as f64) / (actual_total as f64) * 100.0;
            if current_coverage >= self.config.target_coverage as f64 {
                break;
            }

            if iterations >= self.config.max_iterations {
                break;
            }

            for k in 0..path_constraint.decisions.len() {
                if let Some(inverted_formula) = path_constraint.negated_prefix(k) {
                    let mut combined_formula = inverted_formula;
                    for req in &func.requires {
                        if let Ok(req_f) = wp_engine.sym_expr_to_formula(req, &init_sym_env, None) {
                            combined_formula = combined_formula.and(req_f);
                        }
                    }

                    let mut script = String::with_capacity(512);
                    script.push_str(&format!("(set-logic {})\n", logic.smt_name()));
                    for (name, sort) in &declarations {
                        script.push_str(&format!("(declare-const {} {})\n", name, sort.smt_name()));
                    }
                    script.push_str("(assert ");
                    serialize_formula(&combined_formula, logic, &mut script);
                    script.push_str(")\n(check-sat)\n");

                    if let Ok(SmtVerdict::Sat(model)) = prover.check_sat_raw_script(&script) {
                        let mut new_input = current_input.clone();
                        for (idx, p) in param_names.iter().enumerate() {
                            if let Some(val) = model.assignments.get(p) {
                                let p_ty = func.params.get(idx).map(|s| s.as_str()).unwrap_or("i64");
                                let c_val = match val {
                                    SmtValue::Int(n) => coerce_bv_to_param_type(*n as u64, p_ty),
                                    SmtValue::BitVec { val, .. } => {
                                        coerce_bv_to_param_type(*val, p_ty)
                                    }
                                    SmtValue::Bool(b) => ConcreteVal::Bool(*b),
                                    SmtValue::Raw(s) => {
                                        if let Ok(n) = s.parse::<i64>() {
                                            coerce_bv_to_param_type(n as u64, p_ty)
                                        } else {
                                            ConcreteVal::String(s.clone())
                                        }
                                    }
                                };
                                new_input.insert(p.clone(), c_val);
                            }
                        }

                        if !explored_inputs.contains(&new_input) && !worklist.contains(&new_input) {
                            worklist.push(new_input);
                        }
                    }
                }
            }
        }

        let covered_count = covered_branches.len();
        let coverage_ratio = (covered_count as f64) / (actual_total as f64);

        let mut covered_branch_names = Vec::new();
        let mut uncovered_branch_names = Vec::new();

        if total_branches == 0 {
            covered_branch_names.push("linear_path".into());
        } else {
            for gid in 0..(total_branches / 2) {
                let then_pt = BranchPoint {
                    gamma_id: gid,
                    direction: true,
                };
                let else_pt = BranchPoint {
                    gamma_id: gid,
                    direction: false,
                };

                let then_name = format!("gamma_{gid}:then");
                let else_name = format!("gamma_{gid}:else");

                if covered_branches.contains(&then_pt) {
                    covered_branch_names.push(then_name);
                } else {
                    uncovered_branch_names.push(then_name);
                }

                if covered_branches.contains(&else_pt) {
                    covered_branch_names.push(else_name);
                } else {
                    uncovered_branch_names.push(else_name);
                }
            }
        }

        Ok(BranchCoverageReport {
            function_name: func.name.clone(),
            total_branches: actual_total,
            covered_branches: covered_count,
            coverage_ratio,
            all_branches: branch_names,
            covered_branch_names,
            uncovered_branch_names,
            total_iterations: iterations,
            explored_inputs: explored_input_list,
            execution_paths_count: explored_inputs.len(),
        })
    }

    pub fn count_gammas(expr: &WireExpr) -> usize {
        let mut count = 0;
        let mut stack = vec![expr];

        while let Some(e) = stack.pop() {
            match e {
                WireExpr::Gamma(cond, then_b, else_b) => {
                    count += 1;
                    stack.push(else_b);
                    stack.push(then_b);
                    stack.push(cond);
                }
                WireExpr::Let(v, b) | WireExpr::LetMut(v, b) => {
                    stack.push(b);
                    stack.push(v);
                }
                WireExpr::Block(stmts) => {
                    for s in stmts.iter().rev() {
                        stack.push(s);
                    }
                }
                WireExpr::Ret(inner)
                | WireExpr::Unary(_, inner)
                | WireExpr::FieldAccess(inner, _)
                | WireExpr::RegionScope(_, inner) => stack.push(inner),
                WireExpr::Add(l, r)
                | WireExpr::Sub(l, r)
                | WireExpr::Mul(l, r)
                | WireExpr::Le(l, r)
                | WireExpr::Eq(l, r)
                | WireExpr::Binary(_, l, r) => {
                    stack.push(r);
                    stack.push(l);
                }
                WireExpr::AssignMut(_, v, b) => {
                    stack.push(b);
                    stack.push(v);
                }
                WireExpr::Call(_, args)
                | WireExpr::Reuse(_, _, args)
                | WireExpr::RegionAlloc(_, _, args)
                | WireExpr::DialectOp { args, .. } => {
                    for a in args.iter().rev() {
                        stack.push(a);
                    }
                }
                _ => {}
            }
        }
        count
    }

    pub fn enumerate_branches(expr: &WireExpr, names: &mut Vec<String>) -> usize {
        let total_gammas = Self::count_gammas(expr);
        for gid in 0..total_gammas {
            names.push(format!("gamma_{gid}:then"));
            names.push(format!("gamma_{gid}:else"));
        }
        total_gammas * 2
    }

    fn term_to_formula(sym: SymTerm) -> SymFormula {
        match sym {
            SymTerm::Ite(f, _, _) => *f,
            SymTerm::ConstBool(true) => SymFormula::True,
            SymTerm::ConstBool(false) => SymFormula::False,
            other => SymFormula::Eq(other, SymTerm::ConstBool(true)),
        }
    }

    fn formula_to_term(f: SymFormula) -> SymTerm {
        SymTerm::Ite(
            Box::new(f),
            Box::new(SymTerm::ConstBool(true)),
            Box::new(SymTerm::ConstBool(false)),
        )
    }

    fn eval_concolic(
        expr: &WireExpr,
        env: &mut Vec<ConcreteVal>,
        sym_env: &mut Vec<SymTerm>,
        path_constraint: &mut PathConstraint,
        base_gid: usize,
        covered_branches: &mut BTreeSet<BranchPoint>,
    ) -> Result<ConcolicFlow, ConcolicError> {
        macro_rules! step_pair {
            ($e:expr, $gid:expr) => {
                match Self::eval_concolic($e, env, sym_env, path_constraint, $gid, covered_branches)?
                {
                    ConcolicFlow::Val(cv, cs) => (cv, cs),
                    ConcolicFlow::Return => return Ok(ConcolicFlow::Return),
                }
            };
        }

        match expr {
            WireExpr::ConstI64(n) => Ok(ConcolicFlow::Val(
                ConcreteVal::I64(*n),
                SymTerm::ConstInt(*n),
            )),
            WireExpr::ConstU64(n) | WireExpr::ConstF64(n) => Ok(ConcolicFlow::Val(
                ConcreteVal::U64(*n),
                SymTerm::ConstBv(*n, 64),
            )),
            WireExpr::ConstBool(b) => Ok(ConcolicFlow::Val(
                ConcreteVal::Bool(*b),
                SymTerm::ConstBool(*b),
            )),
            WireExpr::ConstUnit
            | WireExpr::Dup(_)
            | WireExpr::Drop(_)
            | WireExpr::DropReuse(_) => {
                Ok(ConcolicFlow::Val(ConcreteVal::Unit, SymTerm::ConstInt(0)))
            }
            WireExpr::Var(idx) => {
                let depth = env.len();
                let i = *idx as usize;
                if i < depth {
                    Ok(ConcolicFlow::Val(
                        env[depth - 1 - i].clone(),
                        sym_env[depth - 1 - i].clone(),
                    ))
                } else {
                    Err(ConcolicError::Eval(format!("Unbound Var({idx})")))
                }
            }
            WireExpr::FreeVar(name) => {
                Err(ConcolicError::Eval(format!("Unbound FreeVar({name})")))
            }
            WireExpr::RegionScope(_, inner) => {
                Self::eval_concolic(inner, env, sym_env, path_constraint, base_gid, covered_branches)
            }
            WireExpr::Add(l, r) => {
                let r_gid = base_gid + Self::count_gammas(l);
                let (lv, ls) = step_pair!(l, base_gid);
                let (rv, rs) = step_pair!(r, r_gid);
                let cv = eval_binop("+", lv, rv).map_err(|e| ConcolicError::Eval(e.to_string()))?;
                Ok(ConcolicFlow::Val(
                    cv,
                    SymTerm::Add(Box::new(ls), Box::new(rs)),
                ))
            }
            WireExpr::Sub(l, r) => {
                let r_gid = base_gid + Self::count_gammas(l);
                let (lv, ls) = step_pair!(l, base_gid);
                let (rv, rs) = step_pair!(r, r_gid);
                let cv = eval_binop("-", lv, rv).map_err(|e| ConcolicError::Eval(e.to_string()))?;
                Ok(ConcolicFlow::Val(
                    cv,
                    SymTerm::Sub(Box::new(ls), Box::new(rs)),
                ))
            }
            WireExpr::Mul(l, r) => {
                let r_gid = base_gid + Self::count_gammas(l);
                let (lv, ls) = step_pair!(l, base_gid);
                let (rv, rs) = step_pair!(r, r_gid);
                let cv = eval_binop("*", lv, rv).map_err(|e| ConcolicError::Eval(e.to_string()))?;
                Ok(ConcolicFlow::Val(
                    cv,
                    SymTerm::Mul(Box::new(ls), Box::new(rs)),
                ))
            }
            WireExpr::Le(l, r) => {
                let r_gid = base_gid + Self::count_gammas(l);
                let (lv, ls) = step_pair!(l, base_gid);
                let (rv, rs) = step_pair!(r, r_gid);
                let cv =
                    eval_binop("<=", lv, rv).map_err(|e| ConcolicError::Eval(e.to_string()))?;
                Ok(ConcolicFlow::Val(
                    cv,
                    Self::formula_to_term(SymFormula::Le(ls, rs)),
                ))
            }
            WireExpr::Eq(l, r) => {
                let r_gid = base_gid + Self::count_gammas(l);
                let (lv, ls) = step_pair!(l, base_gid);
                let (rv, rs) = step_pair!(r, r_gid);
                let cv =
                    eval_binop("==", lv, rv).map_err(|e| ConcolicError::Eval(e.to_string()))?;
                Ok(ConcolicFlow::Val(
                    cv,
                    Self::formula_to_term(SymFormula::Eq(ls, rs)),
                ))
            }
            WireExpr::Binary(op, l, r) => {
                let r_gid = base_gid + Self::count_gammas(l);
                if op == "&&" || op == "and" {
                    let (lv, ls) = step_pair!(l, base_gid);
                    let lf = Self::term_to_formula(ls);
                    if lv == ConcreteVal::Bool(false) {
                        return Ok(ConcolicFlow::Val(
                            ConcreteVal::Bool(false),
                            Self::formula_to_term(lf),
                        ));
                    }
                    let (rv, rs) = step_pair!(r, r_gid);
                    let cv = eval_binop("&&", lv, rv)
                        .map_err(|e| ConcolicError::Eval(e.to_string()))?;
                    return Ok(ConcolicFlow::Val(
                        cv,
                        Self::formula_to_term(lf.and(Self::term_to_formula(rs))),
                    ));
                }
                if op == "||" || op == "or" {
                    let (lv, ls) = step_pair!(l, base_gid);
                    let lf = Self::term_to_formula(ls);
                    if lv == ConcreteVal::Bool(true) {
                        return Ok(ConcolicFlow::Val(
                            ConcreteVal::Bool(true),
                            Self::formula_to_term(lf),
                        ));
                    }
                    let (rv, rs) = step_pair!(r, r_gid);
                    let cv = eval_binop("||", lv, rv)
                        .map_err(|e| ConcolicError::Eval(e.to_string()))?;
                    return Ok(ConcolicFlow::Val(
                        cv,
                        Self::formula_to_term(lf.or(Self::term_to_formula(rs))),
                    ));
                }

                let (lv, ls) = step_pair!(l, base_gid);
                let (rv, rs) = step_pair!(r, r_gid);
                let cv = eval_binop(op, lv, rv).map_err(|e| ConcolicError::Eval(e.to_string()))?;
                let st = match op.as_str() {
                    "+" => SymTerm::Add(Box::new(ls), Box::new(rs)),
                    "-" => SymTerm::Sub(Box::new(ls), Box::new(rs)),
                    "*" => SymTerm::Mul(Box::new(ls), Box::new(rs)),
                    "/" | "div" => SymTerm::Div(Box::new(ls), Box::new(rs)),
                    "%" | "mod" => SymTerm::Mod(Box::new(ls), Box::new(rs)),
                    "&" => SymTerm::BitAnd(Box::new(ls), Box::new(rs)),
                    "|" => SymTerm::BitOr(Box::new(ls), Box::new(rs)),
                    "^" => SymTerm::BitXor(Box::new(ls), Box::new(rs)),
                    "<<" => SymTerm::Shl(Box::new(ls), Box::new(rs)),
                    ">>" => SymTerm::Shr(Box::new(ls), Box::new(rs)),
                    "<" => Self::formula_to_term(SymFormula::Lt(ls, rs)),
                    "<=" => Self::formula_to_term(SymFormula::Le(ls, rs)),
                    ">" => Self::formula_to_term(SymFormula::Gt(ls, rs)),
                    ">=" => Self::formula_to_term(SymFormula::Ge(ls, rs)),
                    "==" => Self::formula_to_term(SymFormula::Eq(ls, rs)),
                    "!=" => Self::formula_to_term(SymFormula::Neq(ls, rs)),
                    "=>" => Self::formula_to_term(
                        Self::term_to_formula(ls).implies(Self::term_to_formula(rs)),
                    ),
                    _ => return Err(ConcolicError::Eval(format!("Unsupported binary op '{op}'"))),
                };
                Ok(ConcolicFlow::Val(cv, st))
            }
            WireExpr::Unary(op, inner) => {
                let (v, s) = step_pair!(inner, base_gid);
                match op.as_str() {
                    "-" => match v {
                        ConcreteVal::I64(n) => Ok(ConcolicFlow::Val(
                            ConcreteVal::I64(n.wrapping_neg()),
                            SymTerm::Neg(Box::new(s)),
                        )),
                        ConcreteVal::U64(n) => Ok(ConcolicFlow::Val(
                            ConcreteVal::U64(n.wrapping_neg()),
                            SymTerm::Neg(Box::new(s)),
                        )),
                        _ => Err(ConcolicError::Eval("Unary - on non-integer".into())),
                    },
                    "~" => match v {
                        ConcreteVal::I64(n) => Ok(ConcolicFlow::Val(
                            ConcreteVal::I64(!n),
                            SymTerm::BitNot(Box::new(s)),
                        )),
                        ConcreteVal::U64(n) => Ok(ConcolicFlow::Val(
                            ConcreteVal::U64(!n),
                            SymTerm::BitNot(Box::new(s)),
                        )),
                        _ => Err(ConcolicError::Eval("Unary ~ on non-integer".into())),
                    },
                    "!" | "not" => match v {
                        ConcreteVal::Bool(b) => {
                            let f = SymFormula::Not(Box::new(Self::term_to_formula(s)));
                            Ok(ConcolicFlow::Val(
                                ConcreteVal::Bool(!b),
                                Self::formula_to_term(f),
                            ))
                        }
                        ConcreteVal::I64(n) if op == "!" && infer_term_sort(&s) != Some(SmtSort::Bool) => {
                            Ok(ConcolicFlow::Val(
                                ConcreteVal::I64(!n),
                                SymTerm::BitNot(Box::new(s)),
                            ))
                        }
                        ConcreteVal::U64(n) if op == "!" => Ok(ConcolicFlow::Val(
                            ConcreteVal::U64(!n),
                            SymTerm::BitNot(Box::new(s)),
                        )),
                        _ => Err(ConcolicError::Eval("Unary ! type mismatch".into())),
                    },
                    _ => Err(ConcolicError::Eval(format!("Unsupported unary op '{op}'"))),
                }
            }
            WireExpr::Let(val_expr, body_expr) | WireExpr::LetMut(val_expr, body_expr) => {
                let b_gid = base_gid + Self::count_gammas(val_expr);
                let (cv, cs) = step_pair!(val_expr, base_gid);
                env.push(cv);
                sym_env.push(cs);
                let res = Self::eval_concolic(
                    body_expr,
                    env,
                    sym_env,
                    path_constraint,
                    b_gid,
                    covered_branches,
                );
                env.pop();
                sym_env.pop();
                res
            }
            WireExpr::AssignMut(target, val_expr, body_expr) => {
                let b_gid = base_gid + Self::count_gammas(val_expr);
                let (cv, cs) = step_pair!(val_expr, base_gid);
                let t_idx = *target as usize;
                if t_idx >= env.len() {
                    return Err(ConcolicError::Eval(format!(
                        "Unbound AssignMut({target})"
                    )));
                }
                let pos = env.len() - 1 - t_idx;
                let prev_c = std::mem::replace(&mut env[pos], cv);
                let prev_s = std::mem::replace(&mut sym_env[pos], cs);
                let res = Self::eval_concolic(
                    body_expr,
                    env,
                    sym_env,
                    path_constraint,
                    b_gid,
                    covered_branches,
                );
                env[pos] = prev_c;
                sym_env[pos] = prev_s;
                res
            }
            WireExpr::Gamma(cond, then_b, else_b) => {
                let this_gid = base_gid;
                let cond_base = this_gid + 1;
                let then_base = cond_base + Self::count_gammas(cond);
                let else_base = then_base + Self::count_gammas(then_b);

                let (c_val, c_sym) = step_pair!(cond, cond_base);
                let cond_formula = Self::term_to_formula(c_sym);

                match c_val {
                    ConcreteVal::Bool(true) => {
                        covered_branches.insert(BranchPoint {
                            gamma_id: this_gid,
                            direction: true,
                        });
                        path_constraint.push(BranchDecision {
                            gamma_id: this_gid,
                            branch_name: format!("gamma_{this_gid}:then"),
                            condition_formula: cond_formula,
                            taken: true,
                        });
                        Self::eval_concolic(
                            then_b,
                            env,
                            sym_env,
                            path_constraint,
                            then_base,
                            covered_branches,
                        )
                    }
                    ConcreteVal::Bool(false) => {
                        covered_branches.insert(BranchPoint {
                            gamma_id: this_gid,
                            direction: false,
                        });
                        path_constraint.push(BranchDecision {
                            gamma_id: this_gid,
                            branch_name: format!("gamma_{this_gid}:else"),
                            condition_formula: cond_formula,
                            taken: false,
                        });
                        Self::eval_concolic(
                            else_b,
                            env,
                            sym_env,
                            path_constraint,
                            else_base,
                            covered_branches,
                        )
                    }
                    _ => Err(ConcolicError::Eval("Gamma condition not boolean".into())),
                }
            }
            WireExpr::Ret(inner) => {
                let _ = step_pair!(inner, base_gid);
                Ok(ConcolicFlow::Return)
            }
            WireExpr::Block(stmts) => {
                let mut last = (ConcreteVal::Unit, SymTerm::ConstInt(0));
                let mut current_base = base_gid;
                for s in stmts {
                    let s_gammas = Self::count_gammas(s);
                    match Self::eval_concolic(
                        s,
                        env,
                        sym_env,
                        path_constraint,
                        current_base,
                        covered_branches,
                    )? {
                        ConcolicFlow::Val(cv, cs) => last = (cv, cs),
                        ConcolicFlow::Return => return Ok(ConcolicFlow::Return),
                    }
                    current_base += s_gammas;
                }
                Ok(ConcolicFlow::Val(last.0, last.1))
            }
            other => Err(ConcolicError::Eval(format!(
                "Unhandled expression: {other:?}"
            ))),
        }
    }
}
