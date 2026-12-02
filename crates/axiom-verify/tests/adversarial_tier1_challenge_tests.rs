#![forbid(unsafe_code)]

//! Adversarial Empirical Challenge Suite for Milestone P2-M2b Tier 1 (`crates/axiom-verify`).
//!
//! Stress-tests:
//! 1. Backward substitution of `ret`: strict absence of `ret` from VC declarations, SMT queries, and counterexample models.
//! 2. SMT session stress: rapid consecutive queries over persistent Z3 driver, verifying push/pop frame scope isolation.
//! 3. CEGIS immutability attacks: tampering matrix against requires, ensures, params, borrows, ret_type, effects.
//! 4. Preflight attacks: vacuous preconditions and unachievable contracts rejected before synthesis.
//! 5. CEGIS bounded iteration and counterexample pruning stress.

use axiom_codec::wire::ast::{WireExpr, WireFunc};
use axiom_verify::tier1::{
    compute_wp, CegisConfig, CegisEngine, CegisFailure, DijkstraWpEngine, SmtError, SmtLogic,
    SmtProver, SmtSort, SmtVerdict, SymFormula, SymTerm, VCGen, VerificationCondition, Z3Config,
    Z3ProcessDriver, SMT_COUNTEREXAMPLE_SCHEMA,
};

// ============================================================================
// Helper: Recursive AST Inspection for Strict Absence of Target Variable
// ============================================================================

fn formula_contains_var(formula: &SymFormula, target: &str) -> bool {
    match formula {
        SymFormula::True | SymFormula::False => false,
        SymFormula::Eq(l, r)
        | SymFormula::Neq(l, r)
        | SymFormula::Lt(l, r)
        | SymFormula::Le(l, r)
        | SymFormula::Gt(l, r)
        | SymFormula::Ge(l, r) => term_contains_var(l, target) || term_contains_var(r, target),
        SymFormula::Not(f) => formula_contains_var(f, target),
        SymFormula::And(fs) | SymFormula::Or(fs) => {
            fs.iter().any(|f| formula_contains_var(f, target))
        }
        SymFormula::Implies(p, q) => formula_contains_var(p, target) || formula_contains_var(q, target),
    }
}

fn term_contains_var(term: &SymTerm, target: &str) -> bool {
    match term {
        SymTerm::Var(name, _) => name == target,
        SymTerm::ConstInt(_)
        | SymTerm::ConstBv(_, _)
        | SymTerm::SignedConstBv(_, _)
        | SymTerm::ConstBool(_) => false,
        SymTerm::Add(l, r)
        | SymTerm::Sub(l, r)
        | SymTerm::Mul(l, r)
        | SymTerm::Div(l, r)
        | SymTerm::Mod(l, r)
        | SymTerm::BitAnd(l, r)
        | SymTerm::BitOr(l, r)
        | SymTerm::BitXor(l, r)
        | SymTerm::Shl(l, r)
        | SymTerm::Shr(l, r) => term_contains_var(l, target) || term_contains_var(r, target),
        SymTerm::Neg(e) | SymTerm::BitNot(e) => term_contains_var(e, target),
        SymTerm::Ite(c, t, e) => {
            formula_contains_var(c, target)
                || term_contains_var(t, target)
                || term_contains_var(e, target)
        }
        SymTerm::FuncApp(name, args, _) => {
            name == target || args.iter().any(|a| term_contains_var(a, target))
        }
    }
}

// ============================================================================
// CHALLENGE SUITE 1: `ret` Backward Substitution Verification
// ============================================================================

#[test]
fn test_adversarial_ret_strictly_absent_from_vc_declarations_and_formula() {
    let vcgen = DijkstraWpEngine::new(false);

    // Shape A: Simple return
    let func_a = WireFunc::new(
        "simple_ret",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(1))),
    )
    .with_contracts(
        vec![false],
        vec![WireExpr::Binary(
            ">=".into(),
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::ConstI64(0)),
        )],
        vec![WireExpr::Binary(
            ">".into(),
            Box::new(WireExpr::FreeVar("ret".into())),
            Box::new(WireExpr::Var(0)),
        )],
    );

    // Shape B: Conditional Gamma return
    let cond = WireExpr::Binary(
        ">".into(),
        Box::new(WireExpr::Var(0)),
        Box::new(WireExpr::ConstI64(0)),
    );
    let then_b = WireExpr::Mul(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(2)));
    let else_b = WireExpr::Sub(Box::new(WireExpr::ConstI64(0)), Box::new(WireExpr::Var(0)));
    let gamma_body = WireExpr::Gamma(Box::new(cond), Box::new(then_b), Box::new(else_b));

    let func_b = WireFunc::new(
        "gamma_ret",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        gamma_body,
    )
    .with_contracts(
        vec![false],
        vec![],
        vec![WireExpr::Binary(
            ">=".into(),
            Box::new(WireExpr::FreeVar("ret".into())),
            Box::new(WireExpr::ConstI64(0)),
        )],
    );

    // Shape C: Let binding + multi-clause ensures
    let let_body = WireExpr::Let(
        Box::new(WireExpr::Add(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::ConstI64(10)),
        )),
        Box::new(WireExpr::Mul(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::ConstI64(2)),
        )),
    );

    let func_c = WireFunc::new(
        "let_ret",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        let_body,
    )
    .with_contracts(
        vec![false],
        vec![WireExpr::Binary(
            ">".into(),
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::ConstI64(0)),
        )],
        vec![
            WireExpr::Binary(
                ">".into(),
                Box::new(WireExpr::FreeVar("ret".into())),
                Box::new(WireExpr::ConstI64(20)),
            ),
            WireExpr::Binary(
                "!=".into(),
                Box::new(WireExpr::FreeVar("ret".into())),
                Box::new(WireExpr::ConstI64(0)),
            ),
        ],
    );

    let test_funcs = vec![func_a, func_b, func_c];

    for f in &test_funcs {
        let vcs = vcgen.generate_vcs(f).expect("VC generation must succeed");
        assert!(!vcs.is_empty(), "Function {} must generate VCs", f.name);

        for vc in &vcs {
            // Invariant 1: "ret" MUST NOT appear in declarations
            for (decl_name, _) in &vc.declarations {
                assert_ne!(
                    decl_name, "ret",
                    "Violation in {}: 'ret' appeared as an unconstrained declared variable!",
                    vc.obligation_name
                );
            }

            // Invariant 2: "ret" MUST NOT appear in SMT-LIB2 string declarations
            assert!(
                !vc.smt_lib2.contains("(declare-const ret "),
                "SMT script declares 'ret':\n{}",
                vc.smt_lib2
            );
            assert!(
                !vc.smt_lib2.contains("(declare-fun ret "),
                "SMT script declares 'ret':\n{}",
                vc.smt_lib2
            );

            // Invariant 3: Recursive symbolic formula inspection must contain ZERO instances of Var("ret")
            assert!(
                !formula_contains_var(&vc.formula, "ret"),
                "Formula contains un-substituted 'ret' variable in {}",
                vc.obligation_name
            );
        }
    }
}

#[test]
fn test_adversarial_ret_strictly_absent_from_counterexample_model_variables() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must be available");

    // Buggy function: returns x + 1 instead of x - 1
    // req: x > 0
    // ens: ret < x
    let x = WireExpr::Var(0);
    let ret = WireExpr::FreeVar("ret".into());
    let req = WireExpr::Binary(">".into(), Box::new(x.clone()), Box::new(WireExpr::ConstI64(0)));
    let ens = WireExpr::Binary("<".into(), Box::new(ret), Box::new(x.clone()));
    let body = WireExpr::Add(Box::new(x), Box::new(WireExpr::ConstI64(1)));

    let buggy_fn = WireFunc::new(
        "buggy_ret_isolation",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        body,
    )
    .with_contracts(vec![false], vec![req], vec![ens]);

    let vc = compute_wp(&buggy_fn).expect("VC generation must succeed");
    let verdict = prover.verify(&vc).expect("Z3 query must succeed");

    match verdict {
        SmtVerdict::Sat(model) => {
            // Invariant: Z3 model assignments must NOT contain "ret"
            assert!(
                !model.assignments.contains_key("ret"),
                "Z3 model assignments leaked 'ret' variable: {:?}",
                model.assignments
            );
            // It should only contain the input parameter variable
            assert!(
                model.assignments.contains_key("v_1"),
                "Z3 model assignments must contain parameter 'v_1'"
            );

            // Synthesize counterexample and verify schema and model inputs
            let cex = axiom_verify::tier1::counterexample::synthesize_counterexample(
                &buggy_fn,
                &model.raw_sexpr,
                None,
            )
            .expect("Counterexample synthesis must succeed");

            assert_eq!(cex.schema, SMT_COUNTEREXAMPLE_SCHEMA);
            assert_eq!(cex.function_name, "buggy_ret_isolation");
            assert_eq!(cex.violated_clause_index, 0);

            // Invariant: counterexample_model.inputs must strictly NOT have "ret"
            assert!(
                !cex.counterexample_model.inputs.contains_key("ret"),
                "Counterexample inputs leaked 'ret' variable: {:?}",
                cex.counterexample_model.inputs
            );
            assert!(
                cex.counterexample_model.inputs.contains_key("v_1"),
                "Counterexample inputs must contain parameter 'v_1'"
            );

            // Evaluated return is tracked separately and correctly
            assert!(
                matches!(
                    cex.counterexample_model.evaluated_return,
                    axiom_verify::tier1::ConcreteVal::I64(_)
                ),
                "Evaluated return must be an I64 value"
            );
        }
        other => panic!("Expected Sat verdict for buggy function, got {other:?}"),
    }
}

// ============================================================================
// CHALLENGE SUITE 2: Persistent SMT Session Stress & Push/Pop Scope Isolation
// ============================================================================

#[test]
fn test_adversarial_smt_push_pop_scope_isolation_stress() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must be available");

    // Stress test: 60 rapid alternating queries with conflicting declarations of `v_1`
    // Iteration 3k+0: v_1 is Int, assertion: v_1 > 0 => v_1 >= 1 (Unsat on negation)
    // Iteration 3k+1: v_1 is (_ BitVec 64), assertion: (bvand v_1 #x0) == #x0 (Unsat on negation)
    // Iteration 3k+2: v_1 is Bool, assertion: v_1 == v_1 (Unsat on negation)
    //
    // If (push 1) / (pop 1) leaked ANY declaration, Z3 would crash with sort mismatch or redeclaration!

    for iter in 0..60 {
        match iter % 3 {
            0 => {
                // Int query
                let decls = vec![("v_1".to_string(), SmtSort::Int)];
                let formula = SymFormula::Implies(
                    Box::new(SymFormula::Gt(
                        SymTerm::Var("v_1".into(), SmtSort::Int),
                        SymTerm::ConstInt(0),
                    )),
                    Box::new(SymFormula::Ge(
                        SymTerm::Var("v_1".into(), SmtSort::Int),
                        SymTerm::ConstInt(1),
                    )),
                );
                let vc = VerificationCondition {
                    func_name: format!("stress_int_{iter}"),
                    obligation_name: format!("obl_int_{iter}"),
                    clause_index: 0,
                    clause_description: "int ordering".into(),
                    logic: SmtLogic::QfLia,
                    declarations: decls,
                    formula,
                    smt_lib2: String::new(),
                    blake3_digest: [iter as u8; 32],
                };
                let verdict = prover.verify(&vc).expect("Int query must succeed");
                assert_eq!(verdict, SmtVerdict::Unsat, "Int query #{iter} must be Unsat");
            }
            1 => {
                // BitVec(64) query with same variable name "v_1"
                let decls = vec![("v_1".to_string(), SmtSort::BitVec(64))];
                let formula = SymFormula::Eq(
                    SymTerm::BitAnd(
                        Box::new(SymTerm::Var("v_1".into(), SmtSort::BitVec(64))),
                        Box::new(SymTerm::ConstBv(0, 64)),
                    ),
                    SymTerm::ConstBv(0, 64),
                );
                let vc = VerificationCondition {
                    func_name: format!("stress_bv_{iter}"),
                    obligation_name: format!("obl_bv_{iter}"),
                    clause_index: 0,
                    clause_description: "bv masking".into(),
                    logic: SmtLogic::QfBv,
                    declarations: decls,
                    formula,
                    smt_lib2: String::new(),
                    blake3_digest: [iter as u8; 32],
                };
                let verdict = prover.verify(&vc).expect("BitVec query must succeed");
                assert_eq!(verdict, SmtVerdict::Unsat, "BitVec query #{iter} must be Unsat");
            }
            2 => {
                // Bool query with same variable name "v_1"
                let decls = vec![("v_1".to_string(), SmtSort::Bool)];
                let formula = SymFormula::Eq(
                    SymTerm::Var("v_1".into(), SmtSort::Bool),
                    SymTerm::Var("v_1".into(), SmtSort::Bool),
                );
                let vc = VerificationCondition {
                    func_name: format!("stress_bool_{iter}"),
                    obligation_name: format!("obl_bool_{iter}"),
                    clause_index: 0,
                    clause_description: "bool reflexivity".into(),
                    logic: SmtLogic::All,
                    declarations: decls,
                    formula,
                    smt_lib2: String::new(),
                    blake3_digest: [iter as u8; 32],
                };
                let verdict = prover.verify(&vc).expect("Bool query must succeed");
                assert_eq!(verdict, SmtVerdict::Unsat, "Bool query #{iter} must be Unsat");
            }
            _ => unreachable!(),
        }
    }
}

#[test]
fn test_adversarial_smt_frame_underflow_protection() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must be available");

    // Prover starts at depth 0. Popping must return Err(FrameUnderflow)
    let err = prover.pop().expect_err("Popping at depth 0 must error");
    assert_eq!(err, SmtError::FrameUnderflow);

    // After push, pop succeeds
    prover.push().expect("Push must succeed");
    prover.pop().expect("Pop must succeed");

    // Second pop at depth 0 must error again
    let err2 = prover.pop().expect_err("Second pop at depth 0 must error");
    assert_eq!(err2, SmtError::FrameUnderflow);
}

#[test]
fn test_adversarial_smt_raw_script_push_pop_isolation() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must be available");

    // Frame 1: declare x as Int, assert x == 10, check-sat
    let script1 = "(declare-const x Int)\n(assert (= x 10))\n(check-sat)";
    let v1 = prover
        .check_sat_raw(script1)
        .expect("Script 1 must execute cleanly");
    assert!(matches!(v1, SmtVerdict::Sat(_)));

    // Frame 2: declare x as (_ BitVec 64) (different sort!), assert x == #x0000000000000020
    let script2 = "(declare-const x (_ BitVec 64))\n(assert (= x #x0000000000000020))\n(check-sat)";
    let v2 = prover
        .check_sat_raw(script2)
        .expect("Script 2 must execute cleanly without sort conflict");
    assert!(matches!(v2, SmtVerdict::Sat(_)));

    // Frame 3: unsat assertion
    let script3 = "(declare-const x Int)\n(assert (> x 10))\n(assert (< x 5))\n(check-sat)";
    let v3 = prover
        .check_sat_raw(script3)
        .expect("Script 3 must execute cleanly");
    assert_eq!(v3, SmtVerdict::Unsat);
}

// ============================================================================
// CHALLENGE SUITE 3: CEGIS Immutability Attacks
// ============================================================================

#[test]
fn test_adversarial_cegis_tampering_requires_matrix() {
    let orig = WireFunc::new(
        "matrix_fn",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Var(0),
    )
    .with_contracts(
        vec![false],
        vec![
            WireExpr::Binary(
                ">".into(),
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::ConstI64(10)),
            ),
            WireExpr::Binary(
                "<".into(),
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::ConstI64(100)),
            ),
        ],
        vec![WireExpr::Binary(
            ">".into(),
            Box::new(WireExpr::FreeVar("ret".into())),
            Box::new(WireExpr::ConstI64(0)),
        )],
    );

    // Tampering 1: Remove all requires clauses
    let mut tampered1 = orig.clone();
    tampered1.requires = vec![];
    assert!(matches!(
        CegisEngine::assert_contract_immutability(&orig, &tampered1),
        Err(CegisFailure::InvariantViolation(msg)) if msg.contains("requires")
    ));

    // Tampering 2: Weaken requirement (> 10 replaced with > 0)
    let mut tampered2 = orig.clone();
    tampered2.requires[0] = WireExpr::Binary(
        ">".into(),
        Box::new(WireExpr::Var(0)),
        Box::new(WireExpr::ConstI64(0)),
    );
    assert!(matches!(
        CegisEngine::assert_contract_immutability(&orig, &tampered2),
        Err(CegisFailure::InvariantViolation(msg)) if msg.contains("requires")
    ));

    // Tampering 3: Add an extra requirement
    let mut tampered3 = orig.clone();
    tampered3.requires.push(WireExpr::ConstBool(true));
    assert!(matches!(
        CegisEngine::assert_contract_immutability(&orig, &tampered3),
        Err(CegisFailure::InvariantViolation(msg)) if msg.contains("requires")
    ));

    // Tampering 4: Reorder requirement clauses
    let mut tampered4 = orig.clone();
    tampered4.requires.swap(0, 1);
    assert!(matches!(
        CegisEngine::assert_contract_immutability(&orig, &tampered4),
        Err(CegisFailure::InvariantViolation(msg)) if msg.contains("requires")
    ));
}

#[test]
fn test_adversarial_cegis_tampering_ensures_matrix() {
    let orig = WireFunc::new(
        "ens_matrix_fn",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Var(0),
    )
    .with_contracts(
        vec![false],
        vec![],
        vec![
            WireExpr::Binary(
                ">".into(),
                Box::new(WireExpr::FreeVar("ret".into())),
                Box::new(WireExpr::ConstI64(0)),
            ),
            WireExpr::Binary(
                "<=".into(),
                Box::new(WireExpr::FreeVar("ret".into())),
                Box::new(WireExpr::ConstI64(100)),
            ),
        ],
    );

    // Tampering 1: Drop one ensures clause
    let mut t1 = orig.clone();
    t1.ensures.pop();
    assert!(matches!(
        CegisEngine::assert_contract_immutability(&orig, &t1),
        Err(CegisFailure::InvariantViolation(msg)) if msg.contains("ensures")
    ));

    // Tampering 2: Weaken ensures (> 0 replaced with >= 0)
    let mut t2 = orig.clone();
    t2.ensures[0] = WireExpr::Binary(
        ">=".into(),
        Box::new(WireExpr::FreeVar("ret".into())),
        Box::new(WireExpr::ConstI64(0)),
    );
    assert!(matches!(
        CegisEngine::assert_contract_immutability(&orig, &t2),
        Err(CegisFailure::InvariantViolation(msg)) if msg.contains("ensures")
    ));

    // Tampering 3: Trivializing ensures (replacing with true)
    let mut t3 = orig.clone();
    t3.ensures = vec![WireExpr::ConstBool(true)];
    assert!(matches!(
        CegisEngine::assert_contract_immutability(&orig, &t3),
        Err(CegisFailure::InvariantViolation(msg)) if msg.contains("ensures")
    ));
}

#[test]
fn test_adversarial_cegis_tampering_signatures_matrix() {
    let orig = WireFunc::new(
        "sig_fn",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Var(0),
    )
    .with_contracts(
        vec![false],
        vec![WireExpr::ConstBool(true)],
        vec![WireExpr::ConstBool(true)],
    );

    // Tampering 1: Param type changed from i64 to u64
    let mut t1 = orig.clone();
    t1.params = vec!["u64".into()];
    assert!(matches!(
        CegisEngine::assert_contract_immutability(&orig, &t1),
        Err(CegisFailure::InvariantViolation(msg)) if msg.contains("params")
    ));

    // Tampering 2: Adding an extra parameter
    let mut t2 = orig.clone();
    t2.params.push("i64".into());
    assert!(matches!(
        CegisEngine::assert_contract_immutability(&orig, &t2),
        Err(CegisFailure::InvariantViolation(msg)) if msg.contains("params")
    ));

    // Tampering 3: Mutating param_borrows flag
    let mut t3 = orig.clone();
    t3.param_borrows = vec![true];
    assert!(matches!(
        CegisEngine::assert_contract_immutability(&orig, &t3),
        Err(CegisFailure::InvariantViolation(msg)) if msg.contains("param_borrows")
    ));

    // Tampering 4: Return type changed from i64 to bool
    let mut t4 = orig.clone();
    t4.ret_type = "bool".into();
    assert!(matches!(
        CegisEngine::assert_contract_immutability(&orig, &t4),
        Err(CegisFailure::InvariantViolation(msg)) if msg.contains("ret_type")
    ));

    // Tampering 5: Effect row changed from ["pure"] to ["io"]
    let mut t5 = orig.clone();
    t5.effects = vec!["io".into()];
    assert!(matches!(
        CegisEngine::assert_contract_immutability(&orig, &t5),
        Err(CegisFailure::InvariantViolation(msg)) if msg.contains("effects")
    ));
}

// ============================================================================
// CHALLENGE SUITE 4: Preflight Contract Sanity Attacks
// ============================================================================

#[test]
fn test_adversarial_preflight_contradictory_preconditions() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must be available");
    let cegis = CegisEngine::default();

    // Case 1: Explicit false in requires
    let f1 = WireFunc::new(
        "preflight_explicit_false",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::ConstI64(42),
    )
    .with_contracts(
        vec![false],
        vec![WireExpr::ConstBool(false)],
        vec![WireExpr::ConstBool(true)],
    );

    let err1 = cegis
        .preflight_contract_sanity(&f1, &mut prover)
        .expect_err("Explicit false precondition must be rejected");
    assert!(matches!(err1, CegisFailure::VacuousPrecondition { .. }));

    let repair_err1 = cegis
        .repair_loop(&f1, &mut prover)
        .expect_err("Repair loop must abort on vacuous precondition");
    assert!(matches!(repair_err1, CegisFailure::VacuousPrecondition { .. }));

    // Case 2: Multi-clause arithmetic contradiction: x > 100 && x < 50
    let x = WireExpr::Var(0);
    let f2 = WireFunc::new(
        "preflight_arith_unsat",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::ConstI64(0),
    )
    .with_contracts(
        vec![false],
        vec![
            WireExpr::Binary(">".into(), Box::new(x.clone()), Box::new(WireExpr::ConstI64(100))),
            WireExpr::Binary("<".into(), Box::new(x), Box::new(WireExpr::ConstI64(50))),
        ],
        vec![WireExpr::ConstBool(true)],
    );

    let err2 = cegis
        .preflight_contract_sanity(&f2, &mut prover)
        .expect_err("Contradictory arithmetic precondition must be rejected");
    assert!(matches!(err2, CegisFailure::VacuousPrecondition { .. }));

    // Case 3: Multi-variable joint contradiction (bounded away from 64-bit signed overflow):
    // 10 < x < 1000, 10 < y < 1000, x + y < 5
    let vx = WireExpr::Var(1);
    let vy = WireExpr::Var(0);
    let f3 = WireFunc::new(
        "preflight_multivar_unsat",
        vec!["i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::ConstI64(0),
    )
    .with_contracts(
        vec![false, false],
        vec![
            WireExpr::Binary(">".into(), Box::new(vx.clone()), Box::new(WireExpr::ConstI64(10))),
            WireExpr::Binary("<".into(), Box::new(vx.clone()), Box::new(WireExpr::ConstI64(1000))),
            WireExpr::Binary(">".into(), Box::new(vy.clone()), Box::new(WireExpr::ConstI64(10))),
            WireExpr::Binary("<".into(), Box::new(vy.clone()), Box::new(WireExpr::ConstI64(1000))),
            WireExpr::Binary(
                "<".into(),
                Box::new(WireExpr::Add(Box::new(vx), Box::new(vy))),
                Box::new(WireExpr::ConstI64(5)),
            ),
        ],
        vec![WireExpr::ConstBool(true)],
    );

    let err3 = cegis
        .preflight_contract_sanity(&f3, &mut prover)
        .expect_err("Multi-variable contradictory precondition must be rejected");
    assert!(matches!(err3, CegisFailure::VacuousPrecondition { .. }));
}

#[test]
fn test_adversarial_preflight_unachievable_contracts() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must be available");
    let cegis = CegisEngine::default();

    // Case 1: Self-contradictory postcondition: ret > ret
    let ret = WireExpr::FreeVar("ret".into());
    let f1 = WireFunc::new(
        "preflight_self_contradiction",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Var(0),
    )
    .with_contracts(
        vec![false],
        vec![],
        vec![WireExpr::Binary(
            ">".into(),
            Box::new(ret.clone()),
            Box::new(ret.clone()),
        )],
    );

    let err1 = cegis
        .preflight_contract_sanity(&f1, &mut prover)
        .expect_err("ret > ret must be rejected as unachievable");
    assert!(matches!(err1, CegisFailure::UnachievableContract { .. }));

    // Case 2: Mutually incompatible precondition and postcondition:
    // req: x >= 100
    // ens: ret == x && ret <= 50
    let x = WireExpr::Var(0);
    let f2 = WireFunc::new(
        "preflight_incompatible_pre_post",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        x.clone(),
    )
    .with_contracts(
        vec![false],
        vec![WireExpr::Binary(
            ">=".into(),
            Box::new(x.clone()),
            Box::new(WireExpr::ConstI64(100)),
        )],
        vec![
            WireExpr::Binary("==".into(), Box::new(ret.clone()), Box::new(x)),
            WireExpr::Binary(
                "<=".into(),
                Box::new(ret),
                Box::new(WireExpr::ConstI64(50)),
            ),
        ],
    );

    let err2 = cegis
        .preflight_contract_sanity(&f2, &mut prover)
        .expect_err("Incompatible pre/post must be rejected as unachievable");
    assert!(matches!(err2, CegisFailure::UnachievableContract { .. }));

    let repair_err2 = cegis
        .repair_loop(&f2, &mut prover)
        .expect_err("Repair loop must abort immediately on unachievable contract");
    assert!(matches!(repair_err2, CegisFailure::UnachievableContract { .. }));
}

// ============================================================================
// CHALLENGE SUITE 5: Bounded CEGIS Search & Iteration Limit Enforcement
// ============================================================================

#[test]
fn test_adversarial_cegis_iteration_cap_on_unrepairable_function() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 must be available");
    let cegis = CegisEngine::new(CegisConfig {
        max_iters: 3,
        timeout_ms: 2000,
    });

    // An unrepairable function: postcondition requires ret * ret == x + 13
    // but the AST mutations are simple linear adjustments.
    let x = WireExpr::Var(0);
    let ret = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Binary(
        "==".into(),
        Box::new(WireExpr::Mul(Box::new(ret.clone()), Box::new(ret))),
        Box::new(WireExpr::Add(Box::new(x.clone()), Box::new(WireExpr::ConstI64(13)))),
    );

    let unrepairable_fn = WireFunc::new(
        "unrepairable_poly",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        x,
    )
    .with_contracts(vec![false], vec![], vec![ens]);

    let start = std::time::Instant::now();
    let result = cegis.repair_loop(&unrepairable_fn, &mut prover);
    let duration = start.elapsed();

    // Must not loop infinitely or hang
    assert!(
        duration.as_secs() < 10,
        "CEGIS loop must terminate quickly under unrepairable input"
    );

    match result {
        Err(CegisFailure::IterationLimitExceeded { iterations, counterexamples_len }) => {
            assert_eq!(iterations, 3, "Must respect max_iters = 3 cap");
            assert!(
                counterexamples_len >= 1,
                "Must have accumulated counterexamples during iterations"
            );
        }
        other => panic!("Expected IterationLimitExceeded, got {other:?}"),
    }
}
