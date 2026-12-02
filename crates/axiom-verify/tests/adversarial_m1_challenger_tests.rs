#![forbid(unsafe_code)]

//! Milestone 1 & Phase 1 Remediation Challenger Test Suite:
//! Empirical verification of:
//! 1. Distinct HOAS lexical de Bruijn indices (`Term::Var(0)..Term::Var(4)`) across nested `Let`/`LetMut` bindings.
//! 2. Exact alignment between `let_stmt` program statement terms and Tier 3 LF Hoare proof terms.
//! 3. 100% certification of synthesized nested `let` proofs by the standalone TCB `check_type` kernel.
//! 4. Adversarial tamper resistance: mutating de Bruijn indices or values triggers immediate TCB rejection.
//! 5. Explicit `AssignMut(target)` de Bruijn slot updates preserving sibling lexical slots.

use axiom_codec::wire::ast::{WireExpr, WireFunc};
use axiom_tcb::create_default_axiom_signature;
use axiom_tcb::lf::check::check_type;
use axiom_tcb::lf::syntax::{Term, Type};
use axiom_verify::tier3::emitter::{translate_expr_to_stmt, LfProofEmitter};

/// Traverses nested HOAS `let_stmt V (λx. body)` statements and returns `(bound_values, inner_ret_expr)`.
fn unwrap_hoas_lets(stmt: &Term) -> (Vec<Term>, Term) {
    let mut vals = Vec::new();
    let mut cur = stmt;
    while let Term::App { func: f1, arg: lam } = cur {
        if let Term::App { func: let_con, arg: val } = f1.as_ref() {
            if **let_con == Term::con("let_stmt") {
                if let Term::Lam { body, .. } = lam.as_ref() {
                    vals.push((**val).clone());
                    cur = body.as_ref();
                    continue;
                }
            }
        }
        break;
    }
    (vals, cur.clone())
}

#[test]
fn test_m1_challenger_rev_tcb_013_deep_nested_let_distinct_debruijn_indices() {
    // 5-level nested let expression where the body references all 5 bound variables:
    // let x0 = 10 in let x1 = 20 in let x2 = 30 in let x3 = 40 in let x4 = 50 in
    //   ret ((((x0 + x1) + x2) + x3) + x4)
    // Inside the 5th lambda body: x0 = Var(4), x1 = Var(3), x2 = Var(2), x3 = Var(1), x4 = Var(0).
    let sum = WireExpr::Add(
        Box::new(WireExpr::Add(
            Box::new(WireExpr::Add(
                Box::new(WireExpr::Add(Box::new(WireExpr::Var(4)), Box::new(WireExpr::Var(3)))),
                Box::new(WireExpr::Var(2)),
            )),
            Box::new(WireExpr::Var(1)),
        )),
        Box::new(WireExpr::Var(0)),
    );
    let mut body = WireExpr::Ret(Box::new(sum));
    for i in (0..5).rev() {
        body = WireExpr::Let(
            Box::new(WireExpr::ConstI64((i as i64 + 1) * 10)),
            Box::new(body),
        );
    }

    let stmt_term = translate_expr_to_stmt(&body);
    let (bound_vals, ret_body) = unwrap_hoas_lets(&stmt_term);

    assert_eq!(bound_vals.len(), 5, "Must find exactly 5 HOAS let_stmt bindings");

    // Verify all 5 bound RHS values are pairwise distinct (injective integer encoding)
    for i in 0..bound_vals.len() {
        for j in (i + 1)..bound_vals.len() {
            assert_ne!(
                bound_vals[i], bound_vals[j],
                "Encoded literals at depth {i} and {j} must never collapse!"
            );
        }
    }

    // Verify inner return expression references all 5 distinct LF de Bruijn variables Var(4)..Var(0)
    let rendered = format!("{ret_body:?}");
    for idx in 0..5u32 {
        assert!(
            rendered.contains(&format!("Var({idx})")),
            "Inner return body must contain distinct LF de Bruijn index Var({idx}), got: {rendered}"
        );
    }
}

#[test]
fn test_m1_challenger_rev_tcb_013_nested_let_proof_tcb_certification() {
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(Box::new(ret_var), Box::new(WireExpr::ConstI64(0)));

    let l3 = WireExpr::Let(
        Box::new(WireExpr::ConstI64(300)),
        Box::new(WireExpr::Ret(Box::new(WireExpr::ConstI64(0)))),
    );
    let l2 = WireExpr::Let(Box::new(WireExpr::ConstI64(200)), Box::new(l3));
    let l1 = WireExpr::Let(Box::new(WireExpr::ConstI64(100)), Box::new(l2));

    let func = WireFunc::new(
        "nested_let_3_deep",
        vec![],
        "i64",
        vec!["pure".into()],
        l1,
    )
    .with_contracts(vec![], vec![], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func)
        .expect("Proof emission for 3-deep nested let MUST succeed");

    assert_eq!(cert.target_function, "nested_let_3_deep");

    let sig = create_default_axiom_signature();
    let ctx = Vec::new();
    let expected_type = Type::app(
        Type::app(
            Type::app(Type::con("triple"), cert.precondition.clone()),
            cert.program_term.clone(),
        ),
        cert.postcondition.clone(),
    );

    let verdict = check_type(&sig, &ctx, &cert.proof_term, &expected_type);
    assert!(
        verdict.is_ok(),
        "TCB typechecker MUST certify 3-deep nested let proof: {verdict:?}"
    );
}

#[test]
fn test_m1_challenger_rev_tcb_013_adversarial_debruijn_index_tamper_rejection() {
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(Box::new(ret_var), Box::new(WireExpr::ConstI64(1)));

    // let outer = 1 in let inner = 2 in ret outer (Var(1))
    let inner = WireExpr::Let(
        Box::new(WireExpr::ConstI64(2)),
        Box::new(WireExpr::Ret(Box::new(WireExpr::Var(1)))),
    );
    let outer = WireExpr::Let(Box::new(WireExpr::ConstI64(1)), Box::new(inner));

    let func = WireFunc::new("tamper_test", vec![], "i64", vec!["pure".into()], outer)
        .with_contracts(vec![], vec![], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func).unwrap();

    // Adversarial mutation: corrupt Var(1) -> Var(0) inside the statement term
    let corrupted_inner = WireExpr::Let(
        Box::new(WireExpr::ConstI64(2)),
        Box::new(WireExpr::Ret(Box::new(WireExpr::Var(0)))),
    );
    let corrupted_outer = WireExpr::Let(Box::new(WireExpr::ConstI64(1)), Box::new(corrupted_inner));
    let tampered_program = translate_expr_to_stmt(&corrupted_outer);

    let sig = create_default_axiom_signature();
    let ctx = Vec::new();
    let tampered_expected_type = Type::app(
        Type::app(
            Type::app(Type::con("triple"), cert.precondition),
            tampered_program,
        ),
        cert.postcondition,
    );

    let rejection = check_type(&sig, &ctx, &cert.proof_term, &tampered_expected_type);
    assert!(
        rejection.is_err(),
        "TCB check_type MUST reject mismatch between proof term and tampered de Bruijn program term!"
    );
}

#[test]
fn test_m1_challenger_rev_tcb_013_assign_mut_preserves_explicit_target_index() {
    // let a = 10 in let mut b = 20 in (a = 99; ret a)
    // At AssignMut(1, 99, Ret(Var(1))):
    //   target = 1 updates `a` (outer binding) to Var(0) of the 3rd lambda,
    //   while `b` (target 0) is shifted to Var(1) of the 3rd lambda!
    let body = WireExpr::LetMut(
        Box::new(WireExpr::ConstI64(10)),
        Box::new(WireExpr::LetMut(
            Box::new(WireExpr::ConstI64(20)),
            Box::new(WireExpr::AssignMut(
                1, // Assign back to outer `a` from depth 2
                Box::new(WireExpr::ConstI64(99)),
                Box::new(WireExpr::Ret(Box::new(WireExpr::Var(1)))),
            )),
        )),
    );

    let stmt = translate_expr_to_stmt(&body);
    let (bound_vals, ret_body) = unwrap_hoas_lets(&stmt);
    assert_eq!(bound_vals.len(), 3);
    // Because target 1 (`a`) was updated to the innermost HOAS binder Var(0),
    // `Ret(Var(1))` in surface de Bruijn resolves to `ret_stmt(Var(0))`!
    assert_eq!(ret_body, Term::app(Term::con("ret_stmt"), Term::var(0)));

    // Certify end-to-end with `ens ret == 99`!
    let func = WireFunc::new("assign_outer_slot", vec![], "i64", vec!["pure".into()], body)
        .with_contracts(
            vec![],
            vec![],
            vec![WireExpr::Eq(
                Box::new(WireExpr::FreeVar("ret".into())),
                Box::new(WireExpr::ConstI64(99)),
            )],
        );
    let cert = LfProofEmitter::emit_function_proof_verified(&func)
        .expect("Explicit outer-slot AssignMut(1) must synthesize and pass TCB");
    assert_eq!(cert.target_function, "assign_outer_slot");
}
