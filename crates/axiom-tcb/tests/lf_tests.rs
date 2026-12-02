use axiom_tcb::lf::norm::{normalize_term, whnf_term};
use axiom_tcb::lf::subst::{shift_term, subst_term};
use axiom_tcb::lf::syntax::{Term, Type};
use axiom_tcb::{check_type, create_default_axiom_signature, synthesize_type};

#[test]
fn test_shift_and_subst() {
    // (\x. x) y => y
    let body = Term::var(0);
    let arg = Term::con("c");
    let res = subst_term(&body, 0, &arg);
    assert_eq!(res, Term::con("c"));

    // Shift free variable: shift Var(2) by +1 with cutoff 1 => Var(3)
    let shifted = shift_term(&Term::var(2), 1, 1);
    assert_eq!(shifted, Term::var(3));
}

#[test]
fn test_beta_reduction() {
    // (λx : term. x) c => c
    let lam = Term::lam(Type::con("term"), Term::var(0));
    let app = Term::app(lam, Term::con("c"));
    let whnf = whnf_term(&app);
    assert_eq!(whnf, Term::con("c"));
}

#[test]
fn test_eta_conversion() {
    // λx : term. (c x) => c
    let lam = Term::lam(
        Type::con("term"),
        Term::app(Term::con("c"), Term::var(0)),
    );
    let norm = normalize_term(&lam);
    assert_eq!(norm, Term::con("c"));
}

#[test]
fn test_bidirectional_typing() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // Check that 'true_f' synthesizes type 'formula'
    let synth = synthesize_type(&sig, &ctx, &Term::con("true_f")).unwrap();
    assert_eq!(synth, Type::con("formula"));

    // Test 'not_f true_f' : formula
    let not_true = Term::app(Term::con("not_f"), Term::con("true_f"));
    let synth_not = synthesize_type(&sig, &ctx, &not_true).unwrap();
    assert_eq!(synth_not, Type::con("formula"));
    assert!(check_type(&sig, &ctx, &not_true, &Type::con("formula")).is_ok());
}

#[test]
fn test_hoare_triple_proof() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // Verify deductive axiom: imp_refl : Π(P: formula). provable (imp_f P P)
    let refl_app = Term::app(Term::con("imp_refl"), Term::con("true_f"));
    let expected = Type::app(
        Type::con("provable"),
        Term::app(
            Term::app(Term::con("imp_f"), Term::con("true_f")),
            Term::con("true_f"),
        ),
    );
    assert!(check_type(&sig, &ctx, &refl_app, &expected).is_ok());
}
