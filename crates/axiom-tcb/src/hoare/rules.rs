#![forbid(unsafe_code)]

use crate::lf::subst::shift_type;
use crate::lf::syntax::{Signature, Term, Type};

/// Constructs a non-dependent function arrow `A -> B` as `Π(_: A). shift(B, 0, 1)`.
pub fn arrow(param: Type, ret: Type) -> Type {
    Type::pi(param, shift_type(&ret, 0, 1))
}

#[inline]
fn arrow2(a: Type, b: Type, ret: Type) -> Type {
    arrow(a, arrow(b, ret))
}

#[inline]
fn arrow3(a: Type, b: Type, d: Type, ret: Type) -> Type {
    arrow(a, arrow2(b, d, ret))
}

#[inline]
fn pi_all(tys: &[Type], body: Type) -> Type {
    tys.iter().rev().fold(body, |acc, t| Type::pi(t.clone(), acc))
}

#[inline]
fn c(name: &str) -> Term {
    Term::con(name)
}

#[inline]
fn v(idx: u32) -> Term {
    Term::var(idx)
}

#[inline]
fn app1(f: &str, a: Term) -> Term {
    Term::app(c(f), a)
}

#[inline]
fn app2(f: &str, a: Term, b: Term) -> Term {
    Term::app(Term::app(c(f), a), b)
}

#[inline]
fn app3(f: &str, a: Term, b: Term, d: Term) -> Term {
    Term::app(app2(f, a, b), d)
}

#[inline]
fn imp(a: Term, b: Term) -> Term {
    app2("imp_f", a, b)
}

#[inline]
fn and(a: Term, b: Term) -> Term {
    app2("and_f", a, b)
}

#[inline]
fn or(a: Term, b: Term) -> Term {
    app2("or_f", a, b)
}

#[inline]
fn not(a: Term) -> Term {
    app1("not_f", a)
}

#[inline]
fn prov(p: Term) -> Type {
    Type::app(Type::con("provable"), p)
}

#[inline]
fn triple(p: Term, s: Term, q: Term) -> Type {
    Type::app(Type::app(Type::app(Type::con("triple"), p), s), q)
}

#[inline]
fn nr(s: Term) -> Type {
    Type::app(Type::con("no_ret"), s)
}

#[inline]
fn two_pow_pos(exp: u32) -> Term {
    (0..exp).fold(c("xH"), |acc, _| app1("xO", acc))
}

/// Installs sound Hoare logic rules and arithmetic/logical axioms into `Σ_AXIOM`.
pub fn install_hoare_rules(sig: &mut Signature) {
    let pos = Type::con("pos");
    let expr = Type::con("expr");
    let stmt = Type::con("term");
    let form = Type::con("formula");
    let pred = arrow(expr.clone(), form.clone());
    let zero_e = app1("nat_t", c("zero_n"));
    let one_e = app1("nat_t", app1("pos_n", c("xH")));

    // 1. Structural Hoare Logic Rules (HOAS postcondition & let-binding)
    sig.add_term("hoare_skip", pi_all(&[form.clone()], triple(v(0), c("skip_t"), v(0))));
    sig.add_term("hoare_ret", pi_all(&[expr.clone(), pred.clone()], triple(Term::app(v(0), v(1)), app1("ret_stmt", v(1)), app1("ret_post", v(0)))));
    sig.add_term("hoare_ret_imp", pi_all(&[form.clone(), expr.clone(), pred.clone()], arrow(prov(imp(v(2), Term::app(v(0), v(1)))), triple(v(2), app1("ret_stmt", v(1)), app1("ret_post", v(0))))));
    sig.add_term("hoare_ret_true", pi_all(&[form.clone(), expr.clone()], triple(v(1), app1("ret_stmt", v(0)), c("true_f"))));
    sig.add_term(
        "hoare_let",
        pi_all(
            &[form.clone(), form.clone(), expr.clone(), arrow(expr.clone(), stmt.clone())],
            arrow(
                Type::pi(expr.clone(), triple(and(v(4), app2("eq_f", v(0), v(2))), Term::app(v(1), v(0)), v(3))),
                triple(v(3), app2("let_stmt", v(1), v(0)), v(2)),
            ),
        ),
    );
    sig.add_term("no_ret_skip", nr(c("skip_t")));
    sig.add_term("no_ret_seq", pi_all(&[stmt.clone(), stmt.clone()], arrow2(nr(v(1)), nr(v(0)), nr(app2("seq", v(1), v(0))))));
    sig.add_term("no_ret_gamma", pi_all(&[expr.clone(), stmt.clone(), stmt.clone()], arrow2(nr(v(1)), nr(v(0)), nr(app3("gamma", v(2), v(1), v(0))))));
    sig.add_term("no_ret_theta", pi_all(&[expr.clone(), stmt.clone()], arrow(nr(v(0)), nr(app2("theta", v(1), v(0))))));
    sig.add_term("no_ret_let", pi_all(&[expr.clone(), arrow(expr.clone(), stmt.clone())], arrow(Type::pi(expr.clone(), nr(Term::app(v(1), v(0)))), nr(app2("let_stmt", v(1), v(0))))));
    sig.add_term("hoare_seq", pi_all(&[form.clone(), form.clone(), form.clone(), stmt.clone(), stmt.clone()], arrow3(nr(v(1)), triple(v(4), v(1), v(3)), triple(v(3), v(0), v(2)), triple(v(4), app2("seq", v(1), v(0)), v(2)))));
    sig.add_term("hoare_gamma", pi_all(&[form.clone(), form.clone(), expr.clone(), stmt.clone(), stmt.clone()], arrow2(triple(and(v(4), app1("is_true", v(2))), v(1), v(3)), triple(and(v(4), not(app1("is_true", v(2)))), v(0), v(3)), triple(v(4), app3("gamma", v(2), v(1), v(0)), v(3)))));
    sig.add_term("hoare_theta", pi_all(&[form.clone(), expr.clone(), stmt.clone()], arrow2(nr(v(0)), triple(and(v(2), app1("is_true", v(1))), v(0), v(2)), triple(v(2), app2("theta", v(1), v(0)), and(v(2), not(app1("is_true", v(1))))))));
    sig.add_term("hoare_conseq", pi_all(&[form.clone(), form.clone(), form.clone(), form.clone(), stmt], arrow3(prov(imp(v(4), v(3))), triple(v(3), v(0), v(2)), prov(imp(v(2), v(1))), triple(v(4), v(0), v(1)))));

    // 2. Propositional Deduction Rules
    sig.add_term("mp", pi_all(&[form.clone(), form.clone()], arrow2(prov(v(1)), prov(imp(v(1), v(0))), prov(v(0)))));
    sig.add_term("and_intro", pi_all(&[form.clone(), form.clone()], arrow2(prov(v(1)), prov(v(0)), prov(and(v(1), v(0))))));
    sig.add_term("imp_refl", pi_all(&[form.clone()], prov(imp(v(0), v(0)))));
    sig.add_term("imp_true_r", pi_all(&[form.clone()], prov(imp(v(0), c("true_f")))));
    sig.add_term("imp_weaken", pi_all(&[form.clone(), form.clone()], arrow(prov(v(0)), prov(imp(v(1), v(0))))));
    sig.add_term("imp_trans", pi_all(&[form.clone(), form.clone(), form.clone()], arrow2(prov(imp(v(2), v(1))), prov(imp(v(1), v(0))), prov(imp(v(2), v(0))))));
    sig.add_term("and_elim_l", pi_all(&[form.clone(), form.clone()], prov(imp(and(v(1), v(0)), v(1)))));
    sig.add_term("and_elim_r", pi_all(&[form.clone(), form.clone()], prov(imp(and(v(1), v(0)), v(0)))));
    sig.add_term("imp_and_weaken_l", pi_all(&[form.clone(), form.clone(), form.clone()], arrow(prov(imp(v(2), v(0))), prov(imp(and(v(2), v(1)), v(0))))));
    sig.add_term("imp_and_weaken_r", pi_all(&[form.clone(), form.clone(), form.clone()], arrow(prov(imp(v(1), v(0))), prov(imp(and(v(2), v(1)), v(0))))));
    sig.add_term("imp_and_intro", pi_all(&[form.clone(), form.clone(), form.clone()], arrow2(prov(imp(v(2), v(1))), prov(imp(v(2), v(0))), prov(imp(v(2), and(v(1), v(0)))))));
    sig.add_term("imp_or_intro_l", pi_all(&[form.clone(), form.clone(), form.clone()], arrow(prov(imp(v(2), v(1))), prov(imp(v(2), or(v(1), v(0)))))));
    sig.add_term("imp_or_intro_r", pi_all(&[form.clone(), form.clone(), form.clone()], arrow(prov(imp(v(2), v(0))), prov(imp(v(2), or(v(1), v(0)))))));
    sig.add_term("imp_or_elim", pi_all(&[form.clone(), form.clone(), form.clone(), form], arrow3(prov(imp(v(3), or(v(2), v(1)))), prov(imp(and(v(3), v(2)), v(0))), prov(imp(and(v(3), v(1)), v(0))), prov(imp(v(3), v(0))))));

    // 3. Condition Expression Bridges (`is_true`)
    sig.add_term("is_true_true", prov(app1("is_true", c("true_e"))));
    sig.add_term("not_is_true_false", prov(not(app1("is_true", c("false_e")))));
    for (e_op, f_op) in [("eq_t", "eq_f"), ("le_t", "le_f"), ("lt_t", "lt_f"), ("ule_t", "ule_f"), ("ult_t", "ult_f")] {
        sig.add_term(format!("is_true_{e_op}"), pi_all(&[expr.clone(), expr.clone()], prov(imp(app1("is_true", app2(e_op, v(1), v(0))), app2(f_op, v(1), v(0))))));
        sig.add_term(format!("not_is_true_{e_op}"), pi_all(&[expr.clone(), expr.clone()], prov(imp(not(app1("is_true", app2(e_op, v(1), v(0)))), not(app2(f_op, v(1), v(0)))))));
    }
    sig.add_term("is_true_ne_t", pi_all(&[expr.clone(), expr.clone()], prov(imp(app1("is_true", app2("ne_t", v(1), v(0))), not(app2("eq_f", v(1), v(0)))))));
    sig.add_term("not_is_true_ne_t", pi_all(&[expr.clone(), expr.clone()], prov(imp(not(app1("is_true", app2("ne_t", v(1), v(0)))), app2("eq_f", v(1), v(0))))));
    sig.add_term("is_true_not_e", pi_all(&[expr.clone()], prov(imp(app1("is_true", app1("not_e", v(0))), not(app1("is_true", v(0)))))));
    sig.add_term("not_is_true_not_e", pi_all(&[expr.clone()], prov(imp(not(app1("is_true", app1("not_e", v(0)))), app1("is_true", v(0))))));
    sig.add_term("is_true_and_e_l", pi_all(&[expr.clone(), expr.clone()], prov(imp(app1("is_true", app2("and_e", v(1), v(0))), app1("is_true", v(1))))));
    sig.add_term("is_true_and_e_r", pi_all(&[expr.clone(), expr.clone()], prov(imp(app1("is_true", app2("and_e", v(1), v(0))), app1("is_true", v(0))))));
    sig.add_term("not_is_true_and_e", pi_all(&[expr.clone(), expr.clone()], prov(imp(not(app1("is_true", app2("and_e", v(1), v(0)))), or(not(app1("is_true", v(1))), not(app1("is_true", v(0))))))));
    sig.add_term("is_true_or_e", pi_all(&[expr.clone(), expr.clone()], prov(imp(app1("is_true", app2("or_e", v(1), v(0))), or(app1("is_true", v(1)), app1("is_true", v(0)))))));
    sig.add_term("not_is_true_or_e_l", pi_all(&[expr.clone(), expr.clone()], prov(imp(not(app1("is_true", app2("or_e", v(1), v(0)))), not(app1("is_true", v(1)))))));
    sig.add_term("not_is_true_or_e_r", pi_all(&[expr.clone(), expr.clone()], prov(imp(not(app1("is_true", app2("or_e", v(1), v(0)))), not(app1("is_true", v(0)))))));

    // 4. Equality, Leibniz Congruence & Total Order Axioms
    sig.add_term("eq_refl", pi_all(&[expr.clone()], prov(app2("eq_f", v(0), v(0)))));
    sig.add_term("eq_sym", pi_all(&[expr.clone(), expr.clone()], prov(imp(app2("eq_f", v(1), v(0)), app2("eq_f", v(0), v(1))))));
    sig.add_term("neq_sym", pi_all(&[expr.clone(), expr.clone()], prov(imp(not(app2("eq_f", v(1), v(0))), not(app2("eq_f", v(0), v(1)))))));
    sig.add_term("eq_subst", pi_all(&[expr.clone(), expr.clone(), pred], prov(imp(and(app2("eq_f", v(2), v(1)), Term::app(v(0), v(2))), Term::app(v(0), v(1))))));
    sig.add_term("add_assoc", pi_all(&[expr.clone(), expr.clone(), expr.clone()], prov(app2("eq_f", app2("add_t", app2("add_t", v(2), v(1)), v(0)), app2("add_t", v(2), app2("add_t", v(1), v(0)))))));
    for (le, lt) in [("le_f", "lt_f"), ("ule_f", "ult_f")] {
        sig.add_term(format!("{le}_refl"), pi_all(&[expr.clone()], prov(app2(le, v(0), v(0)))));
        sig.add_term(format!("eq_imp_{le}"), pi_all(&[expr.clone(), expr.clone()], prov(imp(app2("eq_f", v(1), v(0)), app2(le, v(1), v(0))))));
        sig.add_term(format!("{lt}_imp_{le}"), pi_all(&[expr.clone(), expr.clone()], prov(imp(app2(lt, v(1), v(0)), app2(le, v(1), v(0))))));
        sig.add_term(format!("{lt}_imp_neq"), pi_all(&[expr.clone(), expr.clone()], prov(imp(app2(lt, v(1), v(0)), not(app2("eq_f", v(1), v(0)))))));
        sig.add_term(format!("not_{lt}_imp_{le}"), pi_all(&[expr.clone(), expr.clone()], prov(imp(not(app2(lt, v(1), v(0))), app2(le, v(0), v(1))))));
        sig.add_term(format!("not_{le}_imp_{lt}"), pi_all(&[expr.clone(), expr.clone()], prov(imp(not(app2(le, v(1), v(0))), app2(lt, v(0), v(1))))));
        sig.add_term(format!("{le}_trans"), pi_all(&[expr.clone(), expr.clone(), expr.clone()], prov(imp(and(app2(le, v(2), v(1)), app2(le, v(1), v(0))), app2(le, v(2), v(0))))));
        sig.add_term(format!("{lt}_trans"), pi_all(&[expr.clone(), expr.clone(), expr.clone()], prov(imp(and(app2(lt, v(2), v(1)), app2(lt, v(1), v(0))), app2(lt, v(2), v(0))))));
        sig.add_term(format!("{le}_{lt}_trans"), pi_all(&[expr.clone(), expr.clone(), expr.clone()], prov(imp(and(app2(le, v(2), v(1)), app2(lt, v(1), v(0))), app2(lt, v(2), v(0))))));
        sig.add_term(format!("{lt}_{le}_trans"), pi_all(&[expr.clone(), expr.clone(), expr.clone()], prov(imp(and(app2(lt, v(2), v(1)), app2(le, v(1), v(0))), app2(lt, v(2), v(0))))));
    }

    // Unsigned 0 <=u t holds for all bitvectors; signed/64-bit bounds require exact range proofs!
    let p_2_63 = two_pow_pos(63);
    let p_2_63_plus_1 = app1("xI", two_pow_pos(62));
    let p_2_64 = two_pow_pos(64);
    sig.add_term("ule_zero", pi_all(&[expr.clone()], prov(app2("ule_f", zero_e.clone(), v(0)))));
    sig.add_term("le_zero_pos_i64", pi_all(&[pos.clone()], arrow(prov(app2("pos_lt", v(0), p_2_63.clone())), prov(app2("le_f", zero_e.clone(), app1("nat_t", app1("pos_n", v(0))))))));
    sig.add_term("pos_neq_zero", pi_all(&[pos.clone()], arrow(prov(app2("pos_lt", v(0), p_2_64.clone())), prov(not(app2("eq_f", app1("nat_t", app1("pos_n", v(0))), zero_e.clone()))))));

    // 5. Binary `pos` Order & Certified 64-Bit Constant Arithmetic
    sig.add_term("pos_lt_xH_xO", pi_all(&[pos.clone()], prov(app2("pos_lt", c("xH"), app1("xO", v(0))))));
    sig.add_term("pos_lt_xH_xI", pi_all(&[pos.clone()], prov(app2("pos_lt", c("xH"), app1("xI", v(0))))));
    sig.add_term("pos_lt_xO_xI_eq", pi_all(&[pos.clone()], prov(app2("pos_lt", app1("xO", v(0)), app1("xI", v(0))))));
    for (nm, c1, c2) in [("pos_lt_xO_xO", "xO", "xO"), ("pos_lt_xI_xI", "xI", "xI"), ("pos_lt_xO_xI", "xO", "xI"), ("pos_lt_xI_xO", "xI", "xO")] {
        sig.add_term(nm, pi_all(&[pos.clone(), pos.clone()], arrow(prov(app2("pos_lt", v(1), v(0))), prov(app2("pos_lt", app1(c1, v(1)), app1(c2, v(0)))))));
    }
    for (nm, rel, bnd) in [("nat_lt_zero_pos", "lt_f", p_2_63.clone()), ("nat_ult_zero_pos", "ult_f", p_2_64.clone())] {
        sig.add_term(nm, pi_all(&[pos.clone()], arrow(prov(app2("pos_lt", v(0), bnd)), prov(app2(rel, zero_e.clone(), app1("nat_t", app1("pos_n", v(0))))))));
    }
    for (nm, rel, bnd) in [("nat_lt_pos_pos", "lt_f", p_2_63.clone()), ("nat_ult_pos_pos", "ult_f", p_2_64.clone())] {
        sig.add_term(nm, pi_all(&[pos.clone(), pos.clone()], arrow2(prov(app2("pos_lt", v(1), v(0))), prov(app2("pos_lt", v(0), bnd)), prov(app2(rel, app1("nat_t", app1("pos_n", v(1))), app1("nat_t", app1("pos_n", v(0))))))));
    }
    sig.add_term("neg_lt_zero", pi_all(&[pos.clone()], arrow(prov(app2("pos_lt", v(0), p_2_63_plus_1.clone())), prov(app2("lt_f", app1("neg_pos_t", v(0)), zero_e.clone())))));
    sig.add_term("neg_lt_pos", pi_all(&[pos.clone(), pos.clone()], arrow2(prov(app2("pos_lt", v(1), p_2_63_plus_1.clone())), prov(app2("pos_lt", v(0), p_2_63.clone())), prov(app2("lt_f", app1("neg_pos_t", v(1)), app1("nat_t", app1("pos_n", v(0))))))));
    sig.add_term("neg_lt_neg", pi_all(&[pos.clone(), pos.clone()], arrow2(prov(app2("pos_lt", v(0), v(1))), prov(app2("pos_lt", v(1), p_2_63_plus_1)), prov(app2("lt_f", app1("neg_pos_t", v(1)), app1("neg_pos_t", v(0)))))));

    // Binary `pos` addition & multiplication judgments
    sig.add_term("pos_add_xH_xH", prov(app3("pos_add_rel", c("xH"), c("xH"), app1("xO", c("xH")))));
    sig.add_term("pos_add_xH_xO", pi_all(&[pos.clone()], prov(app3("pos_add_rel", c("xH"), app1("xO", v(0)), app1("xI", v(0))))));
    sig.add_term("pos_add_xO_xH", pi_all(&[pos.clone()], prov(app3("pos_add_rel", app1("xO", v(0)), c("xH"), app1("xI", v(0))))));
    sig.add_term("pos_add_xH_xI", pi_all(&[pos.clone(), pos.clone()], arrow(prov(app3("pos_add_rel", c("xH"), v(1), v(0))), prov(app3("pos_add_rel", c("xH"), app1("xI", v(1)), app1("xO", v(0)))))));
    sig.add_term("pos_add_xI_xH", pi_all(&[pos.clone(), pos.clone()], arrow(prov(app3("pos_add_rel", v(1), c("xH"), v(0))), prov(app3("pos_add_rel", app1("xI", v(1)), c("xH"), app1("xO", v(0)))))));
    for (nm, c1, c2, c3) in [("pos_add_xO_xO", "xO", "xO", "xO"), ("pos_add_xO_xI", "xO", "xI", "xI"), ("pos_add_xI_xO", "xI", "xO", "xI")] {
        sig.add_term(nm, pi_all(&[pos.clone(), pos.clone(), pos.clone()], arrow(prov(app3("pos_add_rel", v(2), v(1), v(0))), prov(app3("pos_add_rel", app1(c1, v(2)), app1(c2, v(1)), app1(c3, v(0)))))));
    }
    sig.add_term("pos_add_xI_xI", pi_all(&[pos.clone(), pos.clone(), pos.clone(), pos.clone()], arrow2(prov(app3("pos_add_rel", v(3), v(2), v(1))), prov(app3("pos_add_rel", v(1), c("xH"), v(0))), prov(app3("pos_add_rel", app1("xI", v(3)), app1("xI", v(2)), app1("xO", v(0)))))));
    sig.add_term("pos_mul_xH", pi_all(&[pos.clone()], prov(app3("pos_mul_rel", c("xH"), v(0), v(0)))));
    sig.add_term("pos_mul_xO", pi_all(&[pos.clone(), pos.clone(), pos.clone()], arrow(prov(app3("pos_mul_rel", v(2), v(1), v(0))), prov(app3("pos_mul_rel", app1("xO", v(2)), v(1), app1("xO", v(0)))))));
    sig.add_term("pos_mul_xI", pi_all(&[pos.clone(), pos.clone(), pos.clone(), pos.clone()], arrow2(prov(app3("pos_mul_rel", v(3), v(2), v(1))), prov(app3("pos_add_rel", v(2), app1("xO", v(1)), v(0))), prov(app3("pos_mul_rel", app1("xI", v(3)), v(2), v(0))))));

    // 6. Overflow-Checked 64-Bit Radix, Signed Negation & Bitmask Alignment Lemmas
    sig.add_term("u64_ule_pos_imp_ult_succ", pi_all(&[expr.clone(), pos.clone(), pos.clone()], arrow2(prov(app3("pos_add_rel", v(1), c("xH"), v(0))), prov(app2("pos_lt", v(0), p_2_64.clone())), prov(imp(app2("ule_f", v(2), app1("nat_t", app1("pos_n", v(1)))), app2("ult_f", v(2), app1("nat_t", app1("pos_n", v(0)))))))));
    sig.add_term("u64_radix_upper", pi_all(&[expr.clone(), expr.clone(), pos.clone(), pos.clone(), pos.clone()], arrow2(prov(app3("pos_mul_rel", v(2), v(1), v(0))), prov(app2("pos_lt", v(0), p_2_64.clone())), prov(imp(and(app2("ult_f", v(4), app1("nat_t", app1("pos_n", v(2)))), app2("ult_f", v(3), app1("nat_t", app1("pos_n", v(1))))), app2("ult_f", app2("add_t", app2("mul_t", v(4), app1("nat_t", app1("pos_n", v(1)))), v(3)), app1("nat_t", app1("pos_n", v(0)))))))));
    sig.add_term("u64_radix_lower", pi_all(&[expr.clone(), expr.clone(), pos.clone(), pos.clone(), pos.clone(), pos.clone()], arrow3(prov(app3("pos_add_rel", v(3), c("xH"), v(2))), prov(app3("pos_mul_rel", v(2), v(1), v(0))), prov(app2("pos_lt", v(0), p_2_64.clone())), prov(imp(and(app2("ult_f", zero_e.clone(), v(5)), and(app2("ule_f", v(5), app1("nat_t", app1("pos_n", v(3)))), app2("ult_f", v(4), app1("nat_t", app1("pos_n", v(1)))))), app2("ule_f", app1("nat_t", app1("pos_n", v(1))), app2("add_t", app2("mul_t", v(5), app1("nat_t", app1("pos_n", v(1)))), v(4))))))));
    sig.add_term("u64_sub_ule", pi_all(&[expr.clone(), expr.clone()], prov(imp(app2("ule_f", v(0), v(1)), app2("ule_f", app2("sub_t", v(1), v(0)), v(1))))));
    sig.add_term("u64_bounded_add_pos_ult", pi_all(&[expr.clone(), pos.clone(), pos.clone(), pos.clone()], arrow2(prov(app3("pos_add_rel", v(2), v(1), v(0))), prov(app2("pos_lt", v(0), p_2_64.clone())), prov(imp(app2("ule_f", v(3), app1("nat_t", app1("pos_n", v(2)))), app2("ult_f", v(3), app2("add_t", v(3), app1("nat_t", app1("pos_n", v(1))))))))));
    sig.add_term("u64_add_mono_r", pi_all(&[expr.clone(), expr.clone(), pos.clone(), pos.clone(), pos.clone()], arrow2(prov(app3("pos_add_rel", v(2), v(1), v(0))), prov(app2("pos_lt", v(0), p_2_64.clone())), prov(imp(and(app2("ule_f", v(4), v(3)), app2("ule_f", v(3), app1("nat_t", app1("pos_n", v(2))))), app2("ule_f", app2("add_t", v(4), app1("nat_t", app1("pos_n", v(1)))), app2("add_t", v(3), app1("nat_t", app1("pos_n", v(1))))))))));
    sig.add_term("u64_affine_ge_id", pi_all(&[expr.clone(), pos.clone(), pos.clone(), pos.clone(), pos.clone(), pos], arrow3(prov(app3("pos_mul_rel", v(4), v(3), v(1))), prov(app3("pos_add_rel", v(1), v(2), v(0))), prov(app2("pos_lt", v(0), p_2_64)), prov(imp(app2("ule_f", v(5), app1("nat_t", app1("pos_n", v(4)))), app2("ult_f", v(5), app2("add_t", app2("mul_t", v(5), app1("nat_t", app1("pos_n", v(3)))), app1("nat_t", app1("pos_n", v(2))))))))));
    sig.add_term("u64_mod_add_hi", pi_all(&[expr.clone(), expr.clone(), expr.clone()], prov(imp(and(app2("ult_f", v(2), v(0)), and(app2("ult_f", v(1), v(0)), app2("ule_f", app2("sub_t", v(0), v(1)), v(2)))), app2("ult_f", app2("sub_t", v(2), app2("sub_t", v(0), v(1))), v(0))))));
    sig.add_term("u64_mod_add_lo", pi_all(&[expr.clone(), expr.clone(), expr.clone()], prov(imp(and(app2("ult_f", v(1), v(0)), app2("ult_f", v(2), app2("sub_t", v(0), v(1)))), app2("ult_f", app2("add_t", v(2), v(1)), v(0))))));
    sig.add_term("u64_mod_sub_wrap", pi_all(&[expr.clone(), expr.clone(), expr.clone()], prov(imp(and(app2("ult_f", v(2), v(1)), app2("ult_f", v(1), v(0))), app2("ult_f", app2("sub_t", app2("add_t", v(2), v(0)), v(1)), v(0))))));
    sig.add_term("u64_bump_ule_cap", pi_all(&[expr.clone(), expr.clone(), expr.clone()], prov(imp(and(app2("ule_f", v(2), v(0)), app2("ule_f", v(1), app2("sub_t", v(0), v(2)))), app2("ule_f", app2("add_t", v(2), v(1)), v(0))))));
    sig.add_term("u64_bump_uge_off", pi_all(&[expr.clone(), expr.clone(), expr.clone()], prov(imp(and(app2("ule_f", v(2), v(0)), app2("ule_f", v(1), app2("sub_t", v(0), v(2)))), app2("ule_f", v(2), app2("add_t", v(2), v(1)))))));
    sig.add_term("u64_bitand_ule_l", pi_all(&[expr.clone(), expr.clone()], prov(app2("ule_f", app2("bitand_t", v(1), v(0)), v(1)))));
    sig.add_term("u64_bitand_ule_r", pi_all(&[expr.clone(), expr.clone()], prov(app2("ule_f", app2("bitand_t", v(1), v(0)), v(0)))));
    sig.add_term("u64_bitor_uge_l", pi_all(&[expr.clone(), expr.clone()], prov(app2("ule_f", v(1), app2("bitor_t", v(1), v(0))))));
    sig.add_term("u64_bitor_uge_r", pi_all(&[expr.clone(), expr.clone()], prov(app2("ule_f", v(0), app2("bitor_t", v(1), v(0))))));
    sig.add_term("u64_ushr_ule", pi_all(&[expr.clone(), expr.clone()], prov(app2("ule_f", app2("ushr_t", v(1), v(0)), v(1)))));
    sig.add_term("i64_neg_above_min_nonneg", pi_all(&[expr.clone()], prov(imp(and(app2("lt_f", app1("neg_pos_t", p_2_63.clone()), v(0)), app2("lt_f", v(0), zero_e.clone())), app2("le_f", zero_e.clone(), app2("sub_t", zero_e.clone(), v(0)))))));
    sig.add_term("i64_unary_neg_above_min_nonneg", pi_all(&[expr.clone()], prov(imp(and(app2("lt_f", app1("neg_pos_t", p_2_63), v(0)), app2("lt_f", v(0), zero_e.clone())), app2("le_f", zero_e.clone(), app1("neg_t", v(0)))))));
    sig.add_term("bitand_not_mask_zero", pi_all(&[expr.clone(), expr.clone()], prov(app2("eq_f", app2("bitand_t", app2("bitand_t", v(1), app1("bitnot_t", v(0))), v(0)), zero_e.clone()))));
    let mask = app2("sub_t", v(0), one_e);
    sig.add_term("u64_pow2_align_up_ge", pi_all(&[expr.clone(), expr], prov(imp(and(app2("ult_f", zero_e.clone(), v(0)), and(app2("eq_f", app2("bitand_t", v(0), mask.clone()), zero_e), app2("ule_f", v(1), app2("add_t", v(1), v(0))))), app2("ule_f", v(1), app2("bitand_t", app2("add_t", v(1), mask.clone()), app1("bitnot_t", mask)))))));
}
