#![forbid(unsafe_code)]

pub mod rules;

use crate::lf::subst::shift_type;
use crate::lf::syntax::{Kind, Signature, Type};
use std::sync::OnceLock;

static DEFAULT_SIG: OnceLock<Signature> = OnceLock::new();

pub fn get_default_axiom_signature() -> &'static Signature {
    DEFAULT_SIG.get_or_init(create_default_axiom_signature)
}

#[inline]
pub(crate) fn fn1(a: Type, r: Type) -> Type { Type::pi(a, shift_type(&r, 0, 1)) }
#[inline]
pub(crate) fn fn2(a: Type, b: Type, r: Type) -> Type { fn1(a, fn1(b, r)) }
#[inline]
pub(crate) fn fn3(a: Type, b: Type, c: Type, r: Type) -> Type { fn1(a, fn2(b, c, r)) }

pub fn create_default_axiom_signature() -> Signature {
    let mut sig = Signature::new();
    let (pos, nat, expr, stmt, form) = (
        Type::con("pos"),
        Type::con("nat"),
        Type::con("expr"),
        Type::con("term"),
        Type::con("formula"),
    );

    for fam in ["pos", "nat", "expr", "term", "formula"] {
        sig.add_family(fam, Kind::Type);
    }
    sig.add_family("triple", Kind::pi(form.clone(), Kind::pi(stmt.clone(), Kind::pi(form.clone(), Kind::Type))));
    sig.add_family("provable", Kind::pi(form.clone(), Kind::Type));
    sig.add_family("no_ret", Kind::pi(stmt.clone(), Kind::Type));

    sig.add_term("xH", pos.clone());
    sig.add_term("xO", fn1(pos.clone(), pos.clone()));
    sig.add_term("xI", fn1(pos.clone(), pos.clone()));
    sig.add_term("zero_n", nat.clone());
    sig.add_term("pos_n", fn1(pos.clone(), nat.clone()));

    for c_name in ["unit_t", "true_e", "false_e", "arg_nil"] {
        sig.add_term(c_name, expr.clone());
    }
    sig.add_term("nat_t", fn1(nat.clone(), expr.clone()));
    sig.add_term("u64_high_t", fn1(pos.clone(), expr.clone()));
    sig.add_term("neg_pos_t", fn1(pos.clone(), expr.clone()));
    sig.add_term("f64_bits_t", fn1(nat.clone(), expr.clone()));
    sig.add_term("var", fn1(nat.clone(), expr.clone()));

    let unary_expr = fn1(expr.clone(), expr.clone());
    for op in ["neg_t", "bitnot_t", "not_e"] {
        sig.add_term(op, unary_expr.clone());
    }
    let bin_expr = fn2(expr.clone(), expr.clone(), expr.clone());
    for op in [
        "add_t", "sub_t", "mul_t", "div_t", "udiv_t", "mod_t", "umod_t", "bitand_t", "bitor_t",
        "bitxor_t", "shl_t", "shr_t", "ushr_t", "eq_t", "ne_t", "le_t", "lt_t", "ule_t", "ult_t",
        "and_e", "or_e", "arg_cons", "call_t",
    ] {
        sig.add_term(op, bin_expr.clone());
    }
    sig.add_term("ite_t", fn3(expr.clone(), expr.clone(), expr.clone(), expr.clone()));

    sig.add_term("skip_t", stmt.clone());
    sig.add_term("ret_stmt", fn1(expr.clone(), stmt.clone()));
    sig.add_term("assign", fn2(nat, expr.clone(), stmt.clone()));
    sig.add_term("seq", fn2(stmt.clone(), stmt.clone(), stmt.clone()));
    sig.add_term("gamma", fn3(expr.clone(), stmt.clone(), stmt.clone(), stmt.clone()));
    sig.add_term("theta", fn2(expr.clone(), stmt.clone(), stmt.clone()));
    sig.add_term("let_stmt", fn2(expr.clone(), fn1(expr.clone(), stmt.clone()), stmt));

    sig.add_term("true_f", form.clone());
    sig.add_term("false_f", form.clone());
    sig.add_term("not_f", fn1(form.clone(), form.clone()));
    let bin_form = fn2(form.clone(), form.clone(), form.clone());
    for op in ["and_f", "or_f", "imp_f"] {
        sig.add_term(op, bin_form.clone());
    }
    sig.add_term("is_true", fn1(expr.clone(), form.clone()));
    sig.add_term("ret_post", fn1(fn1(expr.clone(), form.clone()), form.clone()));

    let bin_rel = fn2(expr.clone(), expr, form.clone());
    for rel in ["eq_f", "le_f", "lt_f", "ule_f", "ult_f"] {
        sig.add_term(rel, bin_rel.clone());
    }
    sig.add_term("pos_lt", fn2(pos.clone(), pos.clone(), form.clone()));
    let pos_rel3 = fn3(pos.clone(), pos.clone(), pos, form);
    sig.add_term("pos_add_rel", pos_rel3.clone());
    sig.add_term("pos_mul_rel", pos_rel3);

    rules::install_hoare_rules(&mut sig);
    sig
}
