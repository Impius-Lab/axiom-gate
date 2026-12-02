#![forbid(unsafe_code)]

use crate::parser::surface::{
    SurfaceDecl, SurfaceExpr, SurfaceFunc, SurfaceModule, SurfacePattern,
};
use std::collections::HashSet;

use super::top_sort::sort_declarations_cnf;

pub(crate) fn collect_zero_field_variants(decls: &[SurfaceDecl], out: &mut HashSet<String>) {
    let mut has_std_generic = false;
    let mut defined_type_names = HashSet::new();
    for d in decls {
        match d {
            SurfaceDecl::Use { module } if module == "std_generic" => {
                has_std_generic = true;
            }
            SurfaceDecl::TypeDef { name, .. } => {
                defined_type_names.insert(name.clone());
            }
            SurfaceDecl::EnumDef { name, variants, .. } => {
                defined_type_names.insert(name.clone());
                for v in variants {
                    if v.fields.is_empty() {
                        out.insert(v.name.clone());
                    }
                }
            }
            SurfaceDecl::MutualBlock(inner) => collect_zero_field_variants(inner, out),
            _ => {}
        }
    }
    if has_std_generic && !defined_type_names.contains("None") {
        out.insert("None".to_string());
    }
}

/// Formats a SurfaceModule to Canonical Normal Form (CNF)
pub fn format_cnf(module: &SurfaceModule) -> String {
    let mut out = String::new();
    out.push_str(&format!("mod {}\n\n", module.name));

    // Sort declarations into BLAKE3 Canonical Normal Form (topological order + min-heap tie breaker)
    let sorted_decls = sort_declarations_cnf(&module.decls);
    let mut zero_field_variants = HashSet::new();
    collect_zero_field_variants(&sorted_decls, &mut zero_field_variants);

    for (i, decl) in sorted_decls.iter().enumerate() {
        if i > 0 {
            let both_use = matches!(
                (&sorted_decls[i - 1], decl),
                (SurfaceDecl::Use { .. }, SurfaceDecl::Use { .. })
            );
            if !both_use {
                out.push('\n');
            }
        }
        format_decl_ctx(decl, &mut out, 0, &zero_field_variants);
    }

    out
}

pub(crate) fn format_decl(decl: &SurfaceDecl, out: &mut String, indent: usize) {
    let mut zf = HashSet::new();
    collect_zero_field_variants(std::slice::from_ref(decl), &mut zf);
    format_decl_ctx(decl, out, indent, &zf);
}

pub(crate) fn format_decl_ctx(
    decl: &SurfaceDecl,
    out: &mut String,
    indent: usize,
    zero_field_variants: &HashSet<String>,
) {
    let pad = " ".repeat(indent);
    match decl {
        SurfaceDecl::Use { module } => {
            out.push_str(&format!("{pad}use {module}\n"));
        }
        SurfaceDecl::Func(f) => {
            format_func_ctx(f, out, indent, zero_field_variants);
        }
        SurfaceDecl::TypeDef {
            name,
            type_params,
            fields,
        } => {
            let header = crate::wire::ast::format_generic_header(name, type_params);
            out.push_str(&format!("{pad}type {header} = {{\n"));
            for (fname, fty) in fields {
                out.push_str(&format!("{pad}  {fname}: {fty},\n"));
            }
            out.push_str(&format!("{pad}}}\n"));
        }
        SurfaceDecl::EnumDef {
            name,
            type_params,
            variants,
        } => {
            let header = crate::wire::ast::format_generic_header(name, type_params);
            out.push_str(&format!("{pad}type {header} = "));
            for (i, v) in variants.iter().enumerate() {
                if i > 0 {
                    out.push_str(" | ");
                }
                out.push_str(&v.name);
                if !v.fields.is_empty() {
                    out.push_str(" { ");
                    for (fi, (fname, fty)) in v.fields.iter().enumerate() {
                        if fi > 0 {
                            out.push_str(", ");
                        }
                        out.push_str(&format!("{fname}: {fty}"));
                    }
                    out.push_str(" }");
                }
            }
            out.push('\n');
        }
        SurfaceDecl::EffectDef { name, ops } => {
            out.push_str(&format!("{pad}eff {name} = {{\n"));
            for (op_name, op_sig) in ops {
                out.push_str(&format!("{pad}  {op_name}: {op_sig},\n"));
            }
            out.push_str(&format!("{pad}}}\n"));
        }
        SurfaceDecl::MutualBlock(inner) => {
            out.push_str(&format!("{pad}mutual {{\n"));
            for d in inner {
                format_decl_ctx(d, out, indent + 2, zero_field_variants);
            }
            out.push_str(&format!("{pad}}}\n"));
        }
    }
}

fn format_func_ctx(
    f: &SurfaceFunc,
    out: &mut String,
    indent: usize,
    zero_field_variants: &HashSet<String>,
) {
    let pad = " ".repeat(indent);
    let header = crate::wire::ast::format_generic_header(&f.name, &f.type_params);
    out.push_str(&format!("{pad}fn {header}("));
    for (i, p) in f.params.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        if p.is_borrow && !p.ty.starts_with('&') {
            out.push('&');
        }
        out.push_str(&format!("{}: {}", p.name, p.ty));
    }
    out.push(')');

    if f.ret_type != "unit" {
        out.push_str(&format!(" -> {}", f.ret_type));
    }

    if !f.effects.is_empty() {
        out.push_str(&format!(" with [{}]", f.effects.join(", ")));
    }

    for req in &f.requires {
        out.push_str("\n  req ");
        format_expr_ctx(req, out, indent + 2, zero_field_variants);
    }

    for ens in &f.ensures {
        out.push_str("\n  ens ");
        format_expr_ctx(ens, out, indent + 2, zero_field_variants);
    }

    out.push_str(" {\n");
    match &f.body {
        SurfaceExpr::Block(_)
        | SurfaceExpr::Let { .. }
        | SurfaceExpr::LetMut { .. }
        | SurfaceExpr::AssignMut { .. } => {
            format_expr_ctx(&f.body, out, indent + 2, zero_field_variants);
        }
        _ => {
            out.push_str(&" ".repeat(indent + 2));
            format_expr_ctx(&f.body, out, indent + 2, zero_field_variants);
        }
    }
    out.push('\n');
    out.push_str(&format!("{pad}}}\n"));
}

pub(crate) fn escape_surface_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            other => out.push(other),
        }
    }
    out
}

pub(crate) fn format_f64_cnf(bits: u64) -> String {
    let val = f64::from_bits(bits);
    let raw = format!("{val:?}");
    if !val.is_finite() || !raw.contains(['e', 'E']) {
        return raw;
    }

    let (neg, unsigned_raw) = match raw.strip_prefix('-') {
        Some(rest) => (true, rest),
        None => (false, raw.as_str()),
    };
    let Some((mant, exp_str)) = unsigned_raw
        .split_once('e')
        .or_else(|| unsigned_raw.split_once('E'))
    else {
        return raw;
    };
    let Ok(exp) = exp_str.parse::<i32>() else {
        return raw;
    };
    let (int_part, frac_part) = match mant.split_once('.') {
        Some((i, f)) => (i, f),
        None => (mant, ""),
    };
    if int_part.is_empty()
        || !int_part.bytes().all(|b| b.is_ascii_digit())
        || !frac_part.bytes().all(|b| b.is_ascii_digit())
    {
        return raw;
    }

    let mut digits = String::with_capacity(int_part.len() + frac_part.len());
    digits.push_str(int_part);
    digits.push_str(frac_part);

    let dec_pos = (int_part.len() as i32) + exp;
    let mut candidate = String::new();
    if neg {
        candidate.push('-');
    }
    if dec_pos <= 0 {
        let leading_zeros = (-dec_pos) as usize;
        candidate.push_str("0.");
        candidate.push_str(&"0".repeat(leading_zeros));
        candidate.push_str(&digits);
    } else {
        let split_idx = dec_pos as usize;
        if split_idx >= digits.len() {
            candidate.push_str(&digits);
            candidate.push_str(&"0".repeat(split_idx - digits.len()));
            candidate.push_str(".0");
        } else {
            candidate.push_str(&digits[..split_idx]);
            candidate.push('.');
            candidate.push_str(&digits[split_idx..]);
        }
    }

    if candidate.parse::<f64>().map(f64::to_bits) == Ok(bits) {
        candidate
    } else {
        raw
    }
}

pub fn format_expr(expr: &SurfaceExpr, out: &mut String, indent: usize) {
    format_expr_ctx(expr, out, indent, &HashSet::new());
}

pub(crate) fn format_expr_ctx(
    expr: &SurfaceExpr,
    out: &mut String,
    indent: usize,
    zero_field_variants: &HashSet<String>,
) {
    let pad = " ".repeat(indent);
    match expr {
        SurfaceExpr::Var(name) => out.push_str(name),
        SurfaceExpr::ConstU64(n) => out.push_str(&n.to_string()),
        SurfaceExpr::ConstI64(n) => out.push_str(&n.to_string()),
        SurfaceExpr::ConstF64(b) => out.push_str(&format_f64_cnf(*b)),
        SurfaceExpr::ConstBool(b) => out.push_str(if *b { "true" } else { "false" }),
        SurfaceExpr::ConstUnit => out.push_str("()"),
        SurfaceExpr::StringLit(s) => out.push_str(&format!("\"{}\"", escape_surface_str(s))),
        SurfaceExpr::Let { name, val, body } => {
            out.push_str(&format!("{pad}let {name} = "));
            format_expr_ctx(val, out, 0, zero_field_variants);
            out.push_str(";\n");
            match **body {
                SurfaceExpr::Let { .. }
                | SurfaceExpr::LetMut { .. }
                | SurfaceExpr::AssignMut { .. } => {
                    format_expr_ctx(body, out, indent, zero_field_variants)
                }
                _ => {
                    out.push_str(&pad);
                    format_expr_ctx(body, out, indent, zero_field_variants);
                }
            }
        }
        SurfaceExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            out.push_str("if ");
            format_expr_ctx(cond, out, 0, zero_field_variants);
            out.push_str(" then {\n");
            format_expr_ctx(then_branch, out, indent + 2, zero_field_variants);
            out.push_str(&format!("\n{pad}}} else {{\n"));
            format_expr_ctx(else_branch, out, indent + 2, zero_field_variants);
            out.push_str(&format!("\n{pad}}}"));
        }
        SurfaceExpr::Match { scrutinee, arms } => {
            out.push_str("match ");
            let scrut_needs_paren = matches!(
                &**scrutinee,
                SurfaceExpr::Match { .. }
                    | SurfaceExpr::If { .. }
                    | SurfaceExpr::Let { .. }
                    | SurfaceExpr::LetMut { .. }
                    | SurfaceExpr::AssignMut { .. }
                    | SurfaceExpr::Block(_)
            );
            if scrut_needs_paren {
                out.push('(');
                format_expr_ctx(scrutinee, out, 0, zero_field_variants);
                out.push(')');
            } else {
                format_expr_ctx(scrutinee, out, 0, zero_field_variants);
            }
            out.push_str(" {\n");
            let arm_pad = " ".repeat(indent + 2);
            for arm in arms {
                out.push_str(&arm_pad);
                out.push_str("case ");
                format_pattern_ctx(&arm.pattern, out, zero_field_variants);
                out.push_str(" => ");
                match &arm.body {
                    SurfaceExpr::Let { .. }
                    | SurfaceExpr::LetMut { .. }
                    | SurfaceExpr::AssignMut { .. }
                    | SurfaceExpr::Block(_) => {
                        out.push_str("{\n");
                        format_expr_ctx(&arm.body, out, indent + 4, zero_field_variants);
                        out.push_str(&format!("\n{arm_pad}}},\n"));
                    }
                    _ => {
                        format_expr_ctx(&arm.body, out, indent + 2, zero_field_variants);
                        out.push_str(",\n");
                    }
                }
            }
            out.push_str(&format!("{pad}}}"));
        }
        SurfaceExpr::Call {
            func,
            type_args,
            args,
        } => {
            let callee = crate::wire::ast::format_generic_header(func, type_args);
            out.push_str(&format!("{callee}("));
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                format_expr_ctx(a, out, 0, zero_field_variants);
            }
            out.push(')');
        }
        SurfaceExpr::Binary { op, lhs, rhs } => {
            let (l_bp, r_bp) = op_binding_power(op).unwrap_or((0, 0));

            let lhs_needs_paren = match &**lhs {
                SurfaceExpr::Binary { op: lhs_op, .. } => {
                    let (lhs_l_bp, _) = op_binding_power(lhs_op).unwrap_or((0, 0));
                    lhs_l_bp < l_bp
                }
                SurfaceExpr::If { .. }
                | SurfaceExpr::Match { .. }
                | SurfaceExpr::Let { .. }
                | SurfaceExpr::LetMut { .. }
                | SurfaceExpr::AssignMut { .. }
                | SurfaceExpr::Ret(_) => true,
                _ => false,
            };
            if lhs_needs_paren {
                out.push('(');
                format_expr_ctx(lhs, out, 0, zero_field_variants);
                out.push(')');
            } else {
                format_expr_ctx(lhs, out, 0, zero_field_variants);
            }

            out.push_str(&format!(" {op} "));

            let rhs_needs_paren = match &**rhs {
                SurfaceExpr::Binary { op: rhs_op, .. } => {
                    let (rhs_l_bp, _) = op_binding_power(rhs_op).unwrap_or((0, 0));
                    rhs_l_bp < r_bp
                }
                SurfaceExpr::If { .. }
                | SurfaceExpr::Match { .. }
                | SurfaceExpr::Let { .. }
                | SurfaceExpr::LetMut { .. }
                | SurfaceExpr::AssignMut { .. }
                | SurfaceExpr::Ret(_)
                | SurfaceExpr::Unary { .. } => true,
                SurfaceExpr::ConstI64(n) if *n < 0 => true,
                _ => false,
            };
            if rhs_needs_paren {
                out.push('(');
                format_expr_ctx(rhs, out, 0, zero_field_variants);
                out.push(')');
            } else {
                format_expr_ctx(rhs, out, 0, zero_field_variants);
            }
        }
        SurfaceExpr::Unary { op, expr } => {
            out.push_str(op);
            let needs_paren = matches!(
                &**expr,
                SurfaceExpr::Binary { .. }
                    | SurfaceExpr::If { .. }
                    | SurfaceExpr::Match { .. }
                    | SurfaceExpr::Let { .. }
                    | SurfaceExpr::LetMut { .. }
                    | SurfaceExpr::AssignMut { .. }
                    | SurfaceExpr::Ret(_)
                    | SurfaceExpr::Unary { .. }
                    | SurfaceExpr::FieldAccess { .. }
            ) || matches!(&**expr, SurfaceExpr::ConstI64(n) if *n < 0);
            if needs_paren {
                out.push('(');
                format_expr_ctx(expr, out, 0, zero_field_variants);
                out.push(')');
            } else {
                format_expr_ctx(expr, out, 0, zero_field_variants);
            }
        }
        SurfaceExpr::Block(exprs) => {
            for (i, e) in exprs.iter().enumerate() {
                if i > 0 {
                    out.push_str(";\n");
                }
                out.push_str(&pad);
                format_expr_ctx(e, out, indent, zero_field_variants);
            }
        }
        SurfaceExpr::Ret(e) => {
            out.push_str("ret ");
            format_expr_ctx(e, out, 0, zero_field_variants);
        }
        SurfaceExpr::FieldAccess { target, field } => {
            let needs_paren = matches!(
                &**target,
                SurfaceExpr::Binary { .. }
                    | SurfaceExpr::Unary { .. }
                    | SurfaceExpr::If { .. }
                    | SurfaceExpr::Match { .. }
                    | SurfaceExpr::Let { .. }
                    | SurfaceExpr::LetMut { .. }
                    | SurfaceExpr::AssignMut { .. }
                    | SurfaceExpr::Ret(_)
            ) || matches!(&**target, SurfaceExpr::ConstI64(n) if *n < 0);
            if needs_paren {
                out.push('(');
                format_expr_ctx(target, out, 0, zero_field_variants);
                out.push(')');
            } else {
                format_expr_ctx(target, out, 0, zero_field_variants);
            }
            out.push_str(&format!(".{field}"));
        }
        SurfaceExpr::Loop { init, cond, step } => {
            out.push_str("loop(");
            for (i, (var, val)) in init.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                out.push_str(&format!("{var} = "));
                format_expr_ctx(val, out, 0, zero_field_variants);
            }
            out.push_str("; ");
            format_expr_ctx(cond, out, 0, zero_field_variants);
            out.push_str("; ");
            if let SurfaceExpr::DialectOp {
                dialect,
                op,
                args,
                attrs,
            } = &**step
            {
                if dialect == "core" && op == "tuple" && attrs.is_empty() {
                    for (i, a) in args.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        format_expr_ctx(a, out, 0, zero_field_variants);
                    }
                    out.push(')');
                    return;
                }
            }
            format_expr_ctx(step, out, 0, zero_field_variants);
            out.push(')');
        }
        SurfaceExpr::RecordConstruct {
            ctor,
            type_args,
            fields,
        } => {
            let head = crate::wire::ast::format_generic_header(ctor, type_args);
            if fields.is_empty() && zero_field_variants.contains(ctor.as_str()) {
                out.push_str(&head);
            } else if fields.is_empty() {
                out.push_str(&format!("{head} {{}}"));
            } else {
                out.push_str(&format!("{head} {{ "));
                for (i, (fname, fval)) in fields.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&format!("{fname}: "));
                    format_expr_ctx(fval, out, 0, zero_field_variants);
                }
                out.push_str(" }");
            }
        }
        SurfaceExpr::DropReuse(name) => {
            out.push_str(&format!("drop_reuse({name})"));
        }
        SurfaceExpr::Reuse { token, ctor, args } => {
            out.push_str(&format!("reuse({token}, {ctor}("));
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                format_expr_ctx(a, out, 0, zero_field_variants);
            }
            out.push_str("))");
        }
        SurfaceExpr::DialectOp {
            dialect,
            op,
            args,
            attrs,
        } => {
            out.push_str(&format!("{dialect}.{op}("));
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                format_expr_ctx(a, out, 0, zero_field_variants);
            }
            out.push(')');
            if !attrs.is_empty() {
                out.push_str(" @[");
                for (i, (k, v)) in attrs.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    out.push_str(&format!(
                        "\"{}\": \"{}\"",
                        escape_surface_str(k),
                        escape_surface_str(v)
                    ));
                }
                out.push(']');
            }
        }
        SurfaceExpr::LetMut { name, val, body } => {
            out.push_str(&format!("{pad}let mut {name} = "));
            format_expr_ctx(val, out, 0, zero_field_variants);
            out.push_str(";\n");
            match **body {
                SurfaceExpr::Let { .. }
                | SurfaceExpr::LetMut { .. }
                | SurfaceExpr::AssignMut { .. } => {
                    format_expr_ctx(body, out, indent, zero_field_variants)
                }
                _ => {
                    out.push_str(&pad);
                    format_expr_ctx(body, out, indent, zero_field_variants);
                }
            }
        }
        SurfaceExpr::AssignMut { target, val, body } => {
            out.push_str(&format!("{pad}{target} = "));
            format_expr_ctx(val, out, 0, zero_field_variants);
            out.push_str(";\n");
            match **body {
                SurfaceExpr::Let { .. }
                | SurfaceExpr::LetMut { .. }
                | SurfaceExpr::AssignMut { .. } => {
                    format_expr_ctx(body, out, indent, zero_field_variants)
                }
                _ => {
                    out.push_str(&pad);
                    format_expr_ctx(body, out, indent, zero_field_variants);
                }
            }
        }
        SurfaceExpr::Dup(name) => {
            out.push_str(&format!("dup({name})"));
        }
        SurfaceExpr::Drop(name) => {
            out.push_str(&format!("drop({name})"));
        }
        SurfaceExpr::RegionScope { region, body } => {
            out.push_str(&format!("reg {region} {{\n"));
            format_expr_ctx(body, out, indent + 2, zero_field_variants);
            out.push_str(&format!("\n{pad}}}"));
        }
        SurfaceExpr::RegionAlloc { region, ctor, args } => {
            out.push_str(&format!("alloc_reg({region}, {ctor}("));
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                format_expr_ctx(a, out, 0, zero_field_variants);
            }
            out.push_str("))");
        }
    }
}

fn format_pattern_ctx(
    pat: &SurfacePattern,
    out: &mut String,
    zero_field_variants: &HashSet<String>,
) {
    match pat {
        SurfacePattern::Wildcard => out.push('_'),
        SurfacePattern::Var(v) => out.push_str(v),
        SurfacePattern::LitU64(n) => out.push_str(&n.to_string()),
        SurfacePattern::LitI64(n) => out.push_str(&n.to_string()),
        SurfacePattern::LitBool(b) => out.push_str(if *b { "true" } else { "false" }),
        SurfacePattern::Record { ctor, fields } => {
            if fields.is_empty() && zero_field_variants.contains(ctor.as_str()) {
                out.push_str(ctor);
            } else if fields.is_empty() {
                out.push_str(&format!("{ctor} {{}}"));
            } else {
                out.push_str(&format!("{ctor} {{ "));
                for (i, (fname, binding)) in fields.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    if fname == binding {
                        out.push_str(fname);
                    } else {
                        out.push_str(&format!("{fname}: {binding}"));
                    }
                }
                out.push_str(" }");
            }
        }
    }
}

fn op_binding_power(op: &str) -> Option<(u8, u8)> {
    match op {
        "||" => Some((1, 2)),
        "&&" => Some((3, 4)),
        "==" | "!=" | "<" | "<=" | ">" | ">=" => Some((5, 6)),
        "|" => Some((7, 8)),
        "^" => Some((8, 9)),
        "&" => Some((9, 10)),
        "+" | "-" => Some((11, 12)),
        "*" | "/" | "%" => Some((20, 21)),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{format_cnf, parse_surface};

    #[test]
    fn test_format_f64_cnf_fixed_decimal_and_roundtrip() {
        let samples = [
            0.0_f64,
            -0.0_f64,
            0.5_f64,
            0.00000001_f64,
            -0.00000001_f64,
            2.5e-12_f64,
            1e20_f64,
            (3.402_823_4e38_f32) as f64,
            f64::MIN_POSITIVE,
            f64::from_bits(1),
            f64::MAX,
        ];
        for v in samples {
            let bits = v.to_bits();
            let formatted = format_f64_cnf(bits);
            assert!(
                !formatted.contains(['e', 'E']),
                "CNF float must not emit scientific exponent: {formatted}"
            );
            assert!(
                formatted.contains('.'),
                "CNF float must retain decimal point: {formatted}"
            );
            assert_eq!(
                formatted.parse::<f64>().unwrap().to_bits(),
                bits,
                "Bit-exact roundtrip failed for {v:?} -> {formatted}"
            );
        }
    }

    #[test]
    fn test_scientific_surface_lex_and_cnf_fixed_point() {
        let src = r#"mod quant_eps
  fn clamp_eps(x: f64) -> f64 with [pure]
    ens ret >= 0.00000001
  {
    if x <= 1e-8 then {
      1.0E-8
    } else {
      x + 2.5e-10
    }
  }
end
"#;
        let m1 = parse_surface(src).expect("scientific float literals must parse");
        let cnf1 = format_cnf(&m1);
        assert!(cnf1.contains("0.00000001"), "CNF output: {cnf1}");
        assert!(!cnf1.contains("1e-8") && !cnf1.contains("1.0E-8"));
        let m2 = parse_surface(&cnf1).expect("CNF output must re-parse cleanly");
        assert_eq!(m1, m2);
        let cnf2 = format_cnf(&m2);
        assert_eq!(cnf1, cnf2, "format_cnf must be an exact fixed point");
    }
}
