#![forbid(unsafe_code)]

use super::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use crate::diagnostic::{DiagnosticGraph, SourceSpan};

/// Maximum nesting depth allowed when parsing S-expressions
pub const MAX_SEXPR_DEPTH: usize = 256;

pub(crate) fn escape_sexpr_str(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}

fn collect_sexpr_types(nodes: &[SExpr]) -> Vec<String> {
    let mut out = Vec::with_capacity(nodes.len());
    let mut i = 0;
    while i < nodes.len() {
        if nodes[i].as_atom() == Some("&mut") {
            if let Some(next) = nodes.get(i + 1).and_then(|x| x.as_atom()) {
                if next.starts_with('[') && next.ends_with(']') {
                    out.push(format!("&mut {next}"));
                    i += 2;
                    continue;
                }
            }
        }
        if let Some(s) = nodes[i].as_string() {
            out.push(s.to_string());
        }
        i += 1;
    }
    out
}

fn format_type_sexpr(ty: &str) -> String {
    if ty.chars().any(char::is_whitespace) || ty.contains(['(', ')', '"', ';']) {
        format!("\"{}\"", escape_sexpr_str(ty))
    } else {
        ty.to_string()
    }
}

fn format_single_decl_sexpr(decl: &WireDecl, out: &mut String, base_indent: usize) {
    let pad = " ".repeat(base_indent);
    let inner_pad = " ".repeat(base_indent + 2);
    match decl {
        WireDecl::Func(f) => {
            let (base_name, type_params) = super::ast::split_generic_header(&f.name);
            out.push_str(&format!("{pad}(func \"{}\"\n", escape_sexpr_str(base_name)));
            if !type_params.is_empty() {
                let tp_str = type_params
                    .iter()
                    .map(|tp| format_type_sexpr(tp))
                    .collect::<Vec<_>>()
                    .join(" ");
                out.push_str(&format!("{inner_pad}(type_params {tp_str})\n"));
            }
            let params_str = f
                .params
                .iter()
                .map(|p| format_type_sexpr(p))
                .collect::<Vec<_>>()
                .join(" ");
            out.push_str(&format!("{inner_pad}(params {params_str})\n"));
            if f.param_borrows.iter().any(|&b| b) {
                let borrows_str = f
                    .param_borrows
                    .iter()
                    .map(|&b| if b { "true" } else { "false" })
                    .collect::<Vec<_>>()
                    .join(" ");
                out.push_str(&format!("{inner_pad}(borrows {borrows_str})\n"));
            }
            out.push_str(&format!(
                "{inner_pad}(ret {})\n",
                format_type_sexpr(&f.ret_type)
            ));
            out.push_str(&format!("{inner_pad}(effects {})\n", f.effects.join(" ")));
            for req in &f.requires {
                out.push_str(&format!("{inner_pad}(req "));
                format_expr_sexpr(req, out, base_indent);
                out.push_str(")\n");
            }
            for ens in &f.ensures {
                out.push_str(&format!("{inner_pad}(ens "));
                format_expr_sexpr(ens, out, base_indent);
                out.push_str(")\n");
            }
            out.push_str(&format!("{inner_pad}(body "));
            format_expr_sexpr(&f.body, out, base_indent);
            out.push_str(&format!(")\n{pad})\n"));
        }
        WireDecl::TypeDef { name, fields } => {
            let (base_name, type_params) = super::ast::split_generic_header(name);
            out.push_str(&format!("{pad}(type \"{}\"\n", escape_sexpr_str(base_name)));
            if !type_params.is_empty() {
                let tp_str = type_params
                    .iter()
                    .map(|tp| format_type_sexpr(tp))
                    .collect::<Vec<_>>()
                    .join(" ");
                out.push_str(&format!("{inner_pad}(type_params {tp_str})\n"));
            }
            for (fname, fty) in fields {
                out.push_str(&format!(
                    "{inner_pad}(field \"{}\" {})\n",
                    escape_sexpr_str(fname),
                    format_type_sexpr(fty)
                ));
            }
            out.push_str(&format!("{pad})\n"));
        }
        WireDecl::EffectDef { name, ops } => {
            out.push_str(&format!("{pad}(effect \"{}\"\n", escape_sexpr_str(name)));
            for (op_name, op_sig) in ops {
                out.push_str(&format!(
                    "{inner_pad}(op \"{}\" \"{}\")\n",
                    escape_sexpr_str(op_name),
                    escape_sexpr_str(op_sig)
                ));
            }
            out.push_str(&format!("{pad})\n"));
        }
    }
}

/// Serializes a WireModule to canonical S-expression Wire format (spec/02 §3)
pub fn format_wire_sexpr(module: &WireModule) -> String {
    let mut out = String::new();
    out.push_str(&format!("(module {}\n", hex::encode(module.hash)));

    let mut consumed = vec![false; module.decls.len()];
    for i in 0..module.decls.len() {
        if consumed[i] {
            continue;
        }
        if let WireDecl::EffectDef { name, ops } = &module.decls[i] {
            if name.starts_with(crate::isomorphism::debruijn::MUTUAL_GROUP_PREFIX) {
                let mut tentative = consumed.clone();
                tentative[i] = true;
                let mut matched_indices = Vec::with_capacity(ops.len());
                let mut all_found = true;
                for (expected_kind, expected_name) in ops {
                    if let Some(found_idx) = ((i + 1)..module.decls.len()).chain(0..i).find(|&k| {
                        !tentative[k]
                            && crate::isomorphism::debruijn::wire_decl_kind(&module.decls[k])
                                == expected_kind.as_str()
                            && module.decls[k].name() == expected_name.as_str()
                    }) {
                        tentative[found_idx] = true;
                        matched_indices.push(found_idx);
                    } else {
                        all_found = false;
                        break;
                    }
                }
                if all_found {
                    consumed = tentative;
                    out.push_str("  (mutual\n");
                    for idx in matched_indices {
                        format_single_decl_sexpr(&module.decls[idx], &mut out, 4);
                    }
                    out.push_str("  )\n");
                    continue;
                }
            }
        }
        consumed[i] = true;
        format_single_decl_sexpr(&module.decls[i], &mut out, 2);
    }

    out.push_str(")\n");
    out
}

pub fn format_expr_sexpr(expr: &WireExpr, out: &mut String, indent: usize) {
    match expr {
        WireExpr::Var(idx) => out.push_str(&format!("(var {idx})")),
        WireExpr::FreeVar(name) => {
            out.push_str(&format!("(free_var \"{}\")", escape_sexpr_str(name)))
        }
        WireExpr::ConstU64(n) => out.push_str(&format!("(const_u64 {n})")),
        WireExpr::ConstI64(n) => out.push_str(&format!("(const_i64 {n})")),
        WireExpr::ConstF64(b) => out.push_str(&format!("(const_f64 {b})")),
        WireExpr::ConstBool(b) => out.push_str(&format!("(const_bool {b})")),
        WireExpr::ConstUnit => out.push_str("(const_unit)"),
        WireExpr::StringLit(s) => out.push_str(&format!("(string \"{}\")", escape_sexpr_str(s))),
        WireExpr::Let(val, body) => {
            out.push_str("(let ");
            format_expr_sexpr(val, out, indent);
            out.push(' ');
            format_expr_sexpr(body, out, indent);
            out.push(')');
        }
        WireExpr::Gamma(cond, then_b, else_b) => {
            out.push_str("(gamma ");
            format_expr_sexpr(cond, out, indent);
            out.push(' ');
            format_expr_sexpr(then_b, out, indent);
            out.push(' ');
            format_expr_sexpr(else_b, out, indent);
            out.push(')');
        }
        WireExpr::Call(name, args) => {
            let (base_name, type_args) = super::ast::split_generic_header(name);
            out.push_str(&format!("(call \"{}\"", escape_sexpr_str(base_name)));
            if !type_args.is_empty() {
                let ta_str = type_args
                    .iter()
                    .map(|ta| format_type_sexpr(ta))
                    .collect::<Vec<_>>()
                    .join(" ");
                out.push_str(&format!(" (type_args {ta_str})"));
            }
            for a in args {
                out.push(' ');
                format_expr_sexpr(a, out, indent);
            }
            out.push(')');
        }
        WireExpr::Add(l, r) => format_bin("add", l, r, out, indent),
        WireExpr::Sub(l, r) => format_bin("sub", l, r, out, indent),
        WireExpr::Mul(l, r) => format_bin("mul", l, r, out, indent),
        WireExpr::Le(l, r) => format_bin("le", l, r, out, indent),
        WireExpr::Eq(l, r) => format_bin("eq", l, r, out, indent),
        WireExpr::Binary(op, l, r) => {
            format_bin(&format!("bin \"{}\"", escape_sexpr_str(op)), l, r, out, indent)
        }
        WireExpr::Unary(op, e) => {
            out.push_str(&format!("(un \"{}\" ", escape_sexpr_str(op)));
            format_expr_sexpr(e, out, indent);
            out.push(')');
        }
        WireExpr::Block(exprs) => {
            out.push_str("(block");
            for e in exprs {
                out.push(' ');
                format_expr_sexpr(e, out, indent);
            }
            out.push(')');
        }
        WireExpr::Ret(e) => {
            out.push_str("(ret ");
            format_expr_sexpr(e, out, indent);
            out.push(')');
        }
        WireExpr::FieldAccess(target, f) => {
            out.push_str(&format!("(field \"{}\" ", escape_sexpr_str(f)));
            format_expr_sexpr(target, out, indent);
            out.push(')');
        }
        WireExpr::DropReuse(idx) => out.push_str(&format!("(drop_reuse {idx})")),
        WireExpr::Reuse(idx, ctor, args) => {
            out.push_str(&format!("(reuse {idx} \"{}\"", escape_sexpr_str(ctor)));
            for a in args {
                out.push(' ');
                format_expr_sexpr(a, out, indent);
            }
            out.push(')');
        }
        WireExpr::DialectOp {
            dialect,
            op,
            args,
            attrs,
        } => {
            out.push_str(&format!(
                "(dialect \"{}\" \"{}\"",
                escape_sexpr_str(dialect),
                escape_sexpr_str(op)
            ));
            for a in args {
                out.push(' ');
                format_expr_sexpr(a, out, indent);
            }
            if !attrs.is_empty() {
                out.push_str(" (attrs");
                for (k, v) in attrs {
                    out.push_str(&format!(
                        " (\"{}\" \"{}\")",
                        escape_sexpr_str(k),
                        escape_sexpr_str(v)
                    ));
                }
                out.push(')');
            }
            out.push(')');
        }
        WireExpr::Dup(idx) => out.push_str(&format!("(dup {idx})")),
        WireExpr::Drop(idx) => out.push_str(&format!("(drop {idx})")),
        WireExpr::RegionScope(region, body) => {
            out.push_str(&format!("(reg \"{}\" ", escape_sexpr_str(region)));
            format_expr_sexpr(body, out, indent);
            out.push(')');
        }
        WireExpr::RegionAlloc(region, ctor, args) => {
            out.push_str(&format!(
                "(alloc_reg \"{}\" \"{}\"",
                escape_sexpr_str(region),
                escape_sexpr_str(ctor)
            ));
            for a in args {
                out.push(' ');
                format_expr_sexpr(a, out, indent);
            }
            out.push(')');
        }
        WireExpr::LetMut(val, body) => {
            out.push_str("(let_mut ");
            format_expr_sexpr(val, out, indent);
            out.push(' ');
            format_expr_sexpr(body, out, indent);
            out.push(')');
        }
        WireExpr::AssignMut(idx, val, body) => {
            out.push_str(&format!("(assign_mut {idx} "));
            format_expr_sexpr(val, out, indent);
            out.push(' ');
            format_expr_sexpr(body, out, indent);
            out.push(')');
        }
    }
}

fn format_bin(op: &str, l: &WireExpr, r: &WireExpr, out: &mut String, indent: usize) {
    out.push_str(&format!("({op} "));
    format_expr_sexpr(l, out, indent);
    out.push(' ');
    format_expr_sexpr(r, out, indent);
    out.push(')');
}

// =========================================================================
// S-Expression CST & Deserialization
// =========================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SExpr {
    Atom(String, SourceSpan),
    StringLit(String, SourceSpan),
    List(Vec<SExpr>, SourceSpan),
}

impl SExpr {
    pub fn span(&self) -> SourceSpan {
        match self {
            Self::Atom(_, sp) | Self::StringLit(_, sp) | Self::List(_, sp) => sp.clone(),
        }
    }

    pub fn as_atom(&self) -> Option<&str> {
        match self {
            Self::Atom(s, _) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_string(&self) -> Option<&str> {
        match self {
            Self::StringLit(s, _) => Some(s.as_str()),
            Self::Atom(s, _) => Some(s.as_str()),
            _ => None,
        }
    }

    pub fn as_list(&self) -> Option<&[SExpr]> {
        match self {
            Self::List(l, _) => Some(l.as_slice()),
            _ => None,
        }
    }
}

#[derive(Clone)]
enum SExprLexToken {
    LParen,
    RParen,
    Atom(String),
    StringLit(String),
}

pub fn parse_sexpr_tokens(input: &str) -> Result<Vec<SExpr>, DiagnosticGraph> {
    if input.trim().is_empty() {
        return Err(DiagnosticGraph::error(
            "E0100_EMPTY_INPUT",
            "Input is empty",
            SourceSpan {
                start_line: 1,
                start_col: 1,
                end_line: 1,
                end_col: 1,
            },
            Some("Provide valid S-expression syntax.".into()),
        ));
    }

    let mut tokens: Vec<(SExprLexToken, SourceSpan)> = Vec::new();
    let mut chars = input.char_indices().peekable();
    let mut line = 1u32;
    let mut col = 1u32;

    while let Some(&(_, c)) = chars.peek() {
        match c {
            ' ' | '\t' | '\r' => {
                chars.next();
                col += 1;
            }
            '\n' => {
                chars.next();
                line += 1;
                col = 1;
            }
            ';' => {
                chars.next();
                while let Some(&(_, ch)) = chars.peek() {
                    chars.next();
                    if ch == '\n' {
                        line += 1;
                        col = 1;
                        break;
                    }
                }
            }
            '(' => {
                chars.next();
                let sp = SourceSpan {
                    start_line: line,
                    start_col: col,
                    end_line: line,
                    end_col: col + 1,
                };
                tokens.push((SExprLexToken::LParen, sp));
                col += 1;
            }
            ')' => {
                chars.next();
                let sp = SourceSpan {
                    start_line: line,
                    start_col: col,
                    end_line: line,
                    end_col: col + 1,
                };
                tokens.push((SExprLexToken::RParen, sp));
                col += 1;
            }
            '"' => {
                let start_line = line;
                let start_col = col;
                chars.next(); // consume opening quote
                col += 1;
                let mut s = String::new();
                let mut closed = false;

                while let Some((_, ch)) = chars.next() {
                    if ch == '\\' {
                        col += 1;
                        if let Some((_, escaped)) = chars.next() {
                            col += 1;
                            match escaped {
                                'n' => s.push('\n'),
                                't' => s.push('\t'),
                                'r' => s.push('\r'),
                                '\\' => s.push('\\'),
                                '"' => s.push('"'),
                                other => {
                                    s.push('\\');
                                    s.push(other);
                                }
                            }
                        }
                    } else if ch == '"' {
                        col += 1;
                        closed = true;
                        break;
                    } else {
                        if ch == '\n' {
                            line += 1;
                            col = 1;
                        } else {
                            col += 1;
                        }
                        s.push(ch);
                    }
                }

                if !closed {
                    return Err(DiagnosticGraph::error(
                        "E0104_UNTERMINATED_STRING",
                        "Unterminated string literal in S-expression",
                        SourceSpan {
                            start_line,
                            start_col,
                            end_line: line,
                            end_col: col,
                        },
                        Some("Close string with '\"'.".into()),
                    ));
                }

                tokens.push((
                    SExprLexToken::StringLit(s),
                    SourceSpan {
                        start_line,
                        start_col,
                        end_line: line,
                        end_col: col,
                    },
                ));
            }
            '[' => {
                let start_line = line;
                let start_col = col;
                let mut b = String::new();
                let mut depth = 0;

                for (_, ch) in chars.by_ref() {
                    b.push(ch);
                    if ch == '[' {
                        depth += 1;
                    } else if ch == ']' {
                        depth -= 1;
                        if depth == 0 {
                            col += 1;
                            break;
                        }
                    }
                    if ch == '\n' {
                        line += 1;
                        col = 1;
                    } else {
                        col += 1;
                    }
                }

                if depth > 0 {
                    return Err(DiagnosticGraph::error(
                        "E0104_UNTERMINATED_BRACKET",
                        "Unterminated '[' in S-expression",
                        SourceSpan {
                            start_line,
                            start_col,
                            end_line: line,
                            end_col: col,
                        },
                        Some("Close bracket with ']'.".into()),
                    ));
                }

                tokens.push((
                    SExprLexToken::Atom(b),
                    SourceSpan {
                        start_line,
                        start_col,
                        end_line: line,
                        end_col: col,
                    },
                ));
            }
            _ => {
                let start_line = line;
                let start_col = col;
                let mut a = String::new();

                while let Some(&(_, ch)) = chars.peek() {
                    if ch.is_whitespace() || ch == '(' || ch == ')' || ch == '"' || ch == ';' {
                        break;
                    }
                    a.push(ch);
                    chars.next();
                    col += 1;
                }

                tokens.push((
                    SExprLexToken::Atom(a),
                    SourceSpan {
                        start_line,
                        start_col,
                        end_line: line,
                        end_col: col,
                    },
                ));
            }
        }
    }

    let mut cursor = 0;
    let mut results = Vec::new();
    while cursor < tokens.len() {
        let (expr, next_cursor) = parse_sexpr_node(&tokens, cursor, 0)?;
        results.push(expr);
        cursor = next_cursor;
    }

    Ok(results)
}

fn parse_sexpr_node(
    tokens: &[(SExprLexToken, SourceSpan)],
    pos: usize,
    depth: usize,
) -> Result<(SExpr, usize), DiagnosticGraph> {
    if depth > MAX_SEXPR_DEPTH {
        let sp = tokens
            .get(pos)
            .map(|t| t.1.clone())
            .unwrap_or(SourceSpan {
                start_line: 1,
                start_col: 1,
                end_line: 1,
                end_col: 1,
            });
        return Err(DiagnosticGraph::error(
            "E0105_RECURSION_LIMIT_EXCEEDED",
            format!("Maximum S-expression nesting depth ({MAX_SEXPR_DEPTH}) exceeded"),
            sp,
            Some("Simplify deeply nested expressions.".into()),
        ));
    }

    if pos >= tokens.len() {
        return Err(DiagnosticGraph::error(
            "E0101_UNEXPECTED_TOKEN",
            "Unexpected end of input while parsing S-expression",
            SourceSpan {
                start_line: 1,
                start_col: 1,
                end_line: 1,
                end_col: 1,
            },
            Some("Ensure all opening '(' have matching ')'.".into()),
        ));
    }

    match &tokens[pos].0 {
        SExprLexToken::LParen => {
            let start_sp = tokens[pos].1.clone();
            let mut curr = pos + 1;
            let mut items = Vec::new();

            while curr < tokens.len() {
                if let SExprLexToken::RParen = &tokens[curr].0 {
                    let end_sp = tokens[curr].1.clone();
                    let combined_sp = SourceSpan {
                        start_line: start_sp.start_line,
                        start_col: start_sp.start_col,
                        end_line: end_sp.end_line,
                        end_col: end_sp.end_col,
                    };
                    return Ok((SExpr::List(items, combined_sp), curr + 1));
                }

                let (child, next_curr) = parse_sexpr_node(tokens, curr, depth + 1)?;
                items.push(child);
                curr = next_curr;
            }

            Err(DiagnosticGraph::error(
                "E0101_UNEXPECTED_TOKEN",
                "Unclosed '(' in S-expression",
                start_sp,
                Some("Add matching ')'.".into()),
            ))
        }
        SExprLexToken::RParen => Err(DiagnosticGraph::error(
            "E0101_UNEXPECTED_TOKEN",
            "Unexpected ')' without matching '('",
            tokens[pos].1.clone(),
            Some("Remove extraneous ')'.".into()),
        )),
        SExprLexToken::Atom(s) => Ok((SExpr::Atom(s.clone(), tokens[pos].1.clone()), pos + 1)),
        SExprLexToken::StringLit(s) => {
            Ok((SExpr::StringLit(s.clone(), tokens[pos].1.clone()), pos + 1))
        }
    }
}

/// Parses an S-expression wire module string into a WireModule
pub fn parse_wire_module(input: &str) -> Result<WireModule, DiagnosticGraph> {
    let nodes = parse_sexpr_tokens(input)?;
    if nodes.is_empty() {
        return Err(DiagnosticGraph::error(
            "E0100_EMPTY_INPUT",
            "Expected S-expression wire module, found empty input",
            SourceSpan {
                start_line: 1,
                start_col: 1,
                end_line: 1,
                end_col: 1,
            },
            Some("Provide a valid S-expression module: (module <hash> ...)".into()),
        ));
    }

    let top = &nodes[0];
    let items = top.as_list().ok_or_else(|| {
        DiagnosticGraph::error(
            "E0101_UNEXPECTED_TOKEN",
            "Expected top-level '(module ...)' list in wire file",
            top.span(),
            Some("Wire files must begin with '(module <hash> ...)'".into()),
        )
    })?;

    if items.is_empty() || items[0].as_atom() != Some("module") {
        let found = items.first().and_then(|x| x.as_atom()).unwrap_or("empty");
        return Err(DiagnosticGraph::error(
            "E0101_UNEXPECTED_TOKEN",
            format!("Expected '(module ...)', found '({found})'"),
            top.span(),
            Some("Wire files must begin with '(module <hash> ...)'".into()),
        ));
    }

    let mut hash = [0u8; 32];
    let decl_start_idx = if items.len() >= 2 && items[1].as_list().is_none() {
        let hash_str = items[1].as_atom().or_else(|| items[1].as_string()).unwrap_or("");
        if let Ok(bytes) = hex::decode(hash_str) {
            if bytes.len() == 32 {
                hash.copy_from_slice(&bytes);
            }
        }
        2
    } else {
        1
    };

    let mut decls = Vec::new();
    let mut mutual_group_idx = 0usize;
    for decl_node in &items[decl_start_idx..] {
        parse_wire_decl_into(decl_node, &mut decls, &mut mutual_group_idx)?;
    }

    if hash == [0u8; 32] {
        let json_bytes = serde_json::to_vec(&decls).unwrap_or_default();
        hash = *blake3::hash(&json_bytes).as_bytes();
    }

    Ok(WireModule { hash, decls })
}

fn parse_wire_decl_into(
    node: &SExpr,
    out: &mut Vec<WireDecl>,
    mutual_group_idx: &mut usize,
) -> Result<(), DiagnosticGraph> {
    if let Some(items) = node.as_list() {
        if items.first().and_then(|x| x.as_atom()) == Some("mutual") {
            let mut members = Vec::new();
            for child in &items[1..] {
                if let Some(c_items) = child.as_list() {
                    if c_items.first().and_then(|x| x.as_atom()) == Some("mutual") {
                        let mut sub_decls = Vec::new();
                        parse_wire_decl_into(child, &mut sub_decls, mutual_group_idx)?;
                        for sd in sub_decls {
                            let is_marker = matches!(
                                &sd,
                                WireDecl::EffectDef { name, .. }
                                    if name.starts_with(crate::isomorphism::debruijn::MUTUAL_GROUP_PREFIX)
                            );
                            if !is_marker {
                                members.push(sd);
                            }
                        }
                        continue;
                    }
                }
                members.push(parse_wire_decl(child)?);
            }
            let ops: Vec<(String, String)> = members
                .iter()
                .map(|wd| {
                    (
                        crate::isomorphism::debruijn::wire_decl_kind(wd).to_string(),
                        wd.name().to_string(),
                    )
                })
                .collect();
            let group_id = *mutual_group_idx;
            *mutual_group_idx += 1;
            out.push(WireDecl::EffectDef {
                name: format!(
                    "{}{group_id}",
                    crate::isomorphism::debruijn::MUTUAL_GROUP_PREFIX
                ),
                ops,
            });
            out.extend(members);
            return Ok(());
        }
    }
    out.push(parse_wire_decl(node)?);
    Ok(())
}

pub fn parse_wire_decl(node: &SExpr) -> Result<WireDecl, DiagnosticGraph> {
    let items = node.as_list().ok_or_else(|| {
        DiagnosticGraph::error(
            "E0101_UNEXPECTED_TOKEN",
            "Expected declaration list '(func ...)', '(type ...)', or '(effect ...)'",
            node.span(),
            None,
        )
    })?;

    if items.is_empty() {
        return Err(DiagnosticGraph::error(
            "E0101_UNEXPECTED_TOKEN",
            "Empty declaration list",
            node.span(),
            None,
        ));
    }

    let head = items[0].as_atom().unwrap_or("");
    match head {
        "func" => {
            let raw_name = items
                .get(1)
                .and_then(|x| x.as_string())
                .unwrap_or("")
                .to_string();
            let mut type_params = Vec::new();
            let mut params = Vec::new();
            let mut param_borrows = Vec::new();
            let mut ret_type = "unit".to_string();
            let mut effects = Vec::new();
            let mut requires = Vec::new();
            let mut ensures = Vec::new();
            let mut body = None;

            for clause in &items[2..] {
                if let Some(c_items) = clause.as_list() {
                    if c_items.is_empty() {
                        continue;
                    }
                    match c_items[0].as_atom() {
                        Some("type_params") => {
                            type_params.extend(collect_sexpr_types(&c_items[1..]));
                        }
                        Some("params") => {
                            params.extend(collect_sexpr_types(&c_items[1..]));
                        }
                        Some("borrows") => {
                            for b in &c_items[1..] {
                                if let Some(s) = b.as_atom().or_else(|| b.as_string()) {
                                    param_borrows.push(s == "true");
                                }
                            }
                        }
                        Some("ret") => {
                            if let Some(r) = collect_sexpr_types(&c_items[1..]).into_iter().next() {
                                ret_type = r;
                            }
                        }
                        Some("effects") => {
                            for eff in &c_items[1..] {
                                if let Some(e) = eff.as_string() {
                                    effects.push(e.to_string());
                                }
                            }
                        }
                        Some("req") | Some("requires") => {
                            if let Some(r_node) = c_items.get(1) {
                                requires.push(parse_expr_from_sexpr(r_node)?);
                            }
                        }
                        Some("ens") | Some("ensures") => {
                            if let Some(e_node) = c_items.get(1) {
                                ensures.push(parse_expr_from_sexpr(e_node)?);
                            }
                        }
                        Some("body") => {
                            if let Some(b_node) = c_items.get(1) {
                                body = Some(parse_expr_from_sexpr(b_node)?);
                            }
                        }
                        _ => {}
                    }
                }
            }

            if param_borrows.is_empty() {
                param_borrows = vec![false; params.len()];
            } else if param_borrows.len() < params.len() {
                param_borrows.resize(params.len(), false);
            }

            let body = body.unwrap_or(WireExpr::ConstUnit);
            let name = if type_params.is_empty() {
                raw_name
            } else {
                super::ast::format_generic_header(&raw_name, &type_params)
            };
            Ok(WireDecl::Func(WireFunc {
                name,
                params,
                param_borrows,
                ret_type,
                effects,
                requires,
                ensures,
                body,
            }))
        }
        "type" => {
            let raw_name = items
                .get(1)
                .and_then(|x| x.as_string())
                .unwrap_or("")
                .to_string();
            let mut type_params = Vec::new();
            let mut fields = Vec::new();

            for clause in &items[2..] {
                if let Some(c_items) = clause.as_list() {
                    match c_items.first().and_then(|x| x.as_atom()) {
                        Some("type_params") => {
                            type_params.extend(collect_sexpr_types(&c_items[1..]));
                        }
                        Some("field") => {
                            let fname = c_items
                                .get(1)
                                .and_then(|x| x.as_string())
                                .unwrap_or("")
                                .to_string();
                            let fty = collect_sexpr_types(c_items.get(2..).unwrap_or(&[]))
                                .into_iter()
                                .next()
                                .unwrap_or_default();
                            fields.push((fname, fty));
                        }
                        _ => {}
                    }
                }
            }

            let name = if type_params.is_empty() {
                raw_name
            } else {
                super::ast::format_generic_header(&raw_name, &type_params)
            };
            Ok(WireDecl::TypeDef { name, fields })
        }
        "effect" => {
            let name = items
                .get(1)
                .and_then(|x| x.as_string())
                .unwrap_or("")
                .to_string();
            let mut ops = Vec::new();

            for clause in &items[2..] {
                if let Some(c_items) = clause.as_list() {
                    if c_items.first().and_then(|x| x.as_atom()) == Some("op") {
                        let op_name = c_items
                            .get(1)
                            .and_then(|x| x.as_string())
                            .unwrap_or("")
                            .to_string();
                        let op_sig = c_items
                            .get(2)
                            .and_then(|x| x.as_string())
                            .unwrap_or("")
                            .to_string();
                        ops.push((op_name, op_sig));
                    }
                }
            }

            Ok(WireDecl::EffectDef { name, ops })
        }
        other => Err(DiagnosticGraph::error(
            "E0101_UNEXPECTED_TOKEN",
            format!("Expected 'func', 'type', or 'effect', found '{other}'"),
            node.span(),
            Some("Wire declarations must be '(func ...)', '(type ...)', or '(effect ...)'".into()),
        )),
    }
}

/// Parses an S-expression string into a WireExpr
pub fn parse_wire_expr(input: &str) -> Result<WireExpr, DiagnosticGraph> {
    let nodes = parse_sexpr_tokens(input)?;
    if nodes.is_empty() {
        return Err(DiagnosticGraph::error(
            "E0100_EMPTY_INPUT",
            "Expected S-expression wire expression, found empty input",
            SourceSpan {
                start_line: 1,
                start_col: 1,
                end_line: 1,
                end_col: 1,
            },
            Some("Provide a valid S-expression expression.".into()),
        ));
    }
    parse_expr_from_sexpr(&nodes[0])
}

pub fn parse_expr_from_sexpr(node: &SExpr) -> Result<WireExpr, DiagnosticGraph> {
    match node {
        SExpr::StringLit(s, _) => Ok(WireExpr::StringLit(s.clone())),
        SExpr::Atom(s, _sp) => {
            if s == "unit" {
                Ok(WireExpr::ConstUnit)
            } else if let Ok(val) = s.parse::<u64>() {
                Ok(WireExpr::ConstU64(val))
            } else if let Ok(val) = s.parse::<i64>() {
                Ok(WireExpr::ConstI64(val))
            } else if s == "true" {
                Ok(WireExpr::ConstBool(true))
            } else if s == "false" {
                Ok(WireExpr::ConstBool(false))
            } else {
                Ok(WireExpr::FreeVar(s.clone()))
            }
        }
        SExpr::List(items, sp) => {
            if items.is_empty() {
                return Ok(WireExpr::ConstUnit);
            }
            let head = items[0]
                .as_atom()
                .or_else(|| items[0].as_string())
                .unwrap_or("");
            let args = &items[1..];

            match head {
                "var" => {
                    if args.len() != 1 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 1 argument for 'var': '(var <idx>)'",
                            sp.clone(),
                            Some("De Bruijn index must be a non-negative integer.".into()),
                        ));
                    }
                    let idx = parse_u32_index_atom(&args[0], "var")?;
                    Ok(WireExpr::Var(idx))
                }
                "free_var" => {
                    let name = args
                        .first()
                        .and_then(|a| a.as_string())
                        .unwrap_or("")
                        .to_string();
                    Ok(WireExpr::FreeVar(name))
                }
                "const_u64" => {
                    if args.len() != 1 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 1 argument for 'const_u64': '(const_u64 <u64>)'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let s = args[0].as_atom().ok_or_else(|| {
                        DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected integer atom for 'const_u64'",
                            args[0].span(),
                            None,
                        )
                    })?;
                    let n = s.parse::<u64>().map_err(|_| {
                        DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            format!("Invalid u64 constant: '{s}'"),
                            args[0].span(),
                            None,
                        )
                    })?;
                    Ok(WireExpr::ConstU64(n))
                }
                "const_i64" => {
                    if args.len() != 1 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 1 argument for 'const_i64': '(const_i64 <i64>)'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let s = args[0].as_atom().ok_or_else(|| {
                        DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected integer atom for 'const_i64'",
                            args[0].span(),
                            None,
                        )
                    })?;
                    let n = s.parse::<i64>().map_err(|_| {
                        DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            format!("Invalid i64 constant: '{s}'"),
                            args[0].span(),
                            None,
                        )
                    })?;
                    Ok(WireExpr::ConstI64(n))
                }
                "const_f64" => {
                    if args.len() != 1 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 1 argument for 'const_f64': '(const_f64 <bits_or_f64>)'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let s = args[0].as_atom().ok_or_else(|| {
                        DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected numeric atom for 'const_f64'",
                            args[0].span(),
                            None,
                        )
                    })?;
                    let bits = if let Ok(u) = s.parse::<u64>() {
                        u
                    } else if let Ok(f) = s.parse::<f64>() {
                        f.to_bits()
                    } else {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            format!("Invalid f64 constant: '{s}'"),
                            args[0].span(),
                            None,
                        ));
                    };
                    Ok(WireExpr::ConstF64(bits))
                }
                "const_bool" => {
                    let s = args.first().and_then(|a| a.as_atom()).unwrap_or("false");
                    Ok(WireExpr::ConstBool(s == "true"))
                }
                "const_unit" => Ok(WireExpr::ConstUnit),
                "string" => {
                    let s = args
                        .first()
                        .and_then(|a| a.as_string())
                        .unwrap_or("")
                        .to_string();
                    Ok(WireExpr::StringLit(s))
                }
                "let" => {
                    if args.len() < 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected '(let <val> <body>)' with two expressions",
                            sp.clone(),
                            None,
                        ));
                    }
                    let val = parse_expr_from_sexpr(&args[0])?;
                    let body = parse_expr_from_sexpr(&args[1])?;
                    Ok(WireExpr::Let(Box::new(val), Box::new(body)))
                }
                "gamma" => {
                    if args.len() < 3 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected '(gamma <cond> <then> <else>)' with three expressions",
                            sp.clone(),
                            None,
                        ));
                    }
                    let cond = parse_expr_from_sexpr(&args[0])?;
                    let then_b = parse_expr_from_sexpr(&args[1])?;
                    let else_b = parse_expr_from_sexpr(&args[2])?;
                    Ok(WireExpr::Gamma(
                        Box::new(cond),
                        Box::new(then_b),
                        Box::new(else_b),
                    ))
                }
                "call" => {
                    let raw_name = args
                        .first()
                        .and_then(|a| a.as_string())
                        .unwrap_or("")
                        .to_string();
                    let mut arg_start = 1usize;
                    let mut type_args = Vec::new();
                    if let Some(ta_list) = args.get(1).and_then(|n| n.as_list()) {
                        if ta_list.first().and_then(|x| x.as_atom()) == Some("type_args") {
                            type_args = collect_sexpr_types(&ta_list[1..]);
                            arg_start = 2;
                        }
                    }
                    let name = if type_args.is_empty() {
                        raw_name
                    } else {
                        super::ast::format_generic_header(&raw_name, &type_args)
                    };
                    let mut call_args = Vec::new();
                    for a in &args[arg_start..] {
                        call_args.push(parse_expr_from_sexpr(a)?);
                    }
                    Ok(WireExpr::Call(name, call_args))
                }
                "add" => {
                    if args.len() < 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 2 arguments for 'add'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let l = parse_expr_from_sexpr(&args[0])?;
                    let r = parse_expr_from_sexpr(&args[1])?;
                    Ok(WireExpr::Add(Box::new(l), Box::new(r)))
                }
                "sub" => {
                    if args.len() < 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 2 arguments for 'sub'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let l = parse_expr_from_sexpr(&args[0])?;
                    let r = parse_expr_from_sexpr(&args[1])?;
                    Ok(WireExpr::Sub(Box::new(l), Box::new(r)))
                }
                "mul" => {
                    if args.len() < 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 2 arguments for 'mul'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let l = parse_expr_from_sexpr(&args[0])?;
                    let r = parse_expr_from_sexpr(&args[1])?;
                    Ok(WireExpr::Mul(Box::new(l), Box::new(r)))
                }
                "le" => {
                    if args.len() < 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 2 arguments for 'le'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let l = parse_expr_from_sexpr(&args[0])?;
                    let r = parse_expr_from_sexpr(&args[1])?;
                    Ok(WireExpr::Le(Box::new(l), Box::new(r)))
                }
                "eq" => {
                    if args.len() < 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 2 arguments for 'eq'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let l = parse_expr_from_sexpr(&args[0])?;
                    let r = parse_expr_from_sexpr(&args[1])?;
                    Ok(WireExpr::Eq(Box::new(l), Box::new(r)))
                }
                "bin" => {
                    if args.len() < 3 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 3 arguments for 'bin': '(bin <op> <lhs> <rhs>)'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let op = args
                        .first()
                        .and_then(|a| a.as_string())
                        .unwrap_or("")
                        .to_string();
                    let l = parse_expr_from_sexpr(&args[1])?;
                    let r = parse_expr_from_sexpr(&args[2])?;
                    Ok(WireExpr::Binary(op, Box::new(l), Box::new(r)))
                }
                "un" => {
                    if args.len() < 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 2 arguments for 'un': '(un <op> <expr>)'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let op = args
                        .first()
                        .and_then(|a| a.as_string())
                        .unwrap_or("")
                        .to_string();
                    let inner = parse_expr_from_sexpr(&args[1])?;
                    Ok(WireExpr::Unary(op, Box::new(inner)))
                }
                "block" => {
                    let mut exprs = Vec::new();
                    for a in args {
                        exprs.push(parse_expr_from_sexpr(a)?);
                    }
                    Ok(WireExpr::Block(exprs))
                }
                "ret" => {
                    if args.is_empty() {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 1 argument for 'ret'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let inner = parse_expr_from_sexpr(&args[0])?;
                    Ok(WireExpr::Ret(Box::new(inner)))
                }
                "field" => {
                    if args.len() < 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 2 arguments for 'field': '(field <fname> <target>)'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let fname = args
                        .first()
                        .and_then(|a| a.as_string())
                        .unwrap_or("")
                        .to_string();
                    let target = parse_expr_from_sexpr(&args[1])?;
                    Ok(WireExpr::FieldAccess(Box::new(target), fname))
                }
                "drop_reuse" => {
                    if args.len() != 1 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 1 argument for 'drop_reuse': '(drop_reuse <idx>)'",
                            sp.clone(),
                            Some("De Bruijn index must be an unsigned u32 integer atom.".into()),
                        ));
                    }
                    let idx = parse_u32_index_atom(&args[0], "drop_reuse")?;
                    Ok(WireExpr::DropReuse(idx))
                }
                "reuse" => {
                    if args.len() < 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected at least 2 arguments for 'reuse': '(reuse <idx> <ctor> ...)'",
                            sp.clone(),
                            Some("Token index must be an unsigned u32 integer atom followed by a constructor name.".into()),
                        ));
                    }
                    let idx = parse_u32_index_atom(&args[0], "reuse")?;
                    let ctor = args[1]
                        .as_string()
                        .filter(|s| !s.is_empty())
                        .ok_or_else(|| {
                            DiagnosticGraph::error(
                                "E0103_INVALID_SYNTAX",
                                "Expected non-empty constructor name for 'reuse'",
                                args[1].span(),
                                None,
                            )
                        })?
                        .to_string();
                    let mut r_args = Vec::new();
                    for a in &args[2..] {
                        r_args.push(parse_expr_from_sexpr(a)?);
                    }
                    Ok(WireExpr::Reuse(idx, ctor, r_args))
                }
                "dialect" => {
                    if args.len() < 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected at least 2 arguments for 'dialect': '(dialect <name> <op> ...)'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let dialect = args
                        .first()
                        .and_then(|a| a.as_string())
                        .unwrap_or("")
                        .to_string();
                    let op = args
                        .get(1)
                        .and_then(|a| a.as_string())
                        .unwrap_or("")
                        .to_string();
                    let (d_args, d_attrs) = parse_dialect_args_and_attrs(&args[2..])?;
                    Ok(WireExpr::DialectOp {
                        dialect,
                        op,
                        args: d_args,
                        attrs: d_attrs,
                    })
                }
                "theta" => {
                    let (d_args, d_attrs) = parse_dialect_args_and_attrs(args)?;
                    Ok(WireExpr::DialectOp {
                        dialect: "core".into(),
                        op: "theta".into(),
                        args: d_args,
                        attrs: d_attrs,
                    })
                }
                "lambda" => {
                    let (d_args, d_attrs) = parse_dialect_args_and_attrs(args)?;
                    Ok(WireExpr::DialectOp {
                        dialect: "core".into(),
                        op: "lambda".into(),
                        args: d_args,
                        attrs: d_attrs,
                    })
                }
                "dup" => {
                    if args.is_empty() || args.len() > 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 1 or 2 arguments for 'dup': '(dup <idx> [<body>])'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let idx = parse_u32_index_atom(&args[0], "dup")?;
                    if args.len() == 1 {
                        Ok(WireExpr::Dup(idx))
                    } else {
                        let body = parse_expr_from_sexpr(&args[1])?;
                        Ok(WireExpr::Block(vec![WireExpr::Dup(idx), body]))
                    }
                }
                "drop" => {
                    if args.is_empty() || args.len() > 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 1 or 2 arguments for 'drop': '(drop <idx> [<body>])'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let idx = parse_u32_index_atom(&args[0], "drop")?;
                    if args.len() == 1 {
                        Ok(WireExpr::Drop(idx))
                    } else {
                        let body = parse_expr_from_sexpr(&args[1])?;
                        Ok(WireExpr::Block(vec![WireExpr::Drop(idx), body]))
                    }
                }
                "reg" | "region_scope" => {
                    if args.len() < 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 2 arguments for 'reg': '(reg <region> <body>)'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let region = args[0]
                        .as_string()
                        .or_else(|| args[0].as_atom())
                        .unwrap_or("")
                        .to_string();
                    let body = parse_expr_from_sexpr(&args[1])?;
                    Ok(WireExpr::RegionScope(region, Box::new(body)))
                }
                "alloc_reg" | "reg_alloc" | "reg-alloc" => {
                    if args.len() < 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected at least 2 arguments for 'alloc_reg': '(alloc_reg <region> <ctor> <args>...)'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let region = args[0]
                        .as_string()
                        .or_else(|| args[0].as_atom())
                        .unwrap_or("")
                        .to_string();
                    let ctor = args[1]
                        .as_string()
                        .or_else(|| args[1].as_atom())
                        .unwrap_or("")
                        .to_string();
                    let mut r_args = Vec::new();
                    for a in &args[2..] {
                        r_args.push(parse_expr_from_sexpr(a)?);
                    }
                    Ok(WireExpr::RegionAlloc(region, ctor, r_args))
                }
                "let_mut" | "let-mut" | "mut" => {
                    if args.len() < 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 2 arguments for 'let_mut': '(let_mut <val> <body>)'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let val = parse_expr_from_sexpr(&args[0])?;
                    let body = parse_expr_from_sexpr(&args[1])?;
                    Ok(WireExpr::LetMut(Box::new(val), Box::new(body)))
                }
                "assign_mut" | "assign-mut" => {
                    if args.len() != 3 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 3 arguments for 'assign_mut': '(assign_mut <idx> <val> <body>)'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let idx = parse_u32_index_atom(&args[0], "assign_mut")?;
                    let val = parse_expr_from_sexpr(&args[1])?;
                    let body = parse_expr_from_sexpr(&args[2])?;
                    Ok(WireExpr::AssignMut(idx, Box::new(val), Box::new(body)))
                }
                "req" => {
                    if args.len() < 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 2 arguments for 'req'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let cond = parse_expr_from_sexpr(&args[0])?;
                    let body = parse_expr_from_sexpr(&args[1])?;
                    Ok(WireExpr::DialectOp {
                        dialect: "core".into(),
                        op: "req".into(),
                        args: vec![cond, body],
                        attrs: vec![],
                    })
                }
                "ens" => {
                    if args.len() < 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 2 arguments for 'ens'",
                            sp.clone(),
                            None,
                        ));
                    }
                    let cond = parse_expr_from_sexpr(&args[0])?;
                    let body = parse_expr_from_sexpr(&args[1])?;
                    Ok(WireExpr::DialectOp {
                        dialect: "core".into(),
                        op: "ens".into(),
                        args: vec![cond, body],
                        attrs: vec![],
                    })
                }
                "+" | "-" | "*" | "/" | "%" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "^"
                | "&" | "|" | "&&" | "||" => {
                    if args.len() < 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            format!("Expected 2 arguments for operator '{head}'"),
                            sp.clone(),
                            None,
                        ));
                    }
                    let l = parse_expr_from_sexpr(&args[0])?;
                    let r = parse_expr_from_sexpr(&args[1])?;
                    match head {
                        "+" => Ok(WireExpr::Add(Box::new(l), Box::new(r))),
                        "-" => Ok(WireExpr::Sub(Box::new(l), Box::new(r))),
                        "*" => Ok(WireExpr::Mul(Box::new(l), Box::new(r))),
                        "<=" => Ok(WireExpr::Le(Box::new(l), Box::new(r))),
                        "==" => Ok(WireExpr::Eq(Box::new(l), Box::new(r))),
                        other => Ok(WireExpr::Binary(other.into(), Box::new(l), Box::new(r))),
                    }
                }
                "and" | "or" => {
                    if args.is_empty() {
                        return Ok(WireExpr::ConstBool(head == "and"));
                    }
                    let op_sym = if head == "and" { "&&" } else { "||" };
                    let mut acc = parse_expr_from_sexpr(&args[0])?;
                    for next_arg in &args[1..] {
                        let rhs = parse_expr_from_sexpr(next_arg)?;
                        acc = WireExpr::Binary(op_sym.into(), Box::new(acc), Box::new(rhs));
                    }
                    Ok(acc)
                }
                "!" | "not" => {
                    if args.is_empty() {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            format!("Expected 1 argument for '{head}'"),
                            sp.clone(),
                            None,
                        ));
                    }
                    let inner = parse_expr_from_sexpr(&args[0])?;
                    Ok(WireExpr::Unary("!".into(), Box::new(inner)))
                }
                unknown => Err(DiagnosticGraph::error(
                    "E0106_UNKNOWN_OPERATOR",
                    format!("Unknown S-expression wire operator: '{unknown}'"),
                    sp.clone(),
                    Some("Supported operators include: var, let, gamma, call, add, sub, mul, le, eq, bin, un, field, reuse, dialect, theta, lambda, dup, drop.".into()),
                )),
            }
        }
    }
}

type DialectArgsAndAttrs = (Vec<WireExpr>, Vec<(String, String)>);

fn parse_u32_index_atom(node: &SExpr, op_name: &str) -> Result<u32, DiagnosticGraph> {
    let sp = node.span();
    let idx_str = node.as_atom().ok_or_else(|| {
        DiagnosticGraph::error(
            "E0103_INVALID_SYNTAX",
            format!("Expected non-negative integer index atom for '{op_name}'"),
            sp.clone(),
            Some("De Bruijn index must be an unsigned u32 integer atom.".into()),
        )
    })?;
    if idx_str.is_empty() || !idx_str.bytes().all(|b| b.is_ascii_digit()) {
        return Err(DiagnosticGraph::error(
            "E0103_INVALID_SYNTAX",
            format!("Invalid index for '{op_name}': '{idx_str}'"),
            sp,
            Some("De Bruijn index must be an unsigned u32 integer atom.".into()),
        ));
    }
    idx_str.parse::<u32>().map_err(|_| {
        DiagnosticGraph::error(
            "E0103_INVALID_SYNTAX",
            format!("Index out of u32 range for '{op_name}': '{idx_str}'"),
            sp,
            Some("De Bruijn index must fit in u32.".into()),
        )
    })
}

fn parse_dialect_args_and_attrs(
    raw_args: &[SExpr],
) -> Result<DialectArgsAndAttrs, DiagnosticGraph> {
    let mut d_args = Vec::new();
    let mut d_attrs = Vec::new();
    for a in raw_args {
        if let Some(attr_items) = a.as_list() {
            if attr_items.first().and_then(|x| x.as_atom()) == Some("attrs") {
                for kv in &attr_items[1..] {
                    let kv_items = kv.as_list().ok_or_else(|| {
                        DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected '(key value)' pair inside '(attrs ...)'",
                            kv.span(),
                            None,
                        )
                    })?;
                    if kv_items.len() != 2 {
                        return Err(DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected 2-element '(key value)' pair inside '(attrs ...)'",
                            kv.span(),
                            None,
                        ));
                    }
                    let k = kv_items[0].as_string().ok_or_else(|| {
                        DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected string key inside '(attrs ...)'",
                            kv_items[0].span(),
                            None,
                        )
                    })?;
                    let v = kv_items[1].as_string().ok_or_else(|| {
                        DiagnosticGraph::error(
                            "E0103_INVALID_SYNTAX",
                            "Expected string value inside '(attrs ...)'",
                            kv_items[1].span(),
                            None,
                        )
                    })?;
                    d_attrs.push((k.to_string(), v.to_string()));
                }
                continue;
            }
        }
        d_args.push(parse_expr_from_sexpr(a)?);
    }
    Ok((d_args, d_attrs))
}

pub use parse_wire_module as parse_wire_sexpr;
