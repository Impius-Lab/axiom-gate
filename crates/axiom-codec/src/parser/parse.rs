#![forbid(unsafe_code)]

use super::surface::{
    SurfaceDecl, SurfaceExpr, SurfaceFunc, SurfaceMatchArm, SurfaceModule, SurfaceParam,
    SurfacePattern, SurfaceVariant,
};
use crate::diagnostic::{DiagnosticGraph, SourceSpan};
use crate::lexer::token::{Token, TokenKind};
use std::collections::HashSet;

pub const DEFAULT_MAX_RECURSION_DEPTH: usize = 256;

fn prescan_zero_field_enum_variants(tokens: &[Token]) -> HashSet<String> {
    let mut out = HashSet::new();
    let len = tokens.len();
    let mut i = 0usize;
    while i < len {
        if tokens[i].kind == TokenKind::KwUse {
            if let Some(Token {
                kind: TokenKind::Ident(ref m),
                ..
            }) = tokens.get(i + 1)
            {
                if m == "std_generic" {
                    out.insert("None".to_string());
                }
            }
        }
        if i + 2 < len && tokens[i].kind == TokenKind::KwType {
            if let TokenKind::Ident(_) = &tokens[i + 1].kind {
                let mut eq_pos = i + 2;
                if eq_pos < len && tokens[eq_pos].kind == TokenKind::Lt {
                    let mut adepth = 1usize;
                    eq_pos += 1;
                    while eq_pos < len && adepth > 0 {
                        match tokens[eq_pos].kind {
                            TokenKind::Lt => adepth += 1,
                            TokenKind::Gt => adepth -= 1,
                            _ => {}
                        }
                        eq_pos += 1;
                    }
                }
                if eq_pos < len && tokens[eq_pos].kind == TokenKind::Assign {
                    let mut j = eq_pos + 1;
                    if j < len && tokens[j].kind != TokenKind::LBrace {
                        if tokens[j].kind == TokenKind::Pipe {
                            j += 1;
                        }
                        while j < len {
                            let TokenKind::Ident(ref v_name) = tokens[j].kind else {
                                break;
                            };
                            j += 1;
                            if j < len && tokens[j].kind == TokenKind::LBrace {
                                if j + 1 < len && tokens[j + 1].kind == TokenKind::RBrace {
                                    out.insert(v_name.clone());
                                    j += 2;
                                } else {
                                    let mut depth = 1usize;
                                    j += 1;
                                    while j < len && depth > 0 {
                                        match tokens[j].kind {
                                            TokenKind::LBrace => depth += 1,
                                            TokenKind::RBrace => depth -= 1,
                                            _ => {}
                                        }
                                        j += 1;
                                    }
                                }
                            } else {
                                out.insert(v_name.clone());
                            }
                            if j < len && tokens[j].kind == TokenKind::Pipe {
                                j += 1;
                            } else {
                                break;
                            }
                        }
                        i = j;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
    out
}

fn is_valid_variant_name(v_name: &str) -> bool {
    if v_name.starts_with("__") || v_name.ends_with("__") || v_name.contains("__variant__") {
        return false;
    }
    if let Some((prefix, inst_rest)) = v_name.split_once("__inst__") {
        return !prefix.is_empty()
            && !prefix.contains("__")
            && !inst_rest.is_empty()
            && !inst_rest.contains("___");
    }
    !v_name.contains("__")
}

fn propagate_let_type_args(ty: &str, expr: &mut SurfaceExpr) {
    let (base, targs) = crate::wire::ast::split_generic_header(crate::v70::strip_mut_and_region(ty));
    if targs.is_empty() {
        return;
    }
    match expr {
        SurfaceExpr::RecordConstruct { type_args, .. } if type_args.is_empty() => {
            *type_args = targs;
        }
        SurfaceExpr::Call {
            func, type_args, ..
        } if base == "Vec" && func == "vec_new" && type_args.is_empty() => {
            *type_args = targs;
        }
        SurfaceExpr::If {
            then_branch,
            else_branch,
            ..
        } => {
            propagate_let_type_args(ty, then_branch);
            propagate_let_type_args(ty, else_branch);
        }
        _ => {}
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ExplicitTypeArgsTarget {
    Call,
    Record,
    ZeroFieldVariant,
}

pub struct Parser {
    tokens: Vec<Token>,
    cursor: usize,
    recursion_depth: usize,
    max_recursion_depth: usize,
    in_contract: bool,
    in_match_scrutinee: bool,
    known_zero_field_variants: HashSet<String>,
    local_binders: Vec<String>,
}

impl Parser {
    pub fn new(tokens: Vec<Token>) -> Self {
        Self::with_max_depth(tokens, DEFAULT_MAX_RECURSION_DEPTH)
    }

    pub fn with_max_depth(tokens: Vec<Token>, max_recursion_depth: usize) -> Self {
        let known_zero_field_variants = prescan_zero_field_enum_variants(&tokens);
        Self {
            tokens,
            cursor: 0,
            recursion_depth: 0,
            max_recursion_depth,
            in_contract: false,
            in_match_scrutinee: false,
            known_zero_field_variants,
            local_binders: Vec::new(),
        }
    }

    fn inc_depth(&mut self) -> Result<(), DiagnosticGraph> {
        if self.recursion_depth >= self.max_recursion_depth {
            let span = self.peek().span.clone();
            return Err(DiagnosticGraph::error(
                "E0103_RECURSION_LIMIT_EXCEEDED",
                format!(
                    "Recursion limit of {} exceeded during parsing",
                    self.max_recursion_depth
                ),
                span,
                Some("Simplify expression nesting or reduce parenthesized/block depth.".into()),
            ));
        }
        self.recursion_depth += 1;
        Ok(())
    }

    fn dec_depth(&mut self) {
        if self.recursion_depth > 0 {
            self.recursion_depth -= 1;
        }
    }

    pub fn parse_module(&mut self) -> Result<SurfaceModule, DiagnosticGraph> {
        // Optional "mod <name>" header
        let mod_name = if self.match_token(&TokenKind::KwMod) {
            self.expect_ident("module name after 'mod'")?
        } else {
            "main".into()
        };

        let mut decls = Vec::new();
        while !self.is_at_end() && !self.check(&TokenKind::KwEnd) {
            decls.push(self.parse_declaration()?);
        }
        self.match_token(&TokenKind::KwEnd);

        Ok(SurfaceModule {
            name: mod_name,
            decls,
        })
    }

    fn parse_declaration(&mut self) -> Result<SurfaceDecl, DiagnosticGraph> {
        if self.match_token(&TokenKind::KwUse) {
            let module = self.expect_ident("module name after 'use'")?;
            self.match_token(&TokenKind::Semicolon);
            Ok(SurfaceDecl::Use { module })
        } else if self.match_token(&TokenKind::KwFn) {
            let func = self.parse_function()?;
            Ok(SurfaceDecl::Func(func))
        } else if self.match_token(&TokenKind::KwType) {
            let name = self.expect_ident("type name after 'type'")?;
            let type_params = self.parse_optional_type_params()?;
            self.expect(&TokenKind::Assign, "'=' after type name")?;
            if self.match_token(&TokenKind::LBrace) {
                let mut fields = Vec::new();
                while !self.check(&TokenKind::RBrace) && !self.is_at_end() {
                    let f_name = self.expect_ident("field name in record type")?;
                    self.expect(&TokenKind::Colon, "':' after field name")?;
                    let f_ty = self.parse_type_signature()?;
                    fields.push((f_name, f_ty));
                    if !self.check(&TokenKind::RBrace) {
                        self.match_token(&TokenKind::Comma);
                    }
                }
                self.expect(&TokenKind::RBrace, "'}' closing record type body")?;
                Ok(SurfaceDecl::TypeDef {
                    name,
                    type_params,
                    fields,
                })
            } else {
                self.match_token(&TokenKind::Pipe);
                let mut variants = Vec::new();
                let mut seen_vnames = HashSet::new();
                loop {
                    let v_span = self.peek().span.clone();
                    let v_name = self.expect_ident("variant name in sum type definition")?;
                    if !is_valid_variant_name(&v_name) {
                        return Err(DiagnosticGraph::error(
                            "E0101_UNEXPECTED_TOKEN",
                            format!("Variant name '{v_name}' cannot contain reserved '__' separator"),
                            v_span,
                            Some("Use single underscores or PascalCase for variant names.".into()),
                        ));
                    }
                    if !seen_vnames.insert(v_name.clone()) {
                        return Err(DiagnosticGraph::error(
                            "E0101_UNEXPECTED_TOKEN",
                            format!("Duplicate variant '{v_name}' in sum type '{name}'"),
                            v_span,
                            Some("Ensure each variant in an enum has a distinct name.".into()),
                        ));
                    }
                    let mut v_fields = Vec::new();
                    if self.match_token(&TokenKind::LBrace) {
                        let mut seen_fnames = HashSet::new();
                        while !self.check(&TokenKind::RBrace) && !self.is_at_end() {
                            let f_span = self.peek().span.clone();
                            let f_name = self.expect_ident("field name in variant payload")?;
                            if !seen_fnames.insert(f_name.clone()) {
                                return Err(DiagnosticGraph::error(
                                    "E0101_UNEXPECTED_TOKEN",
                                    format!(
                                        "Duplicate field '{f_name}' in variant '{v_name}' of sum type '{name}'"
                                    ),
                                    f_span,
                                    None,
                                ));
                            }
                            self.expect(&TokenKind::Colon, "':' after variant field name")?;
                            let f_ty = self.parse_type_signature()?;
                            v_fields.push((f_name, f_ty));
                            if !self.check(&TokenKind::RBrace) {
                                self.match_token(&TokenKind::Comma);
                            }
                        }
                        self.expect(&TokenKind::RBrace, "'}' closing variant payload")?;
                    }
                    if v_fields.is_empty() {
                        self.known_zero_field_variants.insert(v_name.clone());
                    }
                    variants.push(SurfaceVariant {
                        name: v_name,
                        fields: v_fields,
                    });
                    if !self.match_token(&TokenKind::Pipe) {
                        break;
                    }
                }
                Ok(SurfaceDecl::EnumDef {
                    name,
                    type_params,
                    variants,
                })
            }
        } else if self.match_token(&TokenKind::KwEff) {
            let name = self.expect_ident("effect name after 'eff'")?;
            self.expect(&TokenKind::Assign, "'=' after effect name")?;
            self.expect(&TokenKind::LBrace, "'{' starting effect body")?;

            let mut ops = Vec::new();
            while !self.check(&TokenKind::RBrace) && !self.is_at_end() {
                let op_name = self.expect_ident("operation name in effect definition")?;
                self.expect(&TokenKind::Colon, "':' after effect operation name")?;
                let op_sig = self.parse_effect_op_signature()?;
                ops.push((op_name, op_sig));
                if !self.check(&TokenKind::RBrace) {
                    self.match_token(&TokenKind::Comma);
                }
            }
            self.expect(&TokenKind::RBrace, "'}' closing effect body")?;
            Ok(SurfaceDecl::EffectDef { name, ops })
        } else if self.match_token(&TokenKind::KwMutual) {
            self.expect(&TokenKind::LBrace, "'{' starting mutual block")?;
            self.inc_depth()?;
            let mut inner = Vec::new();
            while !self.check(&TokenKind::RBrace) && !self.is_at_end() {
                let decl = match self.parse_declaration() {
                    Ok(d) => d,
                    Err(e) => {
                        self.dec_depth();
                        return Err(e);
                    }
                };
                inner.push(decl);
            }
            self.dec_depth();
            self.expect(&TokenKind::RBrace, "'}' closing mutual block")?;
            Ok(SurfaceDecl::MutualBlock(inner))
        } else {
            let tok = self.peek();
            Err(DiagnosticGraph::error(
                "E0101_UNEXPECTED_TOKEN",
                format!("Expected declaration (use, fn, type, eff, mutual), found '{:?}'", tok.kind),
                tok.span.clone(),
                Some("Define an import 'use', function 'fn', type 'type', effect 'eff', or mutual block 'mutual'.".into()),
            ))
        }
    }

    fn parse_effect_op_signature(&mut self) -> Result<String, DiagnosticGraph> {
        let start_span = self.peek().span.clone();
        let mut out = String::new();
        let mut paren_depth = 0usize;
        let mut bracket_depth = 0usize;
        let mut angle_depth = 0usize;

        while !self.is_at_end() {
            if paren_depth == 0
                && bracket_depth == 0
                && angle_depth == 0
                && (self.check(&TokenKind::Comma) || self.check(&TokenKind::RBrace))
            {
                break;
            }

            let tok = self.advance();
            match tok.kind {
                TokenKind::KwFn => out.push_str("fn"),
                TokenKind::KwPure => out.push_str("pure"),
                TokenKind::KwMut => out.push_str("mut "),
                TokenKind::LParen => {
                    paren_depth += 1;
                    out.push('(');
                }
                TokenKind::RParen => {
                    if paren_depth == 0 {
                        return Err(DiagnosticGraph::error(
                            "E0101_UNEXPECTED_TOKEN",
                            "Unmatched ')' in effect operation signature",
                            tok.span,
                            None,
                        ));
                    }
                    paren_depth -= 1;
                    out.push(')');
                }
                TokenKind::LBracket => {
                    bracket_depth += 1;
                    out.push('[');
                }
                TokenKind::RBracket => {
                    if bracket_depth == 0 {
                        return Err(DiagnosticGraph::error(
                            "E0101_UNEXPECTED_TOKEN",
                            "Unmatched ']' in effect operation signature",
                            tok.span,
                            None,
                        ));
                    }
                    bracket_depth -= 1;
                    out.push(']');
                }
                TokenKind::Lt => {
                    angle_depth += 1;
                    out.push('<');
                }
                TokenKind::Gt => {
                    if angle_depth == 0 {
                        return Err(DiagnosticGraph::error(
                            "E0101_UNEXPECTED_TOKEN",
                            "Unmatched '>' in effect operation signature",
                            tok.span,
                            None,
                        ));
                    }
                    angle_depth -= 1;
                    out.push('>');
                }
                TokenKind::Comma => out.push_str(", "),
                TokenKind::Semicolon => out.push_str("; "),
                TokenKind::Colon => out.push_str(": "),
                TokenKind::Dot => out.push('.'),
                TokenKind::Arrow => out.push_str(" -> "),
                TokenKind::At => out.push_str(" @ "),
                TokenKind::Amp => out.push('&'),
                TokenKind::TyU8 => out.push_str("u8"),
                TokenKind::TyU16 => out.push_str("u16"),
                TokenKind::TyU32 => out.push_str("u32"),
                TokenKind::TyU64 => out.push_str("u64"),
                TokenKind::TyI8 => out.push_str("i8"),
                TokenKind::TyI16 => out.push_str("i16"),
                TokenKind::TyI32 => out.push_str("i32"),
                TokenKind::TyI64 => out.push_str("i64"),
                TokenKind::TyF32 => out.push_str("f32"),
                TokenKind::TyF64 => out.push_str("f64"),
                TokenKind::TyBool => out.push_str("bool"),
                TokenKind::TyUnit => out.push_str("unit"),
                TokenKind::Ident(id) => out.push_str(&id),
                TokenKind::Int(n) => out.push_str(&n.to_string()),
                TokenKind::StringLit(s) => {
                    out.push('"');
                    out.push_str(&crate::cnf_format::formatter::escape_surface_str(&s));
                    out.push('"');
                }
                other => {
                    return Err(DiagnosticGraph::error(
                        "E0101_UNEXPECTED_TOKEN",
                        format!("Unexpected token '{other:?}' in effect operation signature"),
                        tok.span,
                        None,
                    ));
                }
            }
        }

        if paren_depth != 0 || bracket_depth != 0 || angle_depth != 0 {
            return Err(DiagnosticGraph::error(
                "E0101_UNEXPECTED_TOKEN",
                "Unclosed delimiter in effect operation signature",
                self.peek().span.clone(),
                None,
            ));
        }

        let trimmed = out.trim().to_string();
        if trimmed.is_empty() {
            return Err(DiagnosticGraph::error(
                "E0101_UNEXPECTED_TOKEN",
                "Expected type or signature after ':' in effect operation",
                start_span,
                None,
            ));
        }
        Ok(trimmed)
    }

    fn parse_function(&mut self) -> Result<SurfaceFunc, DiagnosticGraph> {
        let prev_binders = self.local_binders.len();
        let res = self.parse_function_inner();
        self.local_binders.truncate(prev_binders);
        res
    }

    fn parse_optional_type_params(&mut self) -> Result<Vec<String>, DiagnosticGraph> {
        if !self.match_token(&TokenKind::Lt) {
            return Ok(Vec::new());
        }
        if self.check(&TokenKind::Gt) {
            let sp = self.peek().span.clone();
            return Err(DiagnosticGraph::error(
                "E0101_UNEXPECTED_TOKEN",
                "Empty type parameter list '<>' is not allowed",
                sp,
                Some("Provide at least one type parameter name, e.g. '<T>'.".into()),
            ));
        }
        let mut params = Vec::new();
        let mut seen = HashSet::new();
        loop {
            let tp_span = self.peek().span.clone();
            let tp = self.expect_ident("type parameter name in '<...>'")?;
            if !seen.insert(tp.clone()) {
                return Err(DiagnosticGraph::error(
                    "E0101_UNEXPECTED_TOKEN",
                    format!("Duplicate type parameter '{tp}'"),
                    tp_span,
                    Some("Each type parameter in '<...>' must have a distinct name.".into()),
                ));
            }
            params.push(tp);
            if !self.match_token(&TokenKind::Comma) {
                break;
            }
            if self.check(&TokenKind::Gt) {
                break;
            }
        }
        self.expect(&TokenKind::Gt, "'>' closing type parameter list")?;
        Ok(params)
    }

    fn parse_function_inner(&mut self) -> Result<SurfaceFunc, DiagnosticGraph> {
        let name = self.expect_ident("function name after 'fn'")?;
        let type_params = self.parse_optional_type_params()?;
        self.expect(&TokenKind::LParen, "'(' starting parameter list")?;

        let mut params = Vec::new();
        while !self.check(&TokenKind::RParen) && !self.is_at_end() {
            let borrow_span = self.peek().span.clone();
            let leading_borrow = self.match_token(&TokenKind::Amp)
                || (self.match_token(&TokenKind::At) && {
                    if let TokenKind::Ident(ref id) = self.peek().kind {
                        if id == "borrow" {
                            self.advance();
                            true
                        } else {
                            false
                        }
                    } else {
                        false
                    }
                });
            let p_name = self.expect_ident("parameter name")?;
            self.expect(&TokenKind::Colon, "':' after parameter name")?;
            let p_ty = self.parse_type_signature()?;
            if leading_borrow && (p_ty.starts_with("&mut [") || p_ty.starts_with("mut ")) {
                return Err(DiagnosticGraph::error(
                    "E0101_UNEXPECTED_TOKEN",
                    format!("Cannot combine '&' borrow prefix with mutable type '{p_ty}'"),
                    borrow_span,
                    Some("Remove leading '&' before mutable parameter.".into()),
                ));
            }
            let is_borrow = if p_ty.starts_with("&mut [") || p_ty.starts_with("mut ") {
                false
            } else if p_ty.starts_with("&[") {
                true
            } else {
                leading_borrow
            };
            self.local_binders.push(p_name.clone());
            params.push(SurfaceParam {
                name: p_name,
                ty: p_ty,
                is_borrow,
            });
            if !self.check(&TokenKind::RParen) {
                self.match_token(&TokenKind::Comma);
            }
        }
        self.expect(&TokenKind::RParen, "')' closing parameter list")?;

        let ret_type = if self.match_token(&TokenKind::Arrow) || self.match_token(&TokenKind::Colon) {
            self.parse_type_signature()?
        } else {
            "unit".into()
        };

        let mut effects = Vec::new();
        if self.match_token(&TokenKind::KwWith) {
            self.expect(&TokenKind::LBracket, "'[' starting effect list after 'with'")?;
            while !self.check(&TokenKind::RBracket) && !self.is_at_end() {
                let mut eff = if self.match_token(&TokenKind::KwPure) {
                    "pure".into()
                } else {
                    self.expect_ident("effect name")?
                };
                while self.match_token(&TokenKind::Dot) {
                    let seg = self.expect_ident("effect sub-label after '.'")?;
                    eff.push('.');
                    eff.push_str(&seg);
                }
                if self.match_token(&TokenKind::Lt) {
                    let param = self.expect_ident("effect parameter inside '<...>'")?;
                    self.expect(&TokenKind::Gt, "'>' closing effect parameter")?;
                    eff.push('<');
                    eff.push_str(&param);
                    eff.push('>');
                }
                effects.push(eff);
                if !self.check(&TokenKind::RBracket) {
                    self.match_token(&TokenKind::Comma);
                }
            }
            self.expect(&TokenKind::RBracket, "']' closing effect list")?;
        }

        let mut requires = Vec::new();
        while self.match_token(&TokenKind::KwReq) {
            self.in_contract = true;
            let expr = self.parse_expression(0);
            self.in_contract = false;
            requires.push(expr?);
        }

        let mut ensures = Vec::new();
        while self.match_token(&TokenKind::KwEns) {
            self.in_contract = true;
            let expr = self.parse_expression(0);
            self.in_contract = false;
            ensures.push(expr?);
        }

        let body = if self.match_token(&TokenKind::Assign) {
            self.parse_expression(0)?
        } else {
            self.parse_block()?
        };

        Ok(SurfaceFunc {
            name,
            type_params,
            params,
            ret_type,
            effects,
            requires,
            ensures,
            body,
        })
    }

    fn parse_type_signature(&mut self) -> Result<String, DiagnosticGraph> {
        self.inc_depth()?;
        let res = self.parse_type_signature_inner();
        self.dec_depth();
        res
    }

    fn parse_type_signature_inner(&mut self) -> Result<String, DiagnosticGraph> {
        if self.match_token(&TokenKind::KwMut) {
            let inner_span = self.peek().span.clone();
            let inner = self.parse_type_signature()?;
            if inner == "unit" || inner.starts_with("mut ") || inner.starts_with('&') {
                return Err(DiagnosticGraph::error(
                    "E0101_UNEXPECTED_TOKEN",
                    format!("Invalid mutable type qualifier 'mut {inner}'"),
                    inner_span,
                    Some("Use 'mut Vec<T>' or 'mut TypeName' (or '&mut [T]' for mutable slices).".into()),
                ));
            }
            return Ok(format!("mut {inner}"));
        }

        if self.match_token(&TokenKind::Amp) {
            let is_mut = self.match_token(&TokenKind::KwMut);
            self.expect(&TokenKind::LBracket, "'[' starting slice type")?;
            let elem_span = self.peek().span.clone();
            let elem = self.parse_type_signature()?;
            if elem == "unit" || elem.starts_with('&') {
                return Err(DiagnosticGraph::error(
                    "E0101_UNEXPECTED_TOKEN",
                    format!("Invalid slice element type '{elem}'"),
                    elem_span,
                    Some("Specify a valid element type (u8..u64, i8..i64, f32, f64, bool, or nominal/generic type).".into()),
                ));
            }
            self.expect(&TokenKind::RBracket, "']' closing slice type")?;
            return if is_mut {
                Ok(format!("&mut [{elem}]"))
            } else {
                Ok(format!("&[{elem}]"))
            };
        }

        if self.match_token(&TokenKind::LBracket) {
            let elem = self.parse_type_signature()?;
            self.expect(&TokenKind::Semicolon, "';' in array type")?;
            let mut size_str = String::new();
            while !self.check(&TokenKind::RBracket) && !self.is_at_end() {
                let t = self.advance();
                match t.kind {
                    TokenKind::Int(n) => size_str.push_str(&n.to_string()),
                    TokenKind::Ident(ref id) => size_str.push_str(id),
                    TokenKind::Comma => size_str.push_str(", "),
                    _ => size_str.push_str(&format!("{:?}", t.kind)),
                }
            }
            self.expect(&TokenKind::RBracket, "']' closing array type")?;
            return Ok(format!("[{}; {}]", elem, size_str.trim()));
        }

        let tok = self.advance();
        let mut s: String = match tok.kind {
            TokenKind::TyU8 => "u8".into(),
            TokenKind::TyU16 => "u16".into(),
            TokenKind::TyU32 => "u32".into(),
            TokenKind::TyU64 => "u64".into(),
            TokenKind::TyI8 => "i8".into(),
            TokenKind::TyI16 => "i16".into(),
            TokenKind::TyI32 => "i32".into(),
            TokenKind::TyI64 => "i64".into(),
            TokenKind::TyF32 => "f32".into(),
            TokenKind::TyF64 => "f64".into(),
            TokenKind::TyBool => "bool".into(),
            TokenKind::TyUnit => "unit".into(),
            TokenKind::Ident(ref id) => {
                let mut base = id.clone();
                if self.match_token(&TokenKind::Lt) {
                    if self.check(&TokenKind::Gt) {
                        let sp = self.peek().span.clone();
                        return Err(DiagnosticGraph::error(
                            "E0101_UNEXPECTED_TOKEN",
                            format!("Empty type argument list '<>' on type '{base}'"),
                            sp,
                            Some("Provide at least one type argument inside '<...>'.".into()),
                        ));
                    }
                    if base == "Cap" {
                        let cap_tok = self.advance();
                        let label = match cap_tok.kind {
                            TokenKind::StringLit(s) => {
                                if !crate::v70::is_valid_cap_label(&s) {
                                    return Err(DiagnosticGraph::error(
                                        "E0101_UNEXPECTED_TOKEN",
                                        format!("Invalid capability label '\"{s}\"' in Cap<\"...\">"),
                                        cap_tok.span,
                                        Some(
                                            "Use a canonical capability label such as Cap<\"fs.read\">, Cap<\"fs.write\">, Cap<\"net.http\">, Cap<\"io\">, or Cap<\"clock\">.".into(),
                                        ),
                                    ));
                                }
                                s
                            }
                            other => {
                                return Err(DiagnosticGraph::error(
                                    "E0101_UNEXPECTED_TOKEN",
                                    format!(
                                        "Expected quoted capability label inside Cap<\"...\">, found '{other:?}'"
                                    ),
                                    cap_tok.span,
                                    Some(
                                        "Write capability tokens as Cap<\"fs.read\">, Cap<\"fs.write\">, Cap<\"net.http\">, Cap<\"io\">, or Cap<\"clock\">.".into(),
                                    ),
                                ));
                            }
                        };
                        self.expect(&TokenKind::Gt, "'>' closing Cap<\"...\"> type")?;
                        base = format!("Cap<\"{}\">", crate::cnf_format::formatter::escape_surface_str(&label));
                    } else {
                        let mut args = Vec::new();
                        loop {
                            args.push(self.parse_type_signature()?);
                            if !self.match_token(&TokenKind::Comma) {
                                break;
                            }
                            if self.check(&TokenKind::Gt) {
                                break;
                            }
                        }
                        self.expect(&TokenKind::Gt, "'>' closing generic type arguments")?;
                        base = format!("{base}<{}>", args.join(", "));
                    }
                }
                base
            }
            _ => {
                return Err(DiagnosticGraph::error(
                    "E0101_UNEXPECTED_TOKEN",
                    format!("Expected type name, found '{:?}'", tok.kind),
                    tok.span,
                    Some("Specify a primitive type (u64, i64, etc.) or user-defined type.".into()),
                ))
            }
        };

        if self.match_token(&TokenKind::At) {
            let region = self.expect_ident("region name after '@'")?;
            s = format!("{s} @ {region}");
        }

        Ok(s)
    }

    fn is_record_lbrace_at(&self, lbrace_idx: usize) -> bool {
        if self.tokens.get(lbrace_idx).map(|t| &t.kind) != Some(&TokenKind::LBrace) {
            return false;
        }
        match self.tokens.get(lbrace_idx + 1).map(|t| &t.kind) {
            Some(TokenKind::RBrace) => {
                !self.in_match_scrutinee
                    || self.tokens.get(lbrace_idx + 2).map(|t| &t.kind) == Some(&TokenKind::LBrace)
            }
            Some(TokenKind::Ident(_)) => {
                self.tokens.get(lbrace_idx + 2).map(|t| &t.kind) == Some(&TokenKind::Colon)
            }
            _ => false,
        }
    }

    fn try_parse_explicit_type_args(
        &mut self,
        ident: &str,
    ) -> Option<(Vec<String>, ExplicitTypeArgsTarget)> {
        if !self.check(&TokenKind::Lt) {
            return None;
        }
        if self.local_binders.iter().any(|b| b == ident) {
            return None;
        }

        let saved_cursor = self.cursor;
        let saved_depth = self.recursion_depth;

        self.advance(); // consume '<'
        if self.check(&TokenKind::Gt) || self.is_at_end() {
            self.cursor = saved_cursor;
            self.recursion_depth = saved_depth;
            return None;
        }

        let mut targs = Vec::new();
        loop {
            match self.parse_type_signature() {
                Ok(ty) => {
                    if self.local_binders.iter().any(|b| b == &ty) {
                        self.cursor = saved_cursor;
                        self.recursion_depth = saved_depth;
                        return None;
                    }
                    targs.push(ty);
                }
                Err(_) => {
                    self.cursor = saved_cursor;
                    self.recursion_depth = saved_depth;
                    return None;
                }
            }
            if !self.match_token(&TokenKind::Comma) {
                break;
            }
            if self.check(&TokenKind::Gt) {
                break;
            }
        }

        if !self.match_token(&TokenKind::Gt) || targs.is_empty() {
            self.cursor = saved_cursor;
            self.recursion_depth = saved_depth;
            return None;
        }

        let next_kind = &self.peek().kind;
        if *next_kind == TokenKind::LParen {
            return Some((targs, ExplicitTypeArgsTarget::Call));
        }
        if self.is_record_lbrace_at(self.cursor) {
            return Some((targs, ExplicitTypeArgsTarget::Record));
        }

        let is_zero_field_candidate = self.known_zero_field_variants.contains(ident)
            || ident.chars().next().is_some_and(|c| c.is_ascii_uppercase());
        let is_expr_delimiter = matches!(
            next_kind,
            TokenKind::Semicolon
                | TokenKind::Comma
                | TokenKind::RParen
                | TokenKind::RBrace
                | TokenKind::RBracket
                | TokenKind::Eq
                | TokenKind::Neq
                | TokenKind::AndAnd
                | TokenKind::OrOr
                | TokenKind::KwThen
                | TokenKind::KwElse
                | TokenKind::KwCase
                | TokenKind::KwEnd
                | TokenKind::KwFn
                | TokenKind::KwType
                | TokenKind::KwEff
                | TokenKind::KwMutual
                | TokenKind::KwReq
                | TokenKind::KwEns
                | TokenKind::Eof
        ) || (*next_kind == TokenKind::LBrace && self.in_match_scrutinee);

        if is_zero_field_candidate && is_expr_delimiter {
            return Some((targs, ExplicitTypeArgsTarget::ZeroFieldVariant));
        }

        self.cursor = saved_cursor;
        self.recursion_depth = saved_depth;
        None
    }

    pub fn parse_expression(&mut self, min_bp: u8) -> Result<SurfaceExpr, DiagnosticGraph> {
        self.inc_depth()?;
        let res = self.parse_expression_inner(min_bp);
        self.dec_depth();
        res
    }

    fn parse_expression_inner(&mut self, min_bp: u8) -> Result<SurfaceExpr, DiagnosticGraph> {
        let mut lhs = self.parse_prefix()?;

        loop {
            if self.check(&TokenKind::Dot) {
                self.advance();
                let field = self.expect_ident("field name after '.'")?;
                lhs = SurfaceExpr::FieldAccess {
                    target: Box::new(lhs),
                    field,
                };
                continue;
            }

            let (op_str, l_bp, r_bp) = match self.peek().kind {
                TokenKind::OrOr => ("||", 1, 2),
                TokenKind::AndAnd => ("&&", 3, 4),
                TokenKind::Eq => ("==", 5, 6),
                TokenKind::Neq => ("!=", 5, 6),
                TokenKind::Lt => ("<", 5, 6),
                TokenKind::Le => ("<=", 5, 6),
                TokenKind::Gt => (">", 5, 6),
                TokenKind::Ge => (">=", 5, 6),
                TokenKind::Pipe => ("|", 7, 8),
                TokenKind::Caret => ("^", 8, 9),
                TokenKind::Amp => ("&", 9, 10),
                TokenKind::Plus => ("+", 11, 12),
                TokenKind::Minus => ("-", 11, 12),
                TokenKind::Star => ("*", 20, 21),
                TokenKind::Slash => ("/", 20, 21),
                TokenKind::Percent => ("%", 20, 21),
                _ => break,
            };

            if l_bp < min_bp {
                break;
            }

            self.advance(); // consume op
            let rhs = self.parse_expression(r_bp)?;
            lhs = SurfaceExpr::Binary {
                op: op_str.into(),
                lhs: Box::new(lhs),
                rhs: Box::new(rhs),
            };
        }

        Ok(lhs)
    }

    fn parse_prefix(&mut self) -> Result<SurfaceExpr, DiagnosticGraph> {
        if self.match_token(&TokenKind::KwLet) {
            let is_mut = self.match_token(&TokenKind::KwMut);
            let name = self.expect_ident("variable name in let expression")?;
            let let_ty = if self.match_token(&TokenKind::Colon) {
                Some(self.parse_type_signature()?)
            } else {
                None
            };
            self.expect(&TokenKind::Assign, "'=' in let binding")?;
            let mut val = self.parse_expression(0)?;
            if let Some(ref ann_ty) = let_ty {
                propagate_let_type_args(ann_ty, &mut val);
            }
            if !self.match_token(&TokenKind::Semicolon)
                && matches!(&self.peek().kind, TokenKind::Ident(s) if s == "in")
                && self.tokens.get(self.cursor + 1).map(|t| &t.kind) != Some(&TokenKind::Assign)
            {
                self.advance();
            }
            let prev_len = self.local_binders.len();
            self.local_binders.push(name.clone());
            let body_res = self.parse_expression(0);
            self.local_binders.truncate(prev_len);
            let body = body_res?;
            if is_mut {
                return Ok(SurfaceExpr::LetMut {
                    name,
                    val: Box::new(val),
                    body: Box::new(body),
                });
            } else {
                return Ok(SurfaceExpr::Let {
                    name,
                    val: Box::new(val),
                    body: Box::new(body),
                });
            }
        }

        if self.match_token(&TokenKind::KwReg) {
            let region = self.expect_ident("region identifier after 'reg'")?;
            let body = if self.check(&TokenKind::LBrace) {
                self.parse_block()?
            } else {
                self.parse_expression(0)?
            };
            return Ok(SurfaceExpr::RegionScope {
                region,
                body: Box::new(body),
            });
        }

        if !self.in_contract {
            if let TokenKind::Ident(ref id) = self.peek().kind {
                if self.tokens.get(self.cursor + 1).map(|t| &t.kind) == Some(&TokenKind::Assign) {
                    let target = id.clone();
                    self.advance(); // consume Ident
                    self.advance(); // consume '='
                    let val = self.parse_expression(0)?;
                    self.match_token(&TokenKind::Semicolon);
                    let body = if self.check(&TokenKind::RBrace)
                        || self.check(&TokenKind::RParen)
                        || self.check(&TokenKind::Comma)
                        || self.check(&TokenKind::KwCase)
                        || self.check(&TokenKind::KwEnd)
                        || self.is_at_end()
                    {
                        SurfaceExpr::ConstUnit
                    } else {
                        self.parse_expression(0)?
                    };
                    return Ok(SurfaceExpr::AssignMut {
                        target,
                        val: Box::new(val),
                        body: Box::new(body),
                    });
                }
            }
        }

        if self.match_token(&TokenKind::KwMatch) {
            let match_span = self.tokens[self.cursor.saturating_sub(1)].span.clone();
            let prev_in_scrut = self.in_match_scrutinee;
            self.in_match_scrutinee = true;
            let scrutinee_res = self.parse_expression(0);
            self.in_match_scrutinee = prev_in_scrut;
            let scrutinee = scrutinee_res?;

            self.expect(&TokenKind::LBrace, "'{' starting match arms")?;
            let mut arms = Vec::new();
            while !self.check(&TokenKind::RBrace) && !self.is_at_end() {
                self.expect(&TokenKind::KwCase, "'case' starting match arm")?;
                let pattern = self.parse_match_pattern()?;
                self.expect(&TokenKind::FatArrow, "'=>' after match pattern")?;
                let prev_len = self.local_binders.len();
                match &pattern {
                    SurfacePattern::Var(v) if v != "_" => {
                        self.local_binders.push(v.clone());
                    }
                    SurfacePattern::Record { fields, .. } => {
                        for (_, binding) in fields {
                            if binding != "_" {
                                self.local_binders.push(binding.clone());
                            }
                        }
                    }
                    _ => {}
                }
                let body_res = self.parse_expression(0);
                self.local_binders.truncate(prev_len);
                let body = body_res?;
                arms.push(SurfaceMatchArm { pattern, body });
                if !self.check(&TokenKind::RBrace)
                    && !self.match_token(&TokenKind::Comma)
                {
                    self.match_token(&TokenKind::Semicolon);
                }
            }
            self.expect(&TokenKind::RBrace, "'}' closing match expression")?;

            if arms.is_empty() {
                return Err(DiagnosticGraph::error(
                    "E0104_NON_EXHAUSTIVE_MATCH",
                    "Match expression must contain at least one arm with an exhaustive catch-all pattern",
                    match_span,
                    Some("Add match arms ending with 'case _ => ...', 'case v => ...', or record destructuring.".into()),
                ));
            }

            let is_exhaustive = match &arms.last().unwrap().pattern {
                SurfacePattern::Wildcard
                | SurfacePattern::Var(_)
                | SurfacePattern::Record { .. } => true,
                SurfacePattern::LitBool(_) => {
                    let all_bool = arms
                        .iter()
                        .all(|a| matches!(a.pattern, SurfacePattern::LitBool(_)));
                    let has_true = arms
                        .iter()
                        .any(|a| matches!(a.pattern, SurfacePattern::LitBool(true)));
                    let has_false = arms
                        .iter()
                        .any(|a| matches!(a.pattern, SurfacePattern::LitBool(false)));
                    all_bool && has_true && has_false
                }
                SurfacePattern::LitU64(_) | SurfacePattern::LitI64(_) => false,
            };

            if !is_exhaustive {
                return Err(DiagnosticGraph::error(
                    "E0104_NON_EXHAUSTIVE_MATCH",
                    "Non-exhaustive match expression: missing catch-all final arm",
                    match_span,
                    Some("Add a catch-all final arm such as 'case _ => <default_expr>'.".into()),
                ));
            }

            return Ok(SurfaceExpr::Match {
                scrutinee: Box::new(scrutinee),
                arms,
            });
        }

        if self.match_token(&TokenKind::KwLoop) {
            self.expect(&TokenKind::LParen, "'(' after 'loop'")?;
            let mut init = Vec::new();
            while !self.check(&TokenKind::Semicolon) && !self.is_at_end() {
                let var = self.expect_ident("loop state variable name")?;
                self.expect(&TokenKind::Assign, "'=' after loop state variable")?;
                let val = self.parse_expression(0)?;
                init.push((var, val));
                if !self.check(&TokenKind::Semicolon) {
                    self.expect(&TokenKind::Comma, "',' or ';' after loop state initializer")?;
                }
            }
            self.expect(&TokenKind::Semicolon, "';' after loop initializers")?;
            let prev_len = self.local_binders.len();
            for (var_name, _) in &init {
                self.local_binders.push(var_name.clone());
            }
            let cond_and_step = (|| -> Result<(SurfaceExpr, SurfaceExpr), DiagnosticGraph> {
                let cond = self.parse_expression(0)?;
                self.expect(&TokenKind::Semicolon, "';' after loop condition")?;
                let first_step = self.parse_expression(0)?;
                let step = if self.match_token(&TokenKind::Comma) {
                    let mut steps = vec![first_step];
                    while !self.check(&TokenKind::RParen) && !self.is_at_end() {
                        steps.push(self.parse_expression(0)?);
                        if !self.check(&TokenKind::RParen) {
                            self.expect(&TokenKind::Comma, "',' or ')' in multi-variable loop step")?;
                        }
                    }
                    SurfaceExpr::DialectOp {
                        dialect: "core".into(),
                        op: "tuple".into(),
                        args: steps,
                        attrs: vec![],
                    }
                } else {
                    first_step
                };
                self.expect(&TokenKind::RParen, "')' closing loop expression")?;
                Ok((cond, step))
            })();
            self.local_binders.truncate(prev_len);
            let (cond, step) = cond_and_step?;
            return Ok(SurfaceExpr::Loop {
                init,
                cond: Box::new(cond),
                step: Box::new(step),
            });
        }

        if let TokenKind::Ident(ref id) = self.peek().kind {
            match id.as_str() {
                "dup" if self.tokens.get(self.cursor + 1).map(|t| &t.kind) == Some(&TokenKind::LParen) => {
                    self.advance(); // consume 'dup'
                    self.advance(); // consume '('
                    let var_name = self.expect_ident("variable name in 'dup'")?;
                    self.expect(&TokenKind::RParen, "')' closing 'dup'")?;
                    return Ok(SurfaceExpr::Dup(var_name));
                }
                "drop" if self.tokens.get(self.cursor + 1).map(|t| &t.kind) == Some(&TokenKind::LParen) => {
                    self.advance(); // consume 'drop'
                    self.advance(); // consume '('
                    let var_name = self.expect_ident("variable name in 'drop'")?;
                    self.expect(&TokenKind::RParen, "')' closing 'drop'")?;
                    return Ok(SurfaceExpr::Drop(var_name));
                }
                "drop_reuse" if self.tokens.get(self.cursor + 1).map(|t| &t.kind) == Some(&TokenKind::LParen) => {
                    self.advance(); // consume 'drop_reuse'
                    self.advance(); // consume '('
                    let var_name = self.expect_ident("variable name in 'drop_reuse'")?;
                    self.expect(&TokenKind::RParen, "')' closing 'drop_reuse'")?;
                    return Ok(SurfaceExpr::DropReuse(var_name));
                }
                "alloc_reg" if self.tokens.get(self.cursor + 1).map(|t| &t.kind) == Some(&TokenKind::LParen) => {
                    self.advance(); // consume 'alloc_reg'
                    self.advance(); // consume '('
                    let region = self.expect_ident("region identifier in 'alloc_reg'")?;
                    self.expect(&TokenKind::Comma, "',' after region identifier")?;
                    let mut ctor = self.expect_ident("constructor name in 'alloc_reg'")?;
                    if self.match_token(&TokenKind::Lt) {
                        let mut targs = Vec::new();
                        loop {
                            targs.push(self.parse_type_signature()?);
                            if !self.match_token(&TokenKind::Comma) {
                                break;
                            }
                            if self.check(&TokenKind::Gt) {
                                break;
                            }
                        }
                        self.expect(&TokenKind::Gt, "'>' closing type arguments in 'alloc_reg'")?;
                        ctor = format!("{ctor}<{}>", targs.join(", "));
                    }
                    let args = self.parse_constructor_args()?;
                    self.expect(&TokenKind::RParen, "')' closing 'alloc_reg'")?;
                    return Ok(SurfaceExpr::RegionAlloc { region, ctor, args });
                }
                "reuse" if self.tokens.get(self.cursor + 1).map(|t| &t.kind) == Some(&TokenKind::LParen) => {
                    self.advance(); // consume 'reuse'
                    self.advance(); // consume '('
                    let token = self.expect_ident("token identifier in 'reuse'")?;
                    self.expect(&TokenKind::Comma, "',' after token identifier in 'reuse'")?;
                    let ctor = self.expect_ident("constructor name in 'reuse'")?;
                    let args = self.parse_constructor_args()?;
                    self.expect(&TokenKind::RParen, "')' closing 'reuse'")?;
                    return Ok(SurfaceExpr::Reuse { token, ctor, args });
                }
                _ => {}
            }
        }

        if let TokenKind::Ident(ref id) = self.peek().kind {
            if self.is_record_lbrace_at(self.cursor + 1) {
                let ctor = id.clone();
                self.advance(); // consume Ident
                let fields = self.parse_record_literal_fields()?;
                return Ok(SurfaceExpr::RecordConstruct {
                    ctor,
                    type_args: Vec::new(),
                    fields,
                });
            }
        }

        if self.match_token(&TokenKind::KwIf) {
            let cond = self.parse_expression(0)?;
            self.expect(&TokenKind::KwThen, "'then' after if condition")?;
            let then_branch = self.parse_expression(0)?;
            self.expect(&TokenKind::KwElse, "'else' in if expression")?;
            let else_branch = self.parse_expression(0)?;
            return Ok(SurfaceExpr::If {
                cond: Box::new(cond),
                then_branch: Box::new(then_branch),
                else_branch: Box::new(else_branch),
            });
        }

        if self.match_token(&TokenKind::KwRet) {
            let is_ident_var = self.in_contract || matches!(
                self.peek().kind,
                TokenKind::Assign
                    | TokenKind::KwEnd
                    | TokenKind::KwFn
                    | TokenKind::Gt
                    | TokenKind::Ge
                    | TokenKind::Lt
                    | TokenKind::Le
                    | TokenKind::Eq
                    | TokenKind::Neq
                    | TokenKind::AndAnd
                    | TokenKind::OrOr
                    | TokenKind::Pipe
                    | TokenKind::Caret
                    | TokenKind::Amp
                    | TokenKind::Plus
                    | TokenKind::Minus
                    | TokenKind::Star
                    | TokenKind::Slash
                    | TokenKind::Percent
                    | TokenKind::Dot
                    | TokenKind::Arrow
                    | TokenKind::FatArrow
                    | TokenKind::RParen
                    | TokenKind::RBrace
                    | TokenKind::RBracket
                    | TokenKind::Semicolon
                    | TokenKind::Comma
                    | TokenKind::LBrace
                    | TokenKind::KwReq
                    | TokenKind::KwEns
                    | TokenKind::KwWith
                    | TokenKind::Eof
            );
            if is_ident_var {
                return Ok(SurfaceExpr::Var("ret".into()));
            }
            let expr = self.parse_expression(0)?;
            return Ok(SurfaceExpr::Ret(Box::new(expr)));
        }

        if self.check(&TokenKind::LBrace) {
            return self.parse_block();
        }

        if self.match_token(&TokenKind::LParen) {
            let prev_in_scrut = self.in_match_scrutinee;
            self.in_match_scrutinee = false;
            if self.match_token(&TokenKind::RParen) {
                self.in_match_scrutinee = prev_in_scrut;
                return Ok(SurfaceExpr::ConstUnit);
            }
            let first = match self.parse_expression(0) {
                Ok(e) => e,
                Err(err) => {
                    self.in_match_scrutinee = prev_in_scrut;
                    return Err(err);
                }
            };
            if self.match_token(&TokenKind::Comma) {
                let mut elems = vec![first];
                while !self.check(&TokenKind::RParen) && !self.is_at_end() {
                    match self.parse_expression(0) {
                        Ok(e) => elems.push(e),
                        Err(err) => {
                            self.in_match_scrutinee = prev_in_scrut;
                            return Err(err);
                        }
                    }
                    if !self.check(&TokenKind::RParen) {
                        if let Err(err) =
                            self.expect(&TokenKind::Comma, "',' or ')' in tuple expression")
                        {
                            self.in_match_scrutinee = prev_in_scrut;
                            return Err(err);
                        }
                    }
                }
                let rp = self.expect(&TokenKind::RParen, "')' closing tuple expression");
                self.in_match_scrutinee = prev_in_scrut;
                rp?;
                return Ok(SurfaceExpr::DialectOp {
                    dialect: "core".into(),
                    op: "tuple".into(),
                    args: elems,
                    attrs: vec![],
                });
            }
            let rp = self.expect(&TokenKind::RParen, "')' closing parenthesized expression");
            self.in_match_scrutinee = prev_in_scrut;
            rp?;
            return Ok(first);
        }

        let tok = self.advance();
        match tok.kind {
            TokenKind::Int(n) => Ok(SurfaceExpr::ConstU64(n)),
            TokenKind::FloatBits(b) => Ok(SurfaceExpr::ConstF64(b)),
            TokenKind::Bool(b) => Ok(SurfaceExpr::ConstBool(b)),
            TokenKind::StringLit(s) => Ok(SurfaceExpr::StringLit(s)),
            TokenKind::Ident(id) => {
                if let Some((type_args, target)) = self.try_parse_explicit_type_args(&id) {
                    match target {
                        ExplicitTypeArgsTarget::Call => {
                            self.expect(&TokenKind::LParen, "'(' starting call arguments")?;
                            let mut args = Vec::new();
                            while !self.check(&TokenKind::RParen) && !self.is_at_end() {
                                args.push(self.parse_expression(0)?);
                                if !self.check(&TokenKind::RParen) {
                                    self.match_token(&TokenKind::Comma);
                                }
                            }
                            self.expect(&TokenKind::RParen, "')' closing call arguments")?;
                            return Ok(SurfaceExpr::Call {
                                func: id,
                                type_args,
                                args,
                            });
                        }
                        ExplicitTypeArgsTarget::Record => {
                            let fields = self.parse_record_literal_fields()?;
                            return Ok(SurfaceExpr::RecordConstruct {
                                ctor: id,
                                type_args,
                                fields,
                            });
                        }
                        ExplicitTypeArgsTarget::ZeroFieldVariant => {
                            return Ok(SurfaceExpr::RecordConstruct {
                                ctor: id,
                                type_args,
                                fields: Vec::new(),
                            });
                        }
                    }
                }
                // Check for Call
                if self.match_token(&TokenKind::LParen) {
                    let mut args = Vec::new();
                    while !self.check(&TokenKind::RParen) && !self.is_at_end() {
                        args.push(self.parse_expression(0)?);
                        if !self.check(&TokenKind::RParen) {
                            self.match_token(&TokenKind::Comma);
                        }
                    }
                    self.expect(&TokenKind::RParen, "')' closing call arguments")?;
                    Ok(SurfaceExpr::Call {
                        func: id,
                        type_args: Vec::new(),
                        args,
                    })
                } else if self.match_token(&TokenKind::Dot) {
                    let next_is_lparen =
                        self.tokens.get(self.cursor + 1).map(|t| &t.kind) == Some(&TokenKind::LParen);
                    let member = if next_is_lparen {
                        match &self.peek().kind {
                            TokenKind::Ident(m) => {
                                let s = m.clone();
                                self.advance();
                                s
                            }
                            TokenKind::KwReq => {
                                self.advance();
                                "req".into()
                            }
                            TokenKind::KwEns => {
                                self.advance();
                                "ens".into()
                            }
                            TokenKind::KwLoop => {
                                self.advance();
                                "loop".into()
                            }
                            TokenKind::KwReg => {
                                self.advance();
                                "reg".into()
                            }
                            TokenKind::KwRet => {
                                self.advance();
                                "ret".into()
                            }
                            TokenKind::KwUse => {
                                self.advance();
                                "use".into()
                            }
                            _ => self.expect_ident("operation name after '.'")?,
                        }
                    } else {
                        self.expect_ident("field name after '.'")?
                    };

                    if self.match_token(&TokenKind::LParen) {
                        let mut args = Vec::new();
                        while !self.check(&TokenKind::RParen) && !self.is_at_end() {
                            args.push(self.parse_expression(0)?);
                            if !self.check(&TokenKind::RParen) {
                                self.match_token(&TokenKind::Comma);
                            }
                        }
                        self.expect(&TokenKind::RParen, "')' closing dialect op arguments")?;

                        let mut attrs = Vec::new();
                        if self.check(&TokenKind::At)
                            && self.tokens.get(self.cursor + 1).map(|t| &t.kind)
                                == Some(&TokenKind::LBracket)
                        {
                            self.advance(); // consume '@'
                            self.advance(); // consume '['
                            while !self.check(&TokenKind::RBracket) && !self.is_at_end() {
                                let k = match self.peek().kind.clone() {
                                    TokenKind::StringLit(s) => {
                                        self.advance();
                                        s
                                    }
                                    _ => self.expect_ident("attribute key in '@[...]'")?,
                                };
                                if !self.match_token(&TokenKind::Colon) {
                                    self.expect(&TokenKind::Assign, "':' or '=' after attribute key")?;
                                }
                                let v = match self.peek().kind.clone() {
                                    TokenKind::StringLit(s) => {
                                        self.advance();
                                        s
                                    }
                                    _ => self.expect_ident("attribute string value in '@[...]'")?,
                                };
                                attrs.push((k, v));
                                if !self.check(&TokenKind::RBracket) {
                                    self.match_token(&TokenKind::Comma);
                                }
                            }
                            self.expect(&TokenKind::RBracket, "']' closing dialect attributes")?;
                        }

                        Ok(SurfaceExpr::DialectOp {
                            dialect: id,
                            op: member,
                            args,
                            attrs,
                        })
                    } else {
                        Ok(SurfaceExpr::FieldAccess {
                            target: Box::new(SurfaceExpr::Var(id)),
                            field: member,
                        })
                    }
                } else if !self.local_binders.iter().any(|b| b == &id)
                    && self.known_zero_field_variants.contains(&id)
                {
                    Ok(SurfaceExpr::RecordConstruct {
                        ctor: id,
                        type_args: Vec::new(),
                        fields: vec![],
                    })
                } else {
                    Ok(SurfaceExpr::Var(id))
                }
            }
            TokenKind::Bang => {
                self.inc_depth()?;
                let inner = self.parse_prefix();
                self.dec_depth();
                let inner = inner?;
                Ok(SurfaceExpr::Unary {
                    op: "!".into(),
                    expr: Box::new(inner),
                })
            }
            TokenKind::Minus => {
                self.inc_depth()?;
                let inner = self.parse_prefix();
                self.dec_depth();
                let inner = inner?;
                Ok(SurfaceExpr::Unary {
                    op: "-".into(),
                    expr: Box::new(inner),
                })
            }
            _ => Err(DiagnosticGraph::error(
                "E0101_UNEXPECTED_TOKEN",
                format!("Unexpected token in expression: '{:?}'", tok.kind),
                tok.span,
                Some("Check expression syntax.".into()),
            )),
        }
    }

    fn parse_match_pattern(&mut self) -> Result<SurfacePattern, DiagnosticGraph> {
        let tok = self.advance();
        match tok.kind {
            TokenKind::Bool(b) => Ok(SurfacePattern::LitBool(b)),
            TokenKind::Int(n) => Ok(SurfacePattern::LitU64(n)),
            TokenKind::Minus => {
                let num_tok = self.advance();
                if let TokenKind::Int(n) = num_tok.kind {
                    let neg = if n == (i64::MAX as u64) + 1 {
                        Some(i64::MIN)
                    } else {
                        i64::try_from(n).ok().and_then(|v| v.checked_neg())
                    };
                    if let Some(val) = neg {
                        Ok(SurfacePattern::LitI64(val))
                    } else {
                        Err(DiagnosticGraph::error(
                            "E0101_UNEXPECTED_TOKEN",
                            format!("Signed integer pattern literal overflow: -{n}"),
                            num_tok.span,
                            None,
                        ))
                    }
                } else {
                    Err(DiagnosticGraph::error(
                        "E0101_UNEXPECTED_TOKEN",
                        format!("Expected integer literal after '-' in match pattern, found '{:?}'", num_tok.kind),
                        num_tok.span,
                        None,
                    ))
                }
            }
            TokenKind::Ident(id) => {
                if id == "_" {
                    Ok(SurfacePattern::Wildcard)
                } else if self.match_token(&TokenKind::LBrace) {
                    let mut fields = Vec::new();
                    while !self.check(&TokenKind::RBrace) && !self.is_at_end() {
                        let fname = self.expect_ident("field name in record pattern")?;
                        let binding = if self.match_token(&TokenKind::Colon) {
                            self.expect_ident("variable or '_' after ':' in record pattern")?
                        } else {
                            fname.clone()
                        };
                        fields.push((fname, binding));
                        if !self.check(&TokenKind::RBrace) {
                            self.match_token(&TokenKind::Comma);
                        }
                    }
                    self.expect(&TokenKind::RBrace, "'}' closing record pattern")?;
                    Ok(SurfacePattern::Record { ctor: id, fields })
                } else if self.known_zero_field_variants.contains(&id) {
                    Ok(SurfacePattern::Record {
                        ctor: id,
                        fields: vec![],
                    })
                } else {
                    Ok(SurfacePattern::Var(id))
                }
            }
            other => Err(DiagnosticGraph::error(
                "E0101_UNEXPECTED_TOKEN",
                format!("Expected match pattern (literal, '_', variable, or record), found '{other:?}'"),
                tok.span,
                Some("Use an integer/bool literal, '_', an identifier, or 'Type { f1, f2 }'.".into()),
            )),
        }
    }

    fn parse_block(&mut self) -> Result<SurfaceExpr, DiagnosticGraph> {
        self.inc_depth()?;
        let prev_in_scrut = self.in_match_scrutinee;
        self.in_match_scrutinee = false;
        let res = self.parse_block_inner();
        self.in_match_scrutinee = prev_in_scrut;
        self.dec_depth();
        res
    }

    fn parse_block_inner(&mut self) -> Result<SurfaceExpr, DiagnosticGraph> {
        self.expect(&TokenKind::LBrace, "'{' starting block")?;
        let mut exprs = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.is_at_end() {
            let expr = self.parse_expression(0)?;
            exprs.push(expr);
            self.match_token(&TokenKind::Semicolon);
        }
        self.expect(&TokenKind::RBrace, "'}' closing block")?;

        if exprs.len() == 1 {
            Ok(exprs.remove(0))
        } else {
            Ok(SurfaceExpr::Block(exprs))
        }
    }

    fn parse_record_literal_fields(
        &mut self,
    ) -> Result<Vec<(String, SurfaceExpr)>, DiagnosticGraph> {
        self.expect(&TokenKind::LBrace, "'{' starting record literal")?;
        let mut fields = Vec::new();
        while !self.check(&TokenKind::RBrace) && !self.is_at_end() {
            let fname = self.expect_ident("field name in record literal")?;
            self.expect(&TokenKind::Colon, "':' after field name")?;
            let fval = self.parse_expression(0)?;
            fields.push((fname, fval));
            if !self.check(&TokenKind::RBrace) {
                self.match_token(&TokenKind::Comma);
            }
        }
        self.expect(&TokenKind::RBrace, "'}' closing record literal")?;
        Ok(fields)
    }

    fn parse_constructor_args(&mut self) -> Result<Vec<SurfaceExpr>, DiagnosticGraph> {
        let mut args = Vec::new();
        if self.match_token(&TokenKind::LBrace) {
            while !self.check(&TokenKind::RBrace) && !self.is_at_end() {
                let is_named = if let TokenKind::Ident(_) = self.peek().kind {
                    self.tokens.get(self.cursor + 1).map(|t| &t.kind) == Some(&TokenKind::Colon)
                } else {
                    false
                };
                if is_named {
                    let _field = self.expect_ident("field name")?;
                    self.expect(&TokenKind::Colon, "':' after field name")?;
                }
                args.push(self.parse_expression(0)?);
                if !self.check(&TokenKind::RBrace) {
                    self.match_token(&TokenKind::Comma);
                }
            }
            self.expect(&TokenKind::RBrace, "'}' closing constructor fields")?;
        } else if self.match_token(&TokenKind::LParen) {
            while !self.check(&TokenKind::RParen) && !self.is_at_end() {
                args.push(self.parse_expression(0)?);
                if !self.check(&TokenKind::RParen) {
                    self.match_token(&TokenKind::Comma);
                }
            }
            self.expect(&TokenKind::RParen, "')' closing constructor args")?;
        }
        Ok(args)
    }

    fn peek(&self) -> &Token {
        self.tokens.get(self.cursor).unwrap_or(&Token {
            kind: TokenKind::Eof,
            span: SourceSpan {
                start_line: 1,
                start_col: 1,
                end_line: 1,
                end_col: 1,
            },
        })
    }

    fn check(&self, kind: &TokenKind) -> bool {
        std::mem::discriminant(&self.peek().kind) == std::mem::discriminant(kind)
    }

    fn match_token(&mut self, kind: &TokenKind) -> bool {
        if self.check(kind) {
            self.advance();
            true
        } else {
            false
        }
    }

    fn advance(&mut self) -> Token {
        if !self.is_at_end() {
            let tok = self.tokens[self.cursor].clone();
            self.cursor += 1;
            tok
        } else {
            self.peek().clone()
        }
    }

    fn is_at_end(&self) -> bool {
        self.peek().kind == TokenKind::Eof
    }

    fn expect(&mut self, expected: &TokenKind, msg: &str) -> Result<Token, DiagnosticGraph> {
        if self.check(expected) {
            Ok(self.advance())
        } else {
            let found = self.peek();
            Err(DiagnosticGraph::error(
                "E0101_UNEXPECTED_TOKEN",
                format!("Expected {}, found '{:?}'", msg, found.kind),
                found.span.clone(),
                Some(format!("Insert {msg} at this position.")),
            ))
        }
    }

    fn expect_ident(&mut self, msg: &str) -> Result<String, DiagnosticGraph> {
        if let TokenKind::Ident(ref id) = self.peek().kind {
            let id = id.clone();
            self.advance();
            Ok(id)
        } else {
            let found = self.peek();
            Err(DiagnosticGraph::error(
                "E0101_UNEXPECTED_TOKEN",
                format!("Expected {}, found '{:?}'", msg, found.kind),
                found.span.clone(),
                Some("Provide an identifier here.".into()),
            ))
        }
    }
}
