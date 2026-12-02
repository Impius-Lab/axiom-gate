#![forbid(unsafe_code)]

use crate::diagnostic::SourceSpan;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TokenKind {
    // Keywords (1 token each in BPE)
    KwMod,
    KwFn,
    KwLet,
    KwMut,
    KwType,
    KwEff,
    KwWith,
    KwPure,
    KwReq,
    KwEns,
    KwRet,
    KwIf,
    KwThen,
    KwElse,
    KwMatch,
    KwCase,
    KwLoop,
    KwEnd,
    KwReg,
    KwMutual,
    KwUse,

    // Primitive Types
    TyU8,
    TyU16,
    TyU32,
    TyU64,
    TyI8,
    TyI16,
    TyI32,
    TyI64,
    TyF32,
    TyF64,
    TyBool,
    TyUnit,

    // Delimiters & Operators
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,
    Comma,
    Colon,
    Semicolon,
    Dot,
    Arrow,    // ->
    FatArrow, // =>
    Assign,   // =
    Eq,       // ==
    Neq,      // !=
    Lt,       // <
    Le,       // <=
    Gt,       // >
    Ge,       // >=
    Plus,     // +
    Minus,    // -
    Star,     // *
    Slash,    // /
    Percent,  // %
    Amp,      // &
    Pipe,     // |
    Caret,    // ^
    Bang,     // !
    AndAnd,   // &&
    OrOr,     // ||
    At,       // @

    // Literals & Identifiers
    Ident(String),
    Int(u64),
    FloatBits(u64),
    Bool(bool),
    StringLit(String),

    Eof,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Token {
    pub kind: TokenKind,
    pub span: SourceSpan,
}
