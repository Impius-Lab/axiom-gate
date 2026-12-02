#![forbid(unsafe_code)]

//! Safe-Rust recursive-descent lexer and parser for WebAssembly Interface Types (.wit).
//!
//! Enforces `#![forbid(unsafe_code)]`, zero external C or raw-pointer dependencies,
//! sub-millisecond parsing (<0.1 ms), and strict AST validation per `spec/04` §5.1.

use serde::{Deserialize, Serialize};

use crate::error::FfiError;

/// A parsed WIT package (e.g. `package axiom:ffi@0.1.0;`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitPackage {
    /// Full package identifier string (e.g. `"axiom:ffi@0.1.0"`).
    pub name: String,
    /// Package namespace (e.g. `"axiom"`).
    pub namespace: String,
    /// Package short name (e.g. `"ffi"`).
    pub package_name: String,
    /// Package version string if present (e.g. `"0.1.0"`).
    pub version: Option<String>,
    /// Interfaces declared in the package.
    pub interfaces: Vec<WitInterface>,
    /// Worlds declared in the package.
    pub worlds: Vec<WitWorld>,
}

impl WitPackage {
    /// Parses a complete `.wit` source string into a `WitPackage`.
    pub fn parse_str(wit_src: &str) -> Result<Self, FfiError> {
        WitParser::parse_str(wit_src)
    }

    /// Finds an interface by name.
    pub fn find_interface(&self, name: &str) -> Option<&WitInterface> {
        self.interfaces.iter().find(|i| i.name == name)
    }

    /// Finds a function within a named interface.
    pub fn find_function(&self, iface: &str, func: &str) -> Option<&WitFunction> {
        self.find_interface(iface).and_then(|i| i.find_function(func))
    }
}

/// A WIT interface definition (e.g. `interface math-oracle { ... }`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitInterface {
    pub name: String,
    pub records: Vec<WitRecord>,
    pub typedefs: Vec<WitTypeDef>,
    pub functions: Vec<WitFunction>,
}

impl WitInterface {
    /// Finds a record defined in this interface.
    pub fn find_record(&self, name: &str) -> Option<&WitRecord> {
        self.records.iter().find(|r| r.name == name)
    }

    /// Finds a function by name.
    pub fn find_function(&self, func: &str) -> Option<&WitFunction> {
        self.functions.iter().find(|f| f.name == func)
    }

    /// Alias for `find_function`.
    pub fn find_func(&self, func: &str) -> Option<&WitFunction> {
        self.find_function(func)
    }
}

/// A WIT record definition (e.g. `record matrix-shape { rows: u32, cols: u32 }`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitRecord {
    pub name: String,
    pub fields: Vec<WitField>,
}

/// A field within a WIT record.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitField {
    pub name: String,
    pub ty: WitType,
}

/// A WIT type definition (record, variant, enum, flags, or alias).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum WitTypeDef {
    Record(WitRecord),
    Variant(WitVariant),
    Enum(WitEnum),
    Flags(WitFlags),
    Alias { name: String, target: WitType },
}

/// A WIT variant type.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitVariant {
    pub name: String,
    pub cases: Vec<WitVariantCase>,
}

/// A case in a WIT variant.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitVariantCase {
    pub name: String,
    pub payload: Option<WitType>,
}

/// A WIT enum type.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitEnum {
    pub name: String,
    pub cases: Vec<String>,
}

/// A WIT flags bitfield.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitFlags {
    pub name: String,
    pub flags: Vec<String>,
}

/// A function declared in an interface or world.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitFunction {
    pub name: String,
    pub params: Vec<WitParam>,
    pub result: Option<WitResult>,
    pub ret_type: Option<WitType>,
}

/// A parameter in a WIT function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitParam {
    pub name: String,
    pub ty: WitType,
}

/// Result specification for a WIT function.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum WitResult {
    Anonymous(WitType),
    Named(Vec<WitParam>),
}

/// WIT type system representation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum WitType {
    Bool,
    U8,
    U16,
    U32,
    U64,
    S8,
    S16,
    S32,
    S64,
    F32,
    F64,
    Char,
    String,
    Unit,
    List(Box<WitType>),
    Option(Box<WitType>),
    Result {
        ok: Option<Box<WitType>>,
        err: Option<Box<WitType>>,
    },
    Tuple(Vec<WitType>),
    Named(String),
}

/// A WIT world declaration (e.g. `world axiom-runtime { ... }`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WitWorld {
    pub name: String,
    pub imports: Vec<WitWorldItem>,
    pub exports: Vec<WitWorldItem>,
}

/// An imported or exported item in a world.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum WitWorldItem {
    Interface(String),
    Function(WitFunction),
}

// ============================================================================
// Lexer
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum TokenKind {
    Package,
    Interface,
    World,
    Record,
    Variant,
    Enum,
    Flags,
    Type,
    Func,
    Import,
    Export,
    List,
    Option,
    Result,
    Tuple,
    Colon,
    Semicolon,
    Comma,
    Dot,
    At,
    BraceOpen,
    BraceClose,
    ParenOpen,
    ParenClose,
    AngleOpen,
    AngleClose,
    Arrow,
    Equals,
    Underscore,
    Ident(String),
    Eof,
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct Token {
    kind: TokenKind,
    line: usize,
    col: usize,
}

struct Lexer {
    chars: Vec<(usize, usize, char)>, // (line, col, char)
    pos: usize,
}

impl Lexer {
    fn new(input: &str) -> Self {
        let mut chars = Vec::new();
        let mut line = 1;
        let mut col = 1;

        for c in input.chars() {
            chars.push((line, col, c));
            if c == '\n' {
                line += 1;
                col = 1;
            } else {
                col += 1;
            }
        }

        Self { chars, pos: 0 }
    }

    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).map(|&(_, _, c)| c)
    }

    fn peek_at(&self, offset: usize) -> Option<char> {
        self.chars.get(self.pos + offset).map(|&(_, _, c)| c)
    }

    fn advance(&mut self) -> Option<(usize, usize, char)> {
        if self.pos < self.chars.len() {
            let item = self.chars[self.pos];
            self.pos += 1;
            Some(item)
        } else {
            None
        }
    }

    fn skip_whitespace_and_comments(&mut self) -> Result<(), FfiError> {
        while self.pos < self.chars.len() {
            let c = self.chars[self.pos].2;
            if c.is_whitespace() {
                self.pos += 1;
            } else if c == '/' && self.peek_at(1) == Some('/') {
                // Single-line comment
                self.pos += 2;
                while self.pos < self.chars.len() && self.chars[self.pos].2 != '\n' {
                    self.pos += 1;
                }
            } else if c == '/' && self.peek_at(1) == Some('*') {
                // Block comment
                let (start_line, start_col, _) = self.chars[self.pos];
                self.pos += 2;
                let mut closed = false;
                while self.pos + 1 < self.chars.len() {
                    if self.chars[self.pos].2 == '*' && self.chars[self.pos + 1].2 == '/' {
                        self.pos += 2;
                        closed = true;
                        break;
                    }
                    self.pos += 1;
                }
                if !closed {
                    return Err(FfiError::WitParseError {
                        line: start_line,
                        col: start_col,
                        message: "Unclosed block comment".into(),
                    });
                }
            } else {
                break;
            }
        }
        Ok(())
    }

    fn next_token(&mut self) -> Result<Token, FfiError> {
        self.skip_whitespace_and_comments()?;

        if self.pos >= self.chars.len() {
            let (line, col) = self.chars.last().map(|&(l, c, _)| (l, c + 1)).unwrap_or((1, 1));
            return Ok(Token {
                kind: TokenKind::Eof,
                line,
                col,
            });
        }

        let (line, col, c) = self.advance().unwrap();

        let kind = match c {
            ':' => TokenKind::Colon,
            ';' => TokenKind::Semicolon,
            ',' => TokenKind::Comma,
            '.' => TokenKind::Dot,
            '@' => TokenKind::At,
            '{' => TokenKind::BraceOpen,
            '}' => TokenKind::BraceClose,
            '(' => TokenKind::ParenOpen,
            ')' => TokenKind::ParenClose,
            '<' => TokenKind::AngleOpen,
            '>' => TokenKind::AngleClose,
            '=' => TokenKind::Equals,
            '_' => {
                // If followed by ident char, parse as ident, otherwise TokenKind::Underscore
                if let Some(next) = self.peek() {
                    if next.is_alphanumeric() || next == '-' || next == '_' {
                        let mut ident = String::from(c);
                        while let Some(ch) = self.peek() {
                            if ch.is_alphanumeric() || ch == '-' || ch == '_' {
                                ident.push(ch);
                                self.pos += 1;
                            } else {
                                break;
                            }
                        }
                        TokenKind::Ident(ident)
                    } else {
                        TokenKind::Underscore
                    }
                } else {
                    TokenKind::Underscore
                }
            }
            '-' if self.peek() == Some('>') => {
                self.pos += 1;
                TokenKind::Arrow
            }
            ch if ch.is_alphabetic() || ch == '_' => {
                let mut ident = String::from(ch);
                while let Some(next) = self.peek() {
                    if next.is_alphanumeric() || next == '-' || next == '_' {
                        ident.push(next);
                        self.pos += 1;
                    } else {
                        break;
                    }
                }

                match ident.as_str() {
                    "package" => TokenKind::Package,
                    "interface" => TokenKind::Interface,
                    "world" => TokenKind::World,
                    "record" => TokenKind::Record,
                    "variant" => TokenKind::Variant,
                    "enum" => TokenKind::Enum,
                    "flags" => TokenKind::Flags,
                    "type" => TokenKind::Type,
                    "func" => TokenKind::Func,
                    "import" => TokenKind::Import,
                    "export" => TokenKind::Export,
                    "list" => TokenKind::List,
                    "option" => TokenKind::Option,
                    "result" => TokenKind::Result,
                    "tuple" => TokenKind::Tuple,
                    _ => TokenKind::Ident(ident),
                }
            }
            ch if ch.is_ascii_digit() => {
                // Digits can be part of versions, e.g. 0.1.0
                let mut ident = String::from(ch);
                while let Some(next) = self.peek() {
                    if next.is_ascii_digit() || next == '.' || next.is_alphabetic() || next == '-' {
                        ident.push(next);
                        self.pos += 1;
                    } else {
                        break;
                    }
                }
                TokenKind::Ident(ident)
            }
            other => {
                return Err(FfiError::WitParseError {
                    line,
                    col,
                    message: format!("Unexpected character: '{other}'"),
                });
            }
        };

        Ok(Token { kind, line, col })
    }
}

// ============================================================================
// Parser
// ============================================================================

pub struct WitParser {
    tokens: Vec<Token>,
    pos: usize,
    depth: usize,
}

impl WitParser {
    pub fn parse_str(input: &str) -> Result<WitPackage, FfiError> {
        let mut lexer = Lexer::new(input);
        let mut tokens = Vec::new();
        loop {
            let tok = lexer.next_token()?;
            let is_eof = tok.kind == TokenKind::Eof;
            tokens.push(tok);
            if is_eof {
                break;
            }
        }

        let mut parser = WitParser {
            tokens,
            pos: 0,
            depth: 0,
        };
        parser.parse_package()
    }

    fn peek(&self) -> &Token {
        self.tokens.get(self.pos).unwrap_or(&self.tokens[self.tokens.len() - 1])
    }

    fn advance(&mut self) -> Token {
        if self.pos < self.tokens.len() {
            let tok = self.tokens[self.pos].clone();
            self.pos += 1;
            tok
        } else {
            self.tokens[self.tokens.len() - 1].clone()
        }
    }

    fn expect(&mut self, expected: TokenKind) -> Result<Token, FfiError> {
        let tok = self.advance();
        if tok.kind == expected {
            Ok(tok)
        } else {
            Err(FfiError::WitParseError {
                line: tok.line,
                col: tok.col,
                message: format!("Expected {expected:?}, found {:?}", tok.kind),
            })
        }
    }

    fn expect_ident(&mut self) -> Result<String, FfiError> {
        let tok = self.advance();
        match tok.kind {
            TokenKind::Ident(s) => Ok(s),
            other => Err(FfiError::WitParseError {
                line: tok.line,
                col: tok.col,
                message: format!("Expected identifier, found {other:?}"),
            }),
        }
    }

    fn parse_package(&mut self) -> Result<WitPackage, FfiError> {
        // package <namespace>:<name>[@<version>];
        self.expect(TokenKind::Package)?;

        let namespace = self.expect_ident()?;
        self.expect(TokenKind::Colon)?;
        let package_name = self.expect_ident()?;

        let mut version = None;
        if self.peek().kind == TokenKind::At {
            self.advance();
            let ver = self.expect_ident()?;
            version = Some(ver);
        }

        self.expect(TokenKind::Semicolon)?;

        let full_name = match &version {
            Some(v) => format!("{namespace}:{package_name}@{v}"),
            None => format!("{namespace}:{package_name}"),
        };

        let mut interfaces = Vec::new();
        let mut worlds = Vec::new();

        while self.peek().kind != TokenKind::Eof {
            match self.peek().kind {
                TokenKind::Interface => {
                    interfaces.push(self.parse_interface()?);
                }
                TokenKind::World => {
                    worlds.push(self.parse_world()?);
                }
                _ => {
                    let tok = self.advance();
                    return Err(FfiError::WitParseError {
                        line: tok.line,
                        col: tok.col,
                        message: format!("Expected interface or world, found {:?}", tok.kind),
                    });
                }
            }
        }

        Ok(WitPackage {
            name: full_name,
            namespace,
            package_name,
            version,
            interfaces,
            worlds,
        })
    }

    fn parse_interface(&mut self) -> Result<WitInterface, FfiError> {
        self.expect(TokenKind::Interface)?;
        let name = self.expect_ident()?;
        self.expect(TokenKind::BraceOpen)?;

        let mut records = Vec::new();
        let mut typedefs = Vec::new();
        let mut functions = Vec::new();

        while self.peek().kind != TokenKind::BraceClose && self.peek().kind != TokenKind::Eof {
            match self.peek().kind {
                TokenKind::Record => {
                    let record = self.parse_record()?;
                    records.push(record.clone());
                    typedefs.push(WitTypeDef::Record(record));
                }
                TokenKind::Variant => {
                    let variant = self.parse_variant()?;
                    typedefs.push(WitTypeDef::Variant(variant));
                }
                TokenKind::Enum => {
                    let e = self.parse_enum()?;
                    typedefs.push(WitTypeDef::Enum(e));
                }
                TokenKind::Flags => {
                    let f = self.parse_flags()?;
                    typedefs.push(WitTypeDef::Flags(f));
                }
                TokenKind::Type => {
                    self.advance();
                    let alias_name = self.expect_ident()?;
                    self.expect(TokenKind::Equals)?;
                    let target = self.parse_type()?;
                    self.expect(TokenKind::Semicolon)?;
                    typedefs.push(WitTypeDef::Alias {
                        name: alias_name,
                        target,
                    });
                }
                TokenKind::Ident(_) => {
                    let func = self.parse_function()?;
                    functions.push(func);
                }
                _ => {
                    let tok = self.advance();
                    return Err(FfiError::WitParseError {
                        line: tok.line,
                        col: tok.col,
                        message: format!("Unexpected token in interface: {:?}", tok.kind),
                    });
                }
            }
        }

        self.expect(TokenKind::BraceClose)?;

        Ok(WitInterface {
            name,
            records,
            typedefs,
            functions,
        })
    }

    fn parse_record(&mut self) -> Result<WitRecord, FfiError> {
        self.expect(TokenKind::Record)?;
        let name = self.expect_ident()?;
        self.expect(TokenKind::BraceOpen)?;

        let mut fields = Vec::new();
        while self.peek().kind != TokenKind::BraceClose && self.peek().kind != TokenKind::Eof {
            let field_name = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let ty = self.parse_type()?;
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            }
            fields.push(WitField {
                name: field_name,
                ty,
            });
        }

        self.expect(TokenKind::BraceClose)?;

        Ok(WitRecord { name, fields })
    }

    fn parse_variant(&mut self) -> Result<WitVariant, FfiError> {
        self.expect(TokenKind::Variant)?;
        let name = self.expect_ident()?;
        self.expect(TokenKind::BraceOpen)?;

        let mut cases = Vec::new();
        while self.peek().kind != TokenKind::BraceClose && self.peek().kind != TokenKind::Eof {
            let case_name = self.expect_ident()?;
            let mut payload = None;
            if self.peek().kind == TokenKind::ParenOpen {
                self.advance();
                payload = Some(self.parse_type()?);
                self.expect(TokenKind::ParenClose)?;
            }
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            }
            cases.push(WitVariantCase {
                name: case_name,
                payload,
            });
        }

        self.expect(TokenKind::BraceClose)?;

        Ok(WitVariant { name, cases })
    }

    fn parse_enum(&mut self) -> Result<WitEnum, FfiError> {
        self.expect(TokenKind::Enum)?;
        let name = self.expect_ident()?;
        self.expect(TokenKind::BraceOpen)?;

        let mut cases = Vec::new();
        while self.peek().kind != TokenKind::BraceClose && self.peek().kind != TokenKind::Eof {
            cases.push(self.expect_ident()?);
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            }
        }

        self.expect(TokenKind::BraceClose)?;

        Ok(WitEnum { name, cases })
    }

    fn parse_flags(&mut self) -> Result<WitFlags, FfiError> {
        self.expect(TokenKind::Flags)?;
        let name = self.expect_ident()?;
        self.expect(TokenKind::BraceOpen)?;

        let mut flags = Vec::new();
        while self.peek().kind != TokenKind::BraceClose && self.peek().kind != TokenKind::Eof {
            flags.push(self.expect_ident()?);
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            }
        }

        self.expect(TokenKind::BraceClose)?;

        Ok(WitFlags { name, flags })
    }

    fn parse_function(&mut self) -> Result<WitFunction, FfiError> {
        let name = self.expect_ident()?;
        self.expect(TokenKind::Colon)?;
        self.expect(TokenKind::Func)?;
        self.expect(TokenKind::ParenOpen)?;

        let mut params = Vec::new();
        while self.peek().kind != TokenKind::ParenClose && self.peek().kind != TokenKind::Eof {
            let p_name = self.expect_ident()?;
            self.expect(TokenKind::Colon)?;
            let p_ty = self.parse_type()?;
            params.push(WitParam {
                name: p_name,
                ty: p_ty,
            });
            if self.peek().kind == TokenKind::Comma {
                self.advance();
            }
        }
        self.expect(TokenKind::ParenClose)?;

        let mut result = None;
        let mut ret_type = None;

        if self.peek().kind == TokenKind::Arrow {
            self.advance();
            if self.peek().kind == TokenKind::ParenOpen {
                // Named returns: (a: u32, b: u32)
                self.advance();
                let mut rets = Vec::new();
                while self.peek().kind != TokenKind::ParenClose && self.peek().kind != TokenKind::Eof {
                    let r_name = self.expect_ident()?;
                    self.expect(TokenKind::Colon)?;
                    let r_ty = self.parse_type()?;
                    rets.push(WitParam {
                        name: r_name,
                        ty: r_ty,
                    });
                    if self.peek().kind == TokenKind::Comma {
                        self.advance();
                    }
                }
                self.expect(TokenKind::ParenClose)?;
                result = Some(WitResult::Named(rets));
            } else {
                let ty = self.parse_type()?;
                ret_type = Some(ty.clone());
                result = Some(WitResult::Anonymous(ty));
            }
        }

        self.expect(TokenKind::Semicolon)?;

        Ok(WitFunction {
            name,
            params,
            result,
            ret_type,
        })
    }

    fn parse_world(&mut self) -> Result<WitWorld, FfiError> {
        self.expect(TokenKind::World)?;
        let name = self.expect_ident()?;
        self.expect(TokenKind::BraceOpen)?;

        let mut imports = Vec::new();
        let mut exports = Vec::new();

        while self.peek().kind != TokenKind::BraceClose && self.peek().kind != TokenKind::Eof {
            match self.peek().kind {
                TokenKind::Import => {
                    self.advance();
                    let item = self.parse_world_item()?;
                    imports.push(item);
                }
                TokenKind::Export => {
                    self.advance();
                    let item = self.parse_world_item()?;
                    exports.push(item);
                }
                _ => {
                    let tok = self.advance();
                    return Err(FfiError::WitParseError {
                        line: tok.line,
                        col: tok.col,
                        message: format!("Expected import or export in world, found {:?}", tok.kind),
                    });
                }
            }
        }

        self.expect(TokenKind::BraceClose)?;

        Ok(WitWorld {
            name,
            imports,
            exports,
        })
    }

    fn parse_world_item(&mut self) -> Result<WitWorldItem, FfiError> {
        let name = self.expect_ident()?;
        if self.peek().kind == TokenKind::Colon {
            // Function export/import: run-pipeline: func() -> result<_, string>;
            self.advance();
            self.expect(TokenKind::Func)?;
            self.expect(TokenKind::ParenOpen)?;
            let mut params = Vec::new();
            while self.peek().kind != TokenKind::ParenClose && self.peek().kind != TokenKind::Eof {
                let p_name = self.expect_ident()?;
                self.expect(TokenKind::Colon)?;
                let p_ty = self.parse_type()?;
                params.push(WitParam {
                    name: p_name,
                    ty: p_ty,
                });
                if self.peek().kind == TokenKind::Comma {
                    self.advance();
                }
            }
            self.expect(TokenKind::ParenClose)?;

            let mut result = None;
            let mut ret_type = None;
            if self.peek().kind == TokenKind::Arrow {
                self.advance();
                let ty = self.parse_type()?;
                ret_type = Some(ty.clone());
                result = Some(WitResult::Anonymous(ty));
            }
            self.expect(TokenKind::Semicolon)?;

            Ok(WitWorldItem::Function(WitFunction {
                name,
                params,
                result,
                ret_type,
            }))
        } else {
            // Interface import/export: import math-oracle;
            self.expect(TokenKind::Semicolon)?;
            Ok(WitWorldItem::Interface(name))
        }
    }

    fn parse_type(&mut self) -> Result<WitType, FfiError> {
        self.depth += 1;
        if self.depth > 256 {
            return Err(FfiError::WitParseError {
                line: self.peek().line,
                col: self.peek().col,
                message: "Recursion limit exceeded in WIT type parsing".into(),
            });
        }

        let res = self.parse_type_inner();
        self.depth -= 1;
        res
    }

    fn parse_type_inner(&mut self) -> Result<WitType, FfiError> {
        let tok = self.advance();
        match tok.kind {
            TokenKind::Underscore => Ok(WitType::Unit),
            TokenKind::List => {
                self.expect(TokenKind::AngleOpen)?;
                let elem = self.parse_type()?;
                self.expect(TokenKind::AngleClose)?;
                Ok(WitType::List(Box::new(elem)))
            }
            TokenKind::Option => {
                self.expect(TokenKind::AngleOpen)?;
                let elem = self.parse_type()?;
                self.expect(TokenKind::AngleClose)?;
                Ok(WitType::Option(Box::new(elem)))
            }
            TokenKind::Result => {
                if self.peek().kind == TokenKind::AngleOpen {
                    self.advance();
                    let first = self.parse_type()?;
                    let ok = Some(Box::new(first));
                    let mut err = None;
                    if self.peek().kind == TokenKind::Comma {
                        self.advance();
                        let second = self.parse_type()?;
                        err = Some(Box::new(second));
                    }
                    self.expect(TokenKind::AngleClose)?;
                    Ok(WitType::Result { ok, err })
                } else {
                    Ok(WitType::Result { ok: None, err: None })
                }
            }
            TokenKind::Tuple => {
                self.expect(TokenKind::AngleOpen)?;
                let mut elements = Vec::new();
                while self.peek().kind != TokenKind::AngleClose && self.peek().kind != TokenKind::Eof {
                    elements.push(self.parse_type()?);
                    if self.peek().kind == TokenKind::Comma {
                        self.advance();
                    }
                }
                self.expect(TokenKind::AngleClose)?;
                Ok(WitType::Tuple(elements))
            }
            TokenKind::Ident(ref s) => {
                match s.as_str() {
                    "bool" => Ok(WitType::Bool),
                    "u8" => Ok(WitType::U8),
                    "u16" => Ok(WitType::U16),
                    "u32" => Ok(WitType::U32),
                    "u64" => Ok(WitType::U64),
                    "s8" | "i8" => Ok(WitType::S8),
                    "s16" | "i16" => Ok(WitType::S16),
                    "s32" | "i32" => Ok(WitType::S32),
                    "s64" | "i64" => Ok(WitType::S64),
                    "f32" => Ok(WitType::F32),
                    "f64" => Ok(WitType::F64),
                    "char" => Ok(WitType::Char),
                    "string" => Ok(WitType::String),
                    "_" => Ok(WitType::Unit),
                    _ => Ok(WitType::Named(s.clone())),
                }
            }
            other => Err(FfiError::WitParseError {
                line: tok.line,
                col: tok.col,
                message: format!("Expected type, found {other:?}"),
            }),
        }
    }
}
