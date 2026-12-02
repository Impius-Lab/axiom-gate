#![forbid(unsafe_code)]

use super::token::{Token, TokenKind};
use crate::diagnostic::{DiagnosticGraph, SourceSpan};

pub struct Lexer<'a> {
    _src: &'a str,
    chars: Vec<(usize, char)>,
    cursor: usize,
    line: u32,
    col: u32,
}

impl<'a> Lexer<'a> {
    pub fn new(src: &'a str) -> Self {
        let chars: Vec<(usize, char)> = src.char_indices().collect();
        Self {
            _src: src,
            chars,
            cursor: 0,
            line: 1,
            col: 1,
        }
    }

    pub fn tokenize(&mut self) -> Result<Vec<Token>, DiagnosticGraph> {
        let mut tokens = Vec::new();

        while let Some(ch) = self.peek_char() {
            // 1. Skip whitespace
            if ch.is_whitespace() {
                self.advance();
                continue;
            }

            // 2. Skip comments
            if ch == '#' || (ch == '/' && self.peek_next_char() == Some('/')) {
                self.skip_line();
                continue;
            }

            let start_line = self.line;
            let start_col = self.col;

            // 3. Multi-character delimiters / operators
            if ch == '-' && self.peek_next_char() == Some('>') {
                self.advance();
                self.advance();
                tokens.push(Token {
                    kind: TokenKind::Arrow,
                    span: SourceSpan {
                        start_line,
                        start_col,
                        end_line: self.line,
                        end_col: self.col,
                    },
                });
                continue;
            }

            if ch == '=' && self.peek_next_char() == Some('>') {
                self.advance();
                self.advance();
                tokens.push(Token {
                    kind: TokenKind::FatArrow,
                    span: SourceSpan {
                        start_line,
                        start_col,
                        end_line: self.line,
                        end_col: self.col,
                    },
                });
                continue;
            }

            if ch == '=' && self.peek_next_char() == Some('=') {
                self.advance();
                self.advance();
                tokens.push(Token {
                    kind: TokenKind::Eq,
                    span: SourceSpan {
                        start_line,
                        start_col,
                        end_line: self.line,
                        end_col: self.col,
                    },
                });
                continue;
            }

            if ch == '!' && self.peek_next_char() == Some('=') {
                self.advance();
                self.advance();
                tokens.push(Token {
                    kind: TokenKind::Neq,
                    span: SourceSpan {
                        start_line,
                        start_col,
                        end_line: self.line,
                        end_col: self.col,
                    },
                });
                continue;
            }

            if ch == '<' && self.peek_next_char() == Some('=') {
                self.advance();
                self.advance();
                tokens.push(Token {
                    kind: TokenKind::Le,
                    span: SourceSpan {
                        start_line,
                        start_col,
                        end_line: self.line,
                        end_col: self.col,
                    },
                });
                continue;
            }

            if ch == '>' && self.peek_next_char() == Some('=') {
                self.advance();
                self.advance();
                tokens.push(Token {
                    kind: TokenKind::Ge,
                    span: SourceSpan {
                        start_line,
                        start_col,
                        end_line: self.line,
                        end_col: self.col,
                    },
                });
                continue;
            }

            if ch == '&' && self.peek_next_char() == Some('&') {
                self.advance();
                self.advance();
                tokens.push(Token {
                    kind: TokenKind::AndAnd,
                    span: SourceSpan {
                        start_line,
                        start_col,
                        end_line: self.line,
                        end_col: self.col,
                    },
                });
                continue;
            }

            if ch == '|' && self.peek_next_char() == Some('|') {
                self.advance();
                self.advance();
                tokens.push(Token {
                    kind: TokenKind::OrOr,
                    span: SourceSpan {
                        start_line,
                        start_col,
                        end_line: self.line,
                        end_col: self.col,
                    },
                });
                continue;
            }

            // 4. Single-character delimiters
            let single_kind = match ch {
                '(' => Some(TokenKind::LParen),
                ')' => Some(TokenKind::RParen),
                '{' => Some(TokenKind::LBrace),
                '}' => Some(TokenKind::RBrace),
                '[' => Some(TokenKind::LBracket),
                ']' => Some(TokenKind::RBracket),
                ',' => Some(TokenKind::Comma),
                ':' => Some(TokenKind::Colon),
                ';' => Some(TokenKind::Semicolon),
                '.' => Some(TokenKind::Dot),
                '=' => Some(TokenKind::Assign),
                '<' => Some(TokenKind::Lt),
                '>' => Some(TokenKind::Gt),
                '+' => Some(TokenKind::Plus),
                '-' => Some(TokenKind::Minus),
                '*' => Some(TokenKind::Star),
                '/' => Some(TokenKind::Slash),
                '%' => Some(TokenKind::Percent),
                '&' => Some(TokenKind::Amp),
                '|' => Some(TokenKind::Pipe),
                '^' => Some(TokenKind::Caret),
                '!' => Some(TokenKind::Bang),
                '@' => Some(TokenKind::At),
                _ => None,
            };

            if let Some(kind) = single_kind {
                self.advance();
                tokens.push(Token {
                    kind,
                    span: SourceSpan {
                        start_line,
                        start_col,
                        end_line: self.line,
                        end_col: self.col,
                    },
                });
                continue;
            }

            // 5. String Literals
            if ch == '"' {
                let s = self.read_string(start_line, start_col)?;
                tokens.push(Token {
                    kind: TokenKind::StringLit(s),
                    span: SourceSpan {
                        start_line,
                        start_col,
                        end_line: self.line,
                        end_col: self.col,
                    },
                });
                continue;
            }

            // 6. Number Literals
            if ch.is_ascii_digit() {
                let num_token = self.read_number(start_line, start_col)?;
                tokens.push(num_token);
                continue;
            }

            // 7. Identifiers and Keywords
            if ch.is_ascii_alphabetic() || ch == '_' {
                let ident = self.read_ident();
                let kind = match ident.as_str() {
                    "mod" => TokenKind::KwMod,
                    "fn" => TokenKind::KwFn,
                    "let" => TokenKind::KwLet,
                    "mut" => TokenKind::KwMut,
                    "type" => TokenKind::KwType,
                    "eff" => TokenKind::KwEff,
                    "with" => TokenKind::KwWith,
                    "pure" => TokenKind::KwPure,
                    "req" => TokenKind::KwReq,
                    "ens" => TokenKind::KwEns,
                    "ret" => TokenKind::KwRet,
                    "if" => TokenKind::KwIf,
                    "then" => TokenKind::KwThen,
                    "else" => TokenKind::KwElse,
                    "match" => TokenKind::KwMatch,
                    "case" => TokenKind::KwCase,
                    "loop" => TokenKind::KwLoop,
                    "end" => TokenKind::KwEnd,
                    "reg" => TokenKind::KwReg,
                    "mutual" => TokenKind::KwMutual,
                    "use" => TokenKind::KwUse,

                    "u8" => TokenKind::TyU8,
                    "u16" => TokenKind::TyU16,
                    "u32" => TokenKind::TyU32,
                    "u64" => TokenKind::TyU64,
                    "i8" => TokenKind::TyI8,
                    "i16" => TokenKind::TyI16,
                    "i32" => TokenKind::TyI32,
                    "i64" => TokenKind::TyI64,
                    "f32" => TokenKind::TyF32,
                    "f64" => TokenKind::TyF64,
                    "bool" => TokenKind::TyBool,
                    "unit" => TokenKind::TyUnit,

                    "true" => TokenKind::Bool(true),
                    "false" => TokenKind::Bool(false),

                    _ => TokenKind::Ident(ident),
                };

                tokens.push(Token {
                    kind,
                    span: SourceSpan {
                        start_line,
                        start_col,
                        end_line: self.line,
                        end_col: self.col,
                    },
                });
                continue;
            }

            // Unexpected token -> emit DiagnosticGraph
            let span = SourceSpan {
                start_line,
                start_col,
                end_line: self.line,
                end_col: self.col + 1,
            };
            return Err(DiagnosticGraph::error(
                "E0101_UNEXPECTED_TOKEN",
                format!("Unexpected character '{ch}'"),
                span,
                Some("Check for valid AXIOM syntax delimiters or identifiers.".into()),
            ));
        }

        tokens.push(Token {
            kind: TokenKind::Eof,
            span: SourceSpan {
                start_line: self.line,
                start_col: self.col,
                end_line: self.line,
                end_col: self.col,
            },
        });

        Ok(tokens)
    }

    fn peek_char(&self) -> Option<char> {
        self.chars.get(self.cursor).map(|&(_, c)| c)
    }

    fn peek_next_char(&self) -> Option<char> {
        self.chars.get(self.cursor + 1).map(|&(_, c)| c)
    }

    fn advance(&mut self) -> Option<char> {
        if let Some(&(_, c)) = self.chars.get(self.cursor) {
            self.cursor += 1;
            if c == '\n' {
                self.line += 1;
                self.col = 1;
            } else {
                self.col += 1;
            }
            Some(c)
        } else {
            None
        }
    }

    fn skip_line(&mut self) {
        while let Some(c) = self.peek_char() {
            self.advance();
            if c == '\n' {
                break;
            }
        }
    }

    fn read_ident(&mut self) -> String {
        let mut s = String::new();
        while let Some(c) = self.peek_char() {
            if c.is_ascii_alphanumeric() || c == '_' {
                s.push(c);
                self.advance();
            } else {
                break;
            }
        }
        s
    }

    fn read_number(&mut self, start_line: u32, start_col: u32) -> Result<Token, DiagnosticGraph> {
        let mut s = String::new();
        let mut is_float = false;

        if self.peek_char() == Some('0') && self.peek_next_char() == Some('x') {
            s.push(self.advance().unwrap());
            s.push(self.advance().unwrap());
            while let Some(c) = self.peek_char() {
                if c.is_ascii_hexdigit() {
                    s.push(c);
                    self.advance();
                } else {
                    break;
                }
            }
            let hex_clean = &s[2..];
            let val = u64::from_str_radix(hex_clean, 16).map_err(|e| {
                DiagnosticGraph::error(
                    "E0102_INVALID_LITERAL",
                    format!("Invalid hex literal {s}: {e}"),
                    SourceSpan {
                        start_line,
                        start_col,
                        end_line: self.line,
                        end_col: self.col,
                    },
                    None,
                )
            })?;
            return Ok(Token {
                kind: TokenKind::Int(val),
                span: SourceSpan {
                    start_line,
                    start_col,
                    end_line: self.line,
                    end_col: self.col,
                },
            });
        }

        let mut seen_dot = false;
        while let Some(c) = self.peek_char() {
            if c.is_ascii_digit() {
                s.push(c);
                self.advance();
            } else if c == '.'
                && !seen_dot
                && self.peek_next_char().is_some_and(|nc| nc.is_ascii_digit())
            {
                is_float = true;
                seen_dot = true;
                s.push(c);
                self.advance();
            } else {
                break;
            }
        }

        if matches!(self.peek_char(), Some('e' | 'E')) {
            let exp_starts_digit = self
                .peek_next_char()
                .is_some_and(|c| c.is_ascii_digit());
            let exp_starts_signed_digit = matches!(self.peek_next_char(), Some('+' | '-'))
                && self
                    .chars
                    .get(self.cursor + 2)
                    .is_some_and(|(_, c)| c.is_ascii_digit());
            if exp_starts_digit || exp_starts_signed_digit {
                is_float = true;
                if let Some(ec) = self.advance() {
                    s.push(ec);
                }
                if matches!(self.peek_char(), Some('+' | '-')) {
                    if let Some(sc) = self.advance() {
                        s.push(sc);
                    }
                }
                while let Some(dc) = self.peek_char() {
                    if dc.is_ascii_digit() {
                        s.push(dc);
                        self.advance();
                    } else {
                        break;
                    }
                }
            }
        }

        let span = SourceSpan {
            start_line,
            start_col,
            end_line: self.line,
            end_col: self.col,
        };

        if is_float {
            let f: f64 = s.parse().map_err(|e| {
                DiagnosticGraph::error(
                    "E0102_INVALID_LITERAL",
                    format!("Invalid float {s}: {e}"),
                    span.clone(),
                    None,
                )
            })?;
            Ok(Token {
                kind: TokenKind::FloatBits(f.to_bits()),
                span,
            })
        } else {
            let n: u64 = s.parse().map_err(|e| {
                DiagnosticGraph::error(
                    "E0102_INVALID_LITERAL",
                    format!("Invalid integer {s}: {e}"),
                    span.clone(),
                    None,
                )
            })?;
            Ok(Token {
                kind: TokenKind::Int(n),
                span,
            })
        }
    }

    fn read_string(&mut self, start_line: u32, start_col: u32) -> Result<String, DiagnosticGraph> {
        self.advance(); // consume opening '"'
        let mut s = String::new();
        while let Some(c) = self.peek_char() {
            if c == '"' {
                self.advance(); // consume closing '"'
                return Ok(s);
            } else if c == '\\' {
                self.advance();
                match self.advance() {
                    Some('n') => s.push('\n'),
                    Some('t') => s.push('\t'),
                    Some('r') => s.push('\r'),
                    Some('\\') => s.push('\\'),
                    Some('"') => s.push('"'),
                    Some(other) => s.push(other),
                    None => break,
                }
            } else {
                s.push(c);
                self.advance();
            }
        }

        Err(DiagnosticGraph::error(
            "E0100_UNEXPECTED_EOF",
            "Unterminated string literal",
            SourceSpan {
                start_line,
                start_col,
                end_line: self.line,
                end_col: self.col,
            },
            Some("Add a closing quote '\"' to the string literal.".into()),
        ))
    }
}
