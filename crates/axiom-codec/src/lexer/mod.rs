#![forbid(unsafe_code)]

pub mod lex;
pub mod token;

pub use lex::Lexer;
pub use token::{Token, TokenKind};

/// Tokenizes an AXIOM-Surface source string into tokens or a structured DiagnosticGraph error
pub fn tokenize(src: &str) -> Result<Vec<Token>, crate::diagnostic::DiagnosticGraph> {
    let mut lexer = Lexer::new(src);
    lexer.tokenize()
}
