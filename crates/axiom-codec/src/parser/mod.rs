#![forbid(unsafe_code)]

pub mod parse;
pub mod surface;

pub use parse::{Parser, DEFAULT_MAX_RECURSION_DEPTH};
pub use surface::{
    SurfaceDecl, SurfaceExpr, SurfaceFunc, SurfaceMatchArm, SurfaceModule, SurfaceParam,
    SurfacePattern, SurfaceVariant,
};

use crate::diagnostic::DiagnosticGraph;
use crate::lexer::tokenize;

/// Parses an AXIOM-Surface source string into a SurfaceModule or structured DiagnosticGraph error
pub fn parse_surface(src: &str) -> Result<SurfaceModule, DiagnosticGraph> {
    let tokens = tokenize(src)?;
    let mut parser = Parser::new(tokens);
    parser.parse_module()
}
