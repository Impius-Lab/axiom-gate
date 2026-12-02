#![forbid(unsafe_code)]

pub mod ast;
pub mod sexpr;

pub use ast::{
    format_generic_header, split_generic_header, WireDecl, WireExpr, WireFunc, WireModule,
};
pub use sexpr::{
    format_expr_sexpr, format_wire_sexpr, parse_wire_expr, parse_wire_module, parse_wire_sexpr,
    SExpr, MAX_SEXPR_DEPTH,
};
