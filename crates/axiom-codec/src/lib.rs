#![forbid(unsafe_code)]
#![allow(clippy::result_large_err)]

pub mod binwire;
pub mod cnf_format;
pub mod diagnostic;
pub mod isomorphism;
pub mod lexer;
pub mod monomorphize;
pub mod parser;
pub mod v70;
pub mod wire;

pub use binwire::{
    decode_binwire, encode_binwire, encode_binwire_v04, encode_binwire_v05, wire_module_uses_v04,
    wire_module_uses_v05, BINWIRE_MAGIC, BINWIRE_VERSION_MINOR_V04, BINWIRE_VERSION_MINOR_V05,
    HEADER_SIZE,
};
pub use cnf_format::{format_cnf, sort_declarations_cnf};
pub use diagnostic::{DiagnosticGraph, Severity, SourceSpan};
pub use isomorphism::{
    lift_expr, lower_expr, surface_to_wire, wire_to_surface, LexicalEnv,
};
pub use lexer::{tokenize, Lexer, Token, TokenKind};
pub use monomorphize::{monomorphize_surface_module, MAX_MONOMORPH_DEPTH};
pub use parser::{
    parse_surface, Parser, SurfaceDecl, SurfaceExpr, SurfaceFunc, SurfaceMatchArm, SurfaceModule,
    SurfaceParam, SurfacePattern, SurfaceVariant, DEFAULT_MAX_RECURSION_DEPTH,
};
pub use v70::{
    is_cap_type, is_mut_vec_type, is_owned_collection_type, is_str_intrinsic, is_str_type,
    is_v70_intrinsic, is_v70_intrinsic_borrowed_arg, is_v70_intrinsic_non_consuming_arg,
    is_vec_intrinsic, is_vec_mut_intrinsic, is_vec_read_intrinsic, is_vec_type,
    is_wasi_io_intrinsic, lookup_v70_intrinsic, parse_cap_type, parse_vec_type,
    resolve_v70_intrinsic_ret_type, type_uses_v70_features, wasi_intrinsic_required_effect,
    ParamPassMode, V70IntrinsicKind, V70IntrinsicSpec, ALL_V70_INTRINSICS, STR_INTRINSICS,
    V70_CANONICAL_CAPABILITIES, V70_INTRINSIC_SPECS, V70_SINGLE_TOKEN_LEXEMES, VEC_INTRINSICS,
    VEC_PRIMITIVE_ELEM_TYPES, WASI_IO_INTRINSICS,
};
pub use wire::{
    format_expr_sexpr, format_generic_header, format_wire_sexpr, parse_wire_expr,
    parse_wire_module, parse_wire_sexpr, split_generic_header, SExpr, WireDecl, WireExpr,
    WireFunc, WireModule, MAX_SEXPR_DEPTH,
};
