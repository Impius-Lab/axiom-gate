#![forbid(unsafe_code)]

//! AXIOM `v7.0` Core Type & Intrinsic Registry (`Vec<T>`, `Str`, `Cap<"...">`, 27 intrinsics).
//!
//! Single source of truth shared across `axiom-codec`, `axiom-perceus`, `axiom-runtime`,
//! and Wave 1B (`axiom-verify`, `axiom-mlir`, `axiom-cli`).

use crate::wire::ast::split_generic_header;

/// Canonical single-token `v7.0` surface lexemes verified to remain 1 token (`SFR <= 1.10`)
/// in `o200k_base` and `cl100k_base`.
pub const V70_SINGLE_TOKEN_LEXEMES: &[&str] = &["Vec", "Str", "Cap", "fs", "net", "http", "io", "clock"];

/// Canonical primitive element types directly supported by `Vec<T>` (alongside concrete `TypeDef` structs).
pub const VEC_PRIMITIVE_ELEM_TYPES: &[&str] = &["u8", "u32", "u64", "i64", "f32", "f64", "bool"];

/// Canonical `v7.0` WASI 0.2 capability labels for `Cap<"...">`.
pub const V70_CANONICAL_CAPABILITIES: &[&str] = &["fs.read", "fs.write", "net.http", "io", "clock"];

/// The 10 canonical `Vec<T>` intrinsics.
pub const VEC_INTRINSICS: &[&str] = &[
    "vec_new",
    "vec_len",
    "vec_cap",
    "vec_push",
    "vec_pop",
    "vec_get",
    "vec_set",
    "vec_clear",
    "vec_reserve",
    "vec_as_slice",
];

/// The 10 canonical `Str` intrinsics.
pub const STR_INTRINSICS: &[&str] = &[
    "str_from_utf8",
    "str_len",
    "str_byte_at",
    "str_eq",
    "str_concat",
    "str_slice",
    "str_find",
    "str_starts_with",
    "str_parse_u64",
    "str_from_u64",
];

/// The 7 canonical WASI 0.2 capability I/O intrinsics.
pub const WASI_IO_INTRINSICS: &[&str] = &[
    "fs_read_str",
    "fs_write_str",
    "http_get",
    "http_post",
    "io_print",
    "io_read_line",
    "clock_now_ms",
];

/// All 27 canonical `v7.0` intrinsics (`10 Vec + 10 Str + 7 WASI I/O`).
pub const ALL_V70_INTRINSICS: &[&str] = &[
    // 10 Vec<T>
    "vec_new",
    "vec_len",
    "vec_cap",
    "vec_push",
    "vec_pop",
    "vec_get",
    "vec_set",
    "vec_clear",
    "vec_reserve",
    "vec_as_slice",
    // 10 Str
    "str_from_utf8",
    "str_len",
    "str_byte_at",
    "str_eq",
    "str_concat",
    "str_slice",
    "str_find",
    "str_starts_with",
    "str_parse_u64",
    "str_from_u64",
    // 7 WASI 0.2 Capability I/O
    "fs_read_str",
    "fs_write_str",
    "http_get",
    "http_post",
    "io_print",
    "io_read_line",
    "clock_now_ms",
];

/// High-level category of a `v7.0` built-in intrinsic.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum V70IntrinsicKind {
    Vec,
    Str,
    WasiIo,
}

/// Ownership / mutability passing mode for a single intrinsic parameter.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum ParamPassMode {
    /// Read-only borrowed argument (`@borrow`, `0` RC delta).
    BorrowRead,
    /// Exclusive mutable in-place borrow (`mut Vec<T>`, `0` RC delta, requires MVS exclusivity).
    MutInPlace,
    /// Ownership-consuming argument (e.g. `vec_push` element or `str_concat` LHS for FBIP reuse).
    OwnedConsume,
    /// Scalar primitive value (`0` RC delta).
    ScalarValue,
}

/// Canonical static metadata descriptor for each of the 27 `v7.0` intrinsics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct V70IntrinsicSpec {
    pub name: &'static str,
    pub kind: V70IntrinsicKind,
    pub arity: usize,
    pub accepts_type_arg: bool,
    pub requires_type_arg_or_infer: bool,
    pub param_modes: &'static [ParamPassMode],
    /// Required privileged WASI 0.2 effect label (`None` for pure/local-alloc `Vec`/`Str` ops).
    pub required_effect: Option<&'static str>,
    /// Required `Cap<"...">` label at `arg[0]` (`None` for non-WASI ops).
    pub required_cap: Option<&'static str>,
    /// Canonical return type template (`T`, `Vec<T>`, `Option<T>`, `&[T]`, `Str`, `Result<Str, u64>`, etc.).
    pub ret_type_template: &'static str,
}

const MODE_SCALAR1: &[ParamPassMode] = &[ParamPassMode::ScalarValue];
const MODE_BORROW1: &[ParamPassMode] = &[ParamPassMode::BorrowRead];
const MODE_BORROW2: &[ParamPassMode] = &[ParamPassMode::BorrowRead, ParamPassMode::BorrowRead];
const MODE_BORROW3: &[ParamPassMode] = &[
    ParamPassMode::BorrowRead,
    ParamPassMode::BorrowRead,
    ParamPassMode::BorrowRead,
];
const MODE_BORROW_SCALAR: &[ParamPassMode] = &[ParamPassMode::BorrowRead, ParamPassMode::ScalarValue];
const MODE_BORROW_SCALAR2: &[ParamPassMode] = &[
    ParamPassMode::BorrowRead,
    ParamPassMode::ScalarValue,
    ParamPassMode::ScalarValue,
];
const MODE_MUT1: &[ParamPassMode] = &[ParamPassMode::MutInPlace];
const MODE_MUT_OWNED: &[ParamPassMode] = &[ParamPassMode::MutInPlace, ParamPassMode::OwnedConsume];
const MODE_MUT_SCALAR: &[ParamPassMode] = &[ParamPassMode::MutInPlace, ParamPassMode::ScalarValue];
const MODE_MUT_SCALAR_OWNED: &[ParamPassMode] = &[
    ParamPassMode::MutInPlace,
    ParamPassMode::ScalarValue,
    ParamPassMode::OwnedConsume,
];
const MODE_OWNED_BORROW: &[ParamPassMode] = &[ParamPassMode::OwnedConsume, ParamPassMode::BorrowRead];

/// Full static table of all 27 canonical `v7.0` intrinsic specifications.
pub const V70_INTRINSIC_SPECS: &[V70IntrinsicSpec] = &[
    // --- 10 Vec<T> intrinsics ---
    V70IntrinsicSpec {
        name: "vec_new",
        kind: V70IntrinsicKind::Vec,
        arity: 1,
        accepts_type_arg: true,
        requires_type_arg_or_infer: true,
        param_modes: MODE_SCALAR1,
        required_effect: None,
        required_cap: None,
        ret_type_template: "Vec<T>",
    },
    V70IntrinsicSpec {
        name: "vec_len",
        kind: V70IntrinsicKind::Vec,
        arity: 1,
        accepts_type_arg: true,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW1,
        required_effect: None,
        required_cap: None,
        ret_type_template: "u64",
    },
    V70IntrinsicSpec {
        name: "vec_cap",
        kind: V70IntrinsicKind::Vec,
        arity: 1,
        accepts_type_arg: true,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW1,
        required_effect: None,
        required_cap: None,
        ret_type_template: "u64",
    },
    V70IntrinsicSpec {
        name: "vec_push",
        kind: V70IntrinsicKind::Vec,
        arity: 2,
        accepts_type_arg: true,
        requires_type_arg_or_infer: false,
        param_modes: MODE_MUT_OWNED,
        required_effect: None,
        required_cap: None,
        ret_type_template: "u64",
    },
    V70IntrinsicSpec {
        name: "vec_pop",
        kind: V70IntrinsicKind::Vec,
        arity: 1,
        accepts_type_arg: true,
        requires_type_arg_or_infer: false,
        param_modes: MODE_MUT1,
        required_effect: None,
        required_cap: None,
        ret_type_template: "Option<T>",
    },
    V70IntrinsicSpec {
        name: "vec_get",
        kind: V70IntrinsicKind::Vec,
        arity: 2,
        accepts_type_arg: true,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW_SCALAR,
        required_effect: None,
        required_cap: None,
        ret_type_template: "T",
    },
    V70IntrinsicSpec {
        name: "vec_set",
        kind: V70IntrinsicKind::Vec,
        arity: 3,
        accepts_type_arg: true,
        requires_type_arg_or_infer: false,
        param_modes: MODE_MUT_SCALAR_OWNED,
        required_effect: None,
        required_cap: None,
        ret_type_template: "u64",
    },
    V70IntrinsicSpec {
        name: "vec_clear",
        kind: V70IntrinsicKind::Vec,
        arity: 1,
        accepts_type_arg: true,
        requires_type_arg_or_infer: false,
        param_modes: MODE_MUT1,
        required_effect: None,
        required_cap: None,
        ret_type_template: "u64",
    },
    V70IntrinsicSpec {
        name: "vec_reserve",
        kind: V70IntrinsicKind::Vec,
        arity: 2,
        accepts_type_arg: true,
        requires_type_arg_or_infer: false,
        param_modes: MODE_MUT_SCALAR,
        required_effect: None,
        required_cap: None,
        ret_type_template: "u64",
    },
    V70IntrinsicSpec {
        name: "vec_as_slice",
        kind: V70IntrinsicKind::Vec,
        arity: 1,
        accepts_type_arg: true,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW1,
        required_effect: None,
        required_cap: None,
        ret_type_template: "&[T]",
    },
    // --- 10 Str intrinsics ---
    V70IntrinsicSpec {
        name: "str_from_utf8",
        kind: V70IntrinsicKind::Str,
        arity: 1,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW1,
        required_effect: None,
        required_cap: None,
        ret_type_template: "Result<Str, u64>",
    },
    V70IntrinsicSpec {
        name: "str_len",
        kind: V70IntrinsicKind::Str,
        arity: 1,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW1,
        required_effect: None,
        required_cap: None,
        ret_type_template: "u64",
    },
    V70IntrinsicSpec {
        name: "str_byte_at",
        kind: V70IntrinsicKind::Str,
        arity: 2,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW_SCALAR,
        required_effect: None,
        required_cap: None,
        ret_type_template: "u8",
    },
    V70IntrinsicSpec {
        name: "str_eq",
        kind: V70IntrinsicKind::Str,
        arity: 2,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW2,
        required_effect: None,
        required_cap: None,
        ret_type_template: "bool",
    },
    V70IntrinsicSpec {
        name: "str_concat",
        kind: V70IntrinsicKind::Str,
        arity: 2,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_OWNED_BORROW,
        required_effect: None,
        required_cap: None,
        ret_type_template: "Str",
    },
    V70IntrinsicSpec {
        name: "str_slice",
        kind: V70IntrinsicKind::Str,
        arity: 3,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW_SCALAR2,
        required_effect: None,
        required_cap: None,
        ret_type_template: "Str",
    },
    V70IntrinsicSpec {
        name: "str_find",
        kind: V70IntrinsicKind::Str,
        arity: 2,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW2,
        required_effect: None,
        required_cap: None,
        ret_type_template: "Option<u64>",
    },
    V70IntrinsicSpec {
        name: "str_starts_with",
        kind: V70IntrinsicKind::Str,
        arity: 2,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW2,
        required_effect: None,
        required_cap: None,
        ret_type_template: "bool",
    },
    V70IntrinsicSpec {
        name: "str_parse_u64",
        kind: V70IntrinsicKind::Str,
        arity: 1,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW1,
        required_effect: None,
        required_cap: None,
        ret_type_template: "Result<u64, u64>",
    },
    V70IntrinsicSpec {
        name: "str_from_u64",
        kind: V70IntrinsicKind::Str,
        arity: 1,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_SCALAR1,
        required_effect: None,
        required_cap: None,
        ret_type_template: "Str",
    },
    // --- 7 WASI 0.2 Capability I/O intrinsics ---
    V70IntrinsicSpec {
        name: "fs_read_str",
        kind: V70IntrinsicKind::WasiIo,
        arity: 2,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW2,
        required_effect: Some("fs.read"),
        required_cap: Some("fs.read"),
        ret_type_template: "Result<Str, u64>",
    },
    V70IntrinsicSpec {
        name: "fs_write_str",
        kind: V70IntrinsicKind::WasiIo,
        arity: 3,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW3,
        required_effect: Some("fs.write"),
        required_cap: Some("fs.write"),
        ret_type_template: "Result<u64, u64>",
    },
    V70IntrinsicSpec {
        name: "http_get",
        kind: V70IntrinsicKind::WasiIo,
        arity: 2,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW2,
        required_effect: Some("net.http"),
        required_cap: Some("net.http"),
        ret_type_template: "Result<Str, u64>",
    },
    V70IntrinsicSpec {
        name: "http_post",
        kind: V70IntrinsicKind::WasiIo,
        arity: 3,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW3,
        required_effect: Some("net.http"),
        required_cap: Some("net.http"),
        ret_type_template: "Result<Str, u64>",
    },
    V70IntrinsicSpec {
        name: "io_print",
        kind: V70IntrinsicKind::WasiIo,
        arity: 2,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW2,
        required_effect: Some("io"),
        required_cap: Some("io"),
        ret_type_template: "u64",
    },
    V70IntrinsicSpec {
        name: "io_read_line",
        kind: V70IntrinsicKind::WasiIo,
        arity: 1,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW1,
        required_effect: Some("io"),
        required_cap: Some("io"),
        ret_type_template: "Result<Str, u64>",
    },
    V70IntrinsicSpec {
        name: "clock_now_ms",
        kind: V70IntrinsicKind::WasiIo,
        arity: 1,
        accepts_type_arg: false,
        requires_type_arg_or_infer: false,
        param_modes: MODE_BORROW1,
        required_effect: Some("clock"),
        required_cap: Some("clock"),
        ret_type_template: "u64",
    },
];

/// Strips leading `"mut "` and trailing `"@ <region>"` qualifiers from a type string.
pub fn strip_mut_and_region(ty: &str) -> &str {
    let without_reg = ty.split('@').next().unwrap_or(ty).trim();
    without_reg
        .strip_prefix("mut ")
        .map(str::trim)
        .unwrap_or(without_reg)
}

/// Returns `true` if `ty` carries a leading `mut ` qualifier (e.g. `mut Vec<u64>`).
pub fn has_mut_qualifier(ty: &str) -> bool {
    let without_reg = ty.split('@').next().unwrap_or(ty).trim();
    without_reg.starts_with("mut ")
}

/// Parses a canonical `Vec<T>` (or `mut Vec<T>`, `Vec<T> @ r`) type, returning `Some((is_mut, elem_ty))`.
pub fn parse_vec_type(ty: &str) -> Option<(bool, String)> {
    let is_mut = has_mut_qualifier(ty);
    let core = strip_mut_and_region(ty);
    let (base, args) = split_generic_header(core);
    if base == "Vec" && args.len() == 1 {
        Some((is_mut, args[0].clone()))
    } else {
        None
    }
}

/// Returns `true` if `ty` is a `Vec<T>` type (with optional `mut` / `@ r` qualifiers).
pub fn is_vec_type(ty: &str) -> bool {
    parse_vec_type(ty).is_some()
}

/// Returns `true` if `ty` is a `mut Vec<T>` parameter type.
pub fn is_mut_vec_type(ty: &str) -> bool {
    matches!(parse_vec_type(ty), Some((true, _)))
}

/// Returns `true` if `elem` is one of the supported primitive scalar `Vec<T>` element types.
pub fn is_vec_primitive_elem(elem: &str) -> bool {
    VEC_PRIMITIVE_ELEM_TYPES.contains(&elem.trim())
}

/// Returns `true` if `ty` is the verified UTF-8 owned string type `Str` (with optional `mut` / `@ r`).
pub fn is_str_type(ty: &str) -> bool {
    strip_mut_and_region(ty) == "Str"
}

/// Returns `true` if `ty` is a `v7.0` owned heap collection handle (`Vec<T>` or `Str`).
pub fn is_owned_collection_type(ty: &str) -> bool {
    is_vec_type(ty) || is_str_type(ty)
}

/// Validates a capability label string inside `Cap<"...">` (e.g. `"fs.read"`, `"net.http"`, `"io"`, `"clock"`).
pub fn is_valid_cap_label(label: &str) -> bool {
    let clean = label.trim();
    if clean.is_empty() || clean.len() != label.len() {
        return false;
    }
    if clean.starts_with('.') || clean.ends_with('.') || clean.contains("..") {
        return false;
    }
    clean
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b == b'.' || b == b'_' || b == b'-')
}

/// Parses a canonical `Cap<"<label>">` type string, returning `Some(label)` (unquoted).
pub fn parse_cap_type(ty: &str) -> Option<&str> {
    let core = strip_mut_and_region(ty);
    let inner = core.strip_prefix("Cap<")?.strip_suffix('>')?.trim();
    let unquoted = inner.strip_prefix('"')?.strip_suffix('"')?;
    if is_valid_cap_label(unquoted) {
        Some(unquoted)
    } else {
        None
    }
}

/// Returns `true` if `ty` is a canonical `Cap<"...">` capability token type.
pub fn is_cap_type(ty: &str) -> bool {
    parse_cap_type(ty).is_some()
}

/// Returns `true` if `ty` mentions `Vec<...>`, `Str`, or `Cap<"...">` anywhere inside it
/// (including nested generics, slices, fixed arrays, or region-annotated types).
pub fn type_uses_v70_features(ty: &str) -> bool {
    let core = strip_mut_and_region(ty);
    if is_vec_type(core) || is_str_type(core) || is_cap_type(core) {
        return true;
    }
    if let Some(rest) = core
        .strip_prefix("&mut [")
        .or_else(|| core.strip_prefix("&["))
        .and_then(|s| s.strip_suffix(']'))
    {
        return type_uses_v70_features(rest);
    }
    if let Some(inner) = core.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
        if let Some((elem, _)) = inner.split_once(';') {
            return type_uses_v70_features(elem);
        }
    }
    let (base, args) = split_generic_header(core);
    if base == "Vec" || base == "Str" || base == "Cap" {
        return true;
    }
    args.iter().any(|a| type_uses_v70_features(a))
}

/// Looks up the static `V70IntrinsicSpec` for a callee name (stripping optional `<T>` type arguments).
pub fn lookup_v70_intrinsic(callee: &str) -> Option<&'static V70IntrinsicSpec> {
    let (base, _) = split_generic_header(callee);
    V70_INTRINSIC_SPECS.iter().find(|s| s.name == base)
}

/// Returns `true` if `callee` (with or without `<T>`) is one of the 27 canonical `v7.0` intrinsics.
pub fn is_v70_intrinsic(callee: &str) -> bool {
    lookup_v70_intrinsic(callee).is_some()
}

/// Returns `true` if `callee` is one of the 10 `Vec<T>` intrinsics.
pub fn is_vec_intrinsic(callee: &str) -> bool {
    matches!(
        lookup_v70_intrinsic(callee).map(|s| s.kind),
        Some(V70IntrinsicKind::Vec)
    )
}

/// Returns `true` if `callee` is a read-only `Vec<T>` intrinsic (`vec_len`, `vec_cap`, `vec_get`, `vec_as_slice`).
pub fn is_vec_read_intrinsic(callee: &str) -> bool {
    let (base, _) = split_generic_header(callee);
    matches!(base, "vec_len" | "vec_cap" | "vec_get" | "vec_as_slice")
}

/// Returns `true` if `callee` is an in-place mutating `Vec<T>` intrinsic
/// (`vec_push`, `vec_pop`, `vec_set`, `vec_clear`, `vec_reserve`).
pub fn is_vec_mut_intrinsic(callee: &str) -> bool {
    let (base, _) = split_generic_header(callee);
    matches!(
        base,
        "vec_push" | "vec_pop" | "vec_set" | "vec_clear" | "vec_reserve"
    )
}

/// Returns `true` if `callee` is one of the 10 `Str` intrinsics.
pub fn is_str_intrinsic(callee: &str) -> bool {
    matches!(
        lookup_v70_intrinsic(callee).map(|s| s.kind),
        Some(V70IntrinsicKind::Str)
    )
}

/// Returns `true` if `callee` is one of the 7 WASI 0.2 capability I/O intrinsics.
pub fn is_wasi_io_intrinsic(callee: &str) -> bool {
    matches!(
        lookup_v70_intrinsic(callee).map(|s| s.kind),
        Some(V70IntrinsicKind::WasiIo)
    )
}

/// Returns the required privileged WASI 0.2 effect name for `callee` (`fs.read`, `fs.write`,
/// `net.http`, `io`, `clock`), or `None` for non-WASI intrinsics.
pub fn wasi_intrinsic_required_effect(callee: &str) -> Option<&'static str> {
    lookup_v70_intrinsic(callee).and_then(|s| s.required_effect)
}

/// Returns `true` if `arg_idx` of `callee` is a read-only `@borrow` parameter (used by `axiom-perceus::borrow`).
pub fn is_v70_intrinsic_borrowed_arg(callee: &str, arg_idx: usize) -> bool {
    lookup_v70_intrinsic(callee)
        .and_then(|s| s.param_modes.get(arg_idx))
        .is_some_and(|m| matches!(m, ParamPassMode::BorrowRead | ParamPassMode::ScalarValue))
}

/// Returns `true` if `arg_idx` of `callee` does NOT consume ownership of a heap handle
/// (either read-only `@borrow`, scalar, or exclusive in-place `mut Vec<T>` mutation).
pub fn is_v70_intrinsic_non_consuming_arg(callee: &str, arg_idx: usize) -> bool {
    lookup_v70_intrinsic(callee)
        .and_then(|s| s.param_modes.get(arg_idx))
        .is_some_and(|m| !matches!(m, ParamPassMode::OwnedConsume))
}

/// Instantiates the canonical return type of a `v7.0` intrinsic given an optional resolved `Vec` element type `T`.
pub fn resolve_v70_intrinsic_ret_type(callee: &str, vec_elem_ty: Option<&str>) -> Option<String> {
    let spec = lookup_v70_intrinsic(callee)?;
    let (_, explicit_targs) = split_generic_header(callee);
    let elem = vec_elem_ty.or_else(|| explicit_targs.first().map(String::as_str));
    match spec.ret_type_template {
        "Vec<T>" => elem.map(|t| format!("Vec<{t}>")),
        "Option<T>" => elem.map(|t| format!("Option<{t}>")),
        "&[T]" => elem.map(|t| format!("&[{t}]")),
        "T" => elem.map(|t| t.to_string()),
        concrete => Some(concrete.to_string()),
    }
}
