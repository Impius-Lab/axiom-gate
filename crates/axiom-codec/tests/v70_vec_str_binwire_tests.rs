#![forbid(unsafe_code)]

use axiom_codec::binwire::{
    decode_binwire, encode_binwire, encode_binwire_v05, wire_module_uses_v05,
    BINWIRE_VERSION_MINOR, BINWIRE_VERSION_MINOR_V04, BINWIRE_VERSION_MINOR_V05,
};
use axiom_codec::cnf_format::format_cnf;
use axiom_codec::isomorphism::{surface_to_wire, wire_to_surface};
use axiom_codec::monomorphize::monomorphize_surface_module;
use axiom_codec::parser::parse_surface;
use axiom_codec::v70::{
    is_cap_type, is_mut_vec_type, is_owned_collection_type, is_str_type, is_v70_intrinsic,
    is_vec_intrinsic, is_vec_mut_intrinsic, is_vec_read_intrinsic, is_vec_type,
    is_wasi_io_intrinsic, lookup_v70_intrinsic, parse_cap_type, parse_vec_type,
    resolve_v70_intrinsic_ret_type, strip_mut_and_region, type_uses_v70_features,
    wasi_intrinsic_required_effect, ParamPassMode, ALL_V70_INTRINSICS, STR_INTRINSICS,
    V70_CANONICAL_CAPABILITIES, V70_INTRINSIC_SPECS, V70_SINGLE_TOKEN_LEXEMES, VEC_INTRINSICS,
    VEC_PRIMITIVE_ELEM_TYPES, WASI_IO_INTRINSICS,
};
use axiom_codec::wire::{format_wire_sexpr, parse_wire_module};
use proptest::prelude::*;

#[test]
fn test_v70_registry_27_canonical_intrinsics_and_lexemes() {
    assert_eq!(VEC_INTRINSICS.len(), 10);
    assert_eq!(STR_INTRINSICS.len(), 10);
    assert_eq!(WASI_IO_INTRINSICS.len(), 7);
    assert_eq!(ALL_V70_INTRINSICS.len(), 27);
    assert_eq!(V70_INTRINSIC_SPECS.len(), 27);
    assert_eq!(V70_CANONICAL_CAPABILITIES.len(), 5);
    assert_eq!(VEC_PRIMITIVE_ELEM_TYPES.len(), 7);

    // Every canonical lexeme is a single ASCII identifier (preserving single-token BPE atomicity)
    for lex in V70_SINGLE_TOKEN_LEXEMES {
        assert!(!lex.is_empty());
        assert!(lex.bytes().all(|b| b.is_ascii_alphabetic()));
    }

    // Verify all 27 intrinsics are registered with matching arity/param_modes
    for &name in ALL_V70_INTRINSICS {
        let spec = lookup_v70_intrinsic(name).expect("intrinsic must exist in registry");
        assert_eq!(spec.name, name);
        assert_eq!(spec.arity, spec.param_modes.len());
        assert!(is_v70_intrinsic(name));
    }

    // Check WASI required effects & Cap<"..."> bindings
    assert_eq!(wasi_intrinsic_required_effect("fs_read_str"), Some("fs.read"));
    assert_eq!(wasi_intrinsic_required_effect("fs_write_str"), Some("fs.write"));
    assert_eq!(wasi_intrinsic_required_effect("http_get"), Some("net.http"));
    assert_eq!(wasi_intrinsic_required_effect("http_post"), Some("net.http"));
    assert_eq!(wasi_intrinsic_required_effect("io_print"), Some("io"));
    assert_eq!(wasi_intrinsic_required_effect("io_read_line"), Some("io"));
    assert_eq!(wasi_intrinsic_required_effect("clock_now_ms"), Some("clock"));
    assert_eq!(wasi_intrinsic_required_effect("vec_push"), None);
    assert_eq!(wasi_intrinsic_required_effect("str_len"), None);

    // Check ownership pass modes
    assert_eq!(
        lookup_v70_intrinsic("vec_push").unwrap().param_modes,
        &[ParamPassMode::MutInPlace, ParamPassMode::OwnedConsume]
    );
    assert_eq!(
        lookup_v70_intrinsic("str_concat").unwrap().param_modes,
        &[ParamPassMode::OwnedConsume, ParamPassMode::BorrowRead]
    );
    assert_eq!(
        lookup_v70_intrinsic("vec_as_slice").unwrap().param_modes,
        &[ParamPassMode::BorrowRead]
    );

    // Type predicates
    assert_eq!(parse_vec_type("Vec<u64>"), Some((false, "u64".into())));
    assert_eq!(parse_vec_type("mut Vec<Point>"), Some((true, "Point".into())));
    assert_eq!(parse_vec_type("Vec<u8> @ r"), Some((false, "u8".into())));
    assert!(is_vec_type("Vec<f64>"));
    assert!(is_mut_vec_type("mut Vec<f32>"));
    assert!(!is_mut_vec_type("Vec<f32>"));
    assert!(is_str_type("Str"));
    assert!(is_str_type("Str @ r"));
    assert!(is_owned_collection_type("Vec<bool>"));
    assert!(is_owned_collection_type("Str"));
    assert!(!is_owned_collection_type("Cap<\"io\">"));
    assert_eq!(parse_cap_type("Cap<\"fs.read\">"), Some("fs.read"));
    assert!(is_cap_type("Cap<\"net.http\">"));
    assert!(!is_cap_type("Cap<\"\">"));
    assert_eq!(strip_mut_and_region("mut Vec<u64> @ r"), "Vec<u64>");
    assert!(type_uses_v70_features("Result<Str, u64>"));
    assert!(type_uses_v70_features("Option<Vec<u64>>"));
    assert!(!type_uses_v70_features("Option<u64>"));

    // Intrinsic classification & return type resolution
    assert!(is_vec_intrinsic("vec_new<u64>"));
    assert!(is_vec_read_intrinsic("vec_as_slice"));
    assert!(is_vec_mut_intrinsic("vec_push"));
    assert!(is_wasi_io_intrinsic("clock_now_ms"));
    assert_eq!(
        resolve_v70_intrinsic_ret_type("vec_new<u32>", None),
        Some("Vec<u32>".into())
    );
    assert_eq!(
        resolve_v70_intrinsic_ret_type("vec_pop", Some("Point")),
        Some("Option<Point>".into())
    );
    assert_eq!(
        resolve_v70_intrinsic_ret_type("vec_as_slice", Some("u8")),
        Some("&[u8]".into())
    );
    assert_eq!(
        resolve_v70_intrinsic_ret_type("fs_read_str", None),
        Some("Result<Str, u64>".into())
    );
}

#[test]
fn test_v70_all_vec_types_and_10_vec_intrinsics_roundtrip_and_binwire_v05() {
    let src = r#"
mod v70_vec_all
type Point = { x: i64, y: i64 }
type Option<T> = None | Some { val: T }

fn exercise_u8(cap: u64) -> u64 with [pure] {
    let mut v: Vec<u8> = vec_new<u8>(cap)
    let _p = vec_push(v, 65)
    let s = vec_as_slice(v)
    slice_len(s)
}

fn exercise_u32(cap: u64) -> u64 with [pure] {
    let mut v: Vec<u32> = vec_new<u32>(cap)
    let _p = vec_push(v, 42)
    vec_len(v)
}

fn exercise_u64_full(cap: u64) -> u64 with [pure] {
    let mut v: Vec<u64> = vec_new<u64>(cap)
    let _c0 = vec_reserve(v, 8)
    let _p1 = vec_push(v, 10)
    let _p2 = vec_push(v, 20)
    let _s1 = vec_set(v, 0, 99)
    let g = vec_get(v, 0)
    let popped = match vec_pop(v) {
        case None => 0
        case Some { val: x } => x
    }
    let c1 = vec_cap(v)
    let _clr = vec_clear(v)
    g + popped + c1 + vec_len(v)
}

fn exercise_i64_f32_f64_bool(&v1: Vec<i64>, &v2: Vec<f32>, &v3: Vec<f64>, &v4: Vec<bool>) -> u64 with [pure] {
    vec_len(v1) + vec_len(v2) + vec_len(v3) + vec_len(v4)
}

fn exercise_struct_vec(p: Point) -> i64 with [pure] {
    let mut pts: Vec<Point> = vec_new<Point>(2)
    let _n = vec_push(pts, p)
    let first = vec_get(pts, 0)
    first.x + first.y
}

fn push_borrowed_mut(v: mut Vec<u64>, x: u64) -> u64 with [pure] {
    vec_push(v, x)
}
"#;

    let parsed = parse_surface(src).expect("v7.0 Vec surface module must parse");
    let cnf1 = format_cnf(&parsed);
    let reparsed = parse_surface(&cnf1).expect("CNF must reparse");
    let cnf2 = format_cnf(&reparsed);
    assert_eq!(cnf1, cnf2, "CNF formatting must be idempotent");

    let mono = monomorphize_surface_module(&reparsed).expect("v7.0 Vec module must monomorphize");
    let wire = surface_to_wire(&mono).expect("surface_to_wire must succeed");
    assert!(wire_module_uses_v05(&wire), "Vec module must trigger BinWire v0.5");

    // Verify S-expr round-trip
    let sexpr = format_wire_sexpr(&wire);
    let wire_from_sexpr = parse_wire_module(&sexpr).expect("S-expr must deserialize");
    assert_eq!(wire.decls, wire_from_sexpr.decls);

    // Verify BinWire v0.5 encoding & decoding
    let bytes = encode_binwire(&wire).expect("encode_binwire must succeed");
    assert_eq!(&bytes[0..4], b"AXIO");
    assert_eq!(bytes[4], 0x00);
    assert_eq!(bytes[5], BINWIRE_VERSION_MINOR_V05);
    let decoded = decode_binwire(&bytes).expect("BinWire v0.5 must decode cleanly");
    assert_eq!(wire, decoded);

    // Verify full bijective isomorphism on monomorphized module
    let lifted = wire_to_surface(&decoded).expect("wire_to_surface must succeed");
    let rewired = surface_to_wire(&lifted).expect("re-lower after wire_to_surface must succeed");
    assert_eq!(wire.decls, rewired.decls);
}

#[test]
fn test_v70_all_10_str_and_7_wasi_cap_intrinsics_roundtrip() {
    let src = r#"
mod v70_str_wasi
type Option<T> = None | Some { val: T }
type Result<T, E> = Ok { val: T } | Err { err: E }

fn exercise_str_all(raw: &[u8], &prefix: Str, &needle: Str) -> u64 with [pure] {
    let base = match str_from_utf8(raw) {
        case Ok { val: s } => s
        case Err { err: _e } => str_from_u64(0)
    }
    let num_s = str_from_u64(12345)
    let parsed = match str_parse_u64(num_s) {
        case Ok { val: n } => n
        case Err { err: _c } => 0
    }
    let joined = str_concat(base, num_s)
    let sub = str_slice(joined, 0, 1)
    let b0 = str_byte_at(sub, 0)
    let eq_ok = str_eq(sub, prefix)
    let sw_ok = str_starts_with(joined, prefix)
    let found = match str_find(joined, needle) {
        case None => 0
        case Some { val: idx } => idx
    }
    if eq_ok && sw_ok then str_len(joined) + parsed + found + b0 else parsed + found
}

fn exercise_wasi_all(
    c_read: Cap<"fs.read">,
    c_write: Cap<"fs.write">,
    c_http: Cap<"net.http">,
    c_io: Cap<"io">,
    c_clk: Cap<"clock">,
    &path: Str,
    &url: Str,
    &body: Str
) -> u64 with [fs.read, fs.write, net.http, io, clock] {
    let t0 = clock_now_ms(c_clk)
    let _w = fs_write_str(c_write, path, body)
    let _r = fs_read_str(c_read, path)
    let _g = http_get(c_http, url)
    let _p = http_post(c_http, url, body)
    let printed = io_print(c_io, body)
    let _line = io_read_line(c_io)
    t0 + printed
}
"#;

    let parsed = parse_surface(src).expect("v7.0 Str+WASI surface module must parse");
    let cnf1 = format_cnf(&parsed);
    assert!(cnf1.contains("Cap<\"fs.read\">"));
    assert!(cnf1.contains("Cap<\"fs.write\">"));
    assert!(cnf1.contains("Cap<\"net.http\">"));
    assert!(cnf1.contains("Cap<\"io\">"));
    assert!(cnf1.contains("Cap<\"clock\">"));
    assert!(cnf1.contains("with [fs.read, fs.write, net.http, io, clock]"));

    let reparsed = parse_surface(&cnf1).expect("CNF must reparse");
    let cnf2 = format_cnf(&reparsed);
    assert_eq!(cnf1, cnf2, "CNF must be idempotent for Cap and dotted effects");

    let mono = monomorphize_surface_module(&reparsed).expect("Str+WASI module must monomorphize");
    let wire = surface_to_wire(&mono).expect("surface_to_wire must succeed");
    assert!(wire_module_uses_v05(&wire));

    let bytes = encode_binwire(&wire).expect("encode_binwire must succeed");
    assert_eq!(bytes[5], BINWIRE_VERSION_MINOR_V05);
    let decoded = decode_binwire(&bytes).expect("BinWire v0.5 decode must succeed");
    assert_eq!(wire, decoded);

    // Bijective Wire -> Surface -> Wire
    let lifted = wire_to_surface(&decoded).expect("wire_to_surface must succeed");
    let rewired = surface_to_wire(&lifted).expect("re-lower must succeed");
    assert_eq!(wire.decls, rewired.decls);
}

#[test]
fn test_v70_generic_fn_monomorphization_over_vec_and_struct() {
    let src = r#"
mod v70_generic_vec
type Pair<A, B> = { first: A, second: B }

fn make_and_push<T>(cap: u64, item: T) -> Vec<T> with [pure] {
    let mut v: Vec<T> = vec_new<T>(cap)
    let _n = vec_push(v, item)
    v
}

fn entry(x: u64) -> u64 with [pure] {
    let a = make_and_push<u64>(4, x)
    let p = Pair<u64, bool> { first: x, second: true }
    let b = make_and_push<Pair<u64, bool>>(2, p)
    vec_len(a) + vec_len(b)
}
"#;
    let parsed = parse_surface(src).expect("generic Vec<T> function must parse");
    let mono = monomorphize_surface_module(&parsed).expect("generic Vec<T> function must monomorphize");
    let cnf = format_cnf(&mono);
    assert!(cnf.contains("Vec<u64>"), "Expected Vec<u64> in CNF:\n{cnf}");
    assert!(cnf.contains("vec_new<u64>"), "Expected vec_new<u64> in CNF:\n{cnf}");
    assert!(
        cnf.contains("Vec<Pair__inst__u64__bool>"),
        "Expected Vec<Pair__inst__u64__bool> in CNF:\n{cnf}"
    );

    let wire = surface_to_wire(&mono).expect("monomorphized generic Vec module must lower");
    assert!(wire_module_uses_v05(&wire));
    let bytes = encode_binwire(&wire).expect("encode_binwire must succeed");
    assert_eq!(bytes[5], BINWIRE_VERSION_MINOR_V05);
    assert_eq!(decode_binwire(&bytes).unwrap(), wire);
}

#[test]
fn test_v70_binwire_version_isolation_v02_v04_v05_and_backward_decode() {
    // 1. Concrete module (including legacy `with [io]` without v7.0 types/ops) MUST stay v0.2!
    let concrete_src = r#"
mod legacy_concrete
fn add_io(a: u64, b: u64) -> u64 with [io] {
    a + b
}
"#;
    let concrete_wire = surface_to_wire(&parse_surface(concrete_src).unwrap()).unwrap();
    assert!(!wire_module_uses_v05(&concrete_wire));
    let concrete_bytes = encode_binwire(&concrete_wire).expect("encode concrete");
    assert_eq!(
        concrete_bytes[5], BINWIRE_VERSION_MINOR,
        "Concrete modules must stay BinWire v0.2 for self-host digest stability"
    );
    assert_eq!(decode_binwire(&concrete_bytes).unwrap(), concrete_wire);

    // 2. Generic v6.0 module (no Vec/Str/Cap/WASI) MUST stay v0.4!
    let generic_src = r#"
mod v60_generic_only
type Boxed<T> = { val: T }
fn id<T>(x: T) -> T with [pure] { x }
"#;
    let generic_wire = surface_to_wire(&parse_surface(generic_src).unwrap()).unwrap();
    assert!(!wire_module_uses_v05(&generic_wire));
    let generic_bytes = encode_binwire(&generic_wire).expect("encode generic");
    assert_eq!(
        generic_bytes[5], BINWIRE_VERSION_MINOR_V04,
        "Generic v6.0 modules without v7.0 features must stay BinWire v0.4"
    );
    assert_eq!(decode_binwire(&generic_bytes).unwrap(), generic_wire);

    // 3. v7.0 module MUST emit v0.5!
    let v70_src = r#"
mod v70_only
fn make_num(n: u64) -> Str with [pure] {
    str_from_u64(n)
}
"#;
    let v70_wire = surface_to_wire(&parse_surface(v70_src).unwrap()).unwrap();
    assert!(wire_module_uses_v05(&v70_wire));
    let v70_bytes = encode_binwire(&v70_wire).expect("encode v70");
    assert_eq!(v70_bytes[5], BINWIRE_VERSION_MINOR_V05);
    assert_eq!(encode_binwire_v05(&v70_wire).unwrap(), v70_bytes);
    assert_eq!(decode_binwire(&v70_bytes).unwrap(), v70_wire);

    // 4. Reject unknown future minor version `0x06`
    let mut future = v70_bytes.clone();
    future[5] = 0x06;
    assert!(decode_binwire(&future).is_err());

    // 5. Reject truncated v0.5 streams and oversized length prefixes (bounds clamping)
    for cut in [4usize, 6, 38, v70_bytes.len() - 1] {
        assert!(
            decode_binwire(&v70_bytes[..cut]).is_err(),
            "Truncated v0.5 payload at byte {cut} must fail cleanly"
        );
    }
    let mut forged = v70_bytes[..40].to_vec();
    forged.extend_from_slice(&u32::MAX.to_le_bytes()); // huge decl count
    assert!(decode_binwire(&forged).is_err());
}

#[test]
fn test_v70_invalid_cap_vec_and_recursion_depth_rejected() {
    // Invalid Cap<...> syntax rejected by parser
    for bad_sig in [
        "mod bad\nfn f(c: Cap<>) -> u64 with [pure] { 0 }",
        "mod bad\nfn f(c: Cap<\"\">) -> u64 with [pure] { 0 }",
        "mod bad\nfn f(c: Cap<fs.read>) -> u64 with [pure] { 0 }",
        "mod bad\nfn f(c: Cap<\"fs..read\">) -> u64 with [pure] { 0 }",
        "mod bad\nfn f(c: Cap<\"a\", \"b\">) -> u64 with [pure] { 0 }",
        "mod bad\nfn f(v: &mut Vec<u64>) -> u64 with [pure] { 0 }",
    ] {
        assert!(
            parse_surface(bad_sig).is_err(),
            "Expected parse error for invalid syntax:\n{bad_sig}"
        );
    }

    // Invalid Vec element types / arity rejected by monomorphizer
    for bad_mono in [
        "mod bad\nfn f(v: Vec<unit>) -> u64 with [pure] { vec_len(v) }",
        "mod bad\nfn f(v: Vec<&[u64]>) -> u64 with [pure] { vec_len(v) }",
        "mod bad\nfn f(v: Vec<u64, u32>) -> u64 with [pure] { 0 }",
        "mod bad\nfn f(n: u64) -> Str with [pure] { str_from_u64(n, 1) }",
    ] {
        let parsed = parse_surface(bad_mono).expect("syntax parses before mono check");
        assert!(
            monomorphize_surface_module(&parsed).is_err(),
            "Expected monomorphization error for:\n{bad_mono}"
        );
    }

    // Cap<"fs.read"> must NOT trigger spurious top_sort cycle with functions named `fs` or `read`
    let no_false_cycle = r#"
mod no_cycle
fn read(c: Cap<"fs.read">, &p: Str) -> Result<Str, u64> with [fs.read] {
    fs_read_str(c, p)
}
type Result<T, E> = Ok { val: T } | Err { err: E }
"#;
    let parsed = parse_surface(no_false_cycle).expect("must parse");
    let cnf = format_cnf(&parsed);
    assert!(cnf.contains("fn read("));

    // Recursion cap (256) enforced on deeply nested `Vec<Vec<...>>`
    let mut deep_ty = String::from("u64");
    for _ in 0..270 {
        deep_ty = format!("Vec<{deep_ty}>");
    }
    let deep_src = format!("mod deep\nfn f(v: {deep_ty}) -> u64 with [pure] {{ 0 }}");
    let err = parse_surface(&deep_src).expect_err("deeply nested Vec type must hit recursion cap");
    assert_eq!(err.error_code, "E0103_RECURSION_LIMIT_EXCEEDED");
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]
    #[test]
    fn proptest_v70_vec_str_cap_isomorphism_and_binwire_v05(
        elem_idx in 0usize..7usize,
        cap_idx in 0usize..5usize,
        init_cap in 0u64..64u64,
        val_n in 0u64..10000u64,
    ) {
        let elem_ty = VEC_PRIMITIVE_ELEM_TYPES[elem_idx];
        let cap_lbl = V70_CANONICAL_CAPABILITIES[cap_idx];
        let src = format!(
            "mod prop_v70\n\
             fn work(c: Cap<\"{cap_lbl}\">, &s: Str, &v: Vec<{elem_ty}>) -> u64 with [{cap_lbl}] {{\n\
                 let mut loc: Vec<{elem_ty}> = vec_new<{elem_ty}>({init_cap})\n\
                 let _r = vec_reserve(loc, 4)\n\
                 let num = str_from_u64({val_n})\n\
                 let same = str_eq(s, num)\n\
                 if same then vec_len(v) + vec_cap(loc) + str_len(num) else vec_len(v) + str_len(s)\n\
             }}\n"
        );
        let parsed = parse_surface(&src).expect("prop v70 source must parse");
        let cnf1 = format_cnf(&parsed);
        let reparsed = parse_surface(&cnf1).expect("prop v70 CNF must reparse");
        prop_assert_eq!(cnf1, format_cnf(&reparsed));

        let wire = surface_to_wire(&reparsed).expect("surface_to_wire must succeed");
        prop_assert!(wire_module_uses_v05(&wire));
        let lifted = wire_to_surface(&wire).expect("wire_to_surface must succeed");
        let rewired = surface_to_wire(&lifted).expect("re-lower must succeed");
        prop_assert_eq!(&wire.decls, &rewired.decls);

        let bytes = encode_binwire(&wire).expect("encode_binwire must succeed");
        prop_assert_eq!(bytes[5], BINWIRE_VERSION_MINOR_V05);
        let decoded = decode_binwire(&bytes).expect("BinWire v0.5 must decode");
        prop_assert_eq!(wire, decoded);
    }
}
