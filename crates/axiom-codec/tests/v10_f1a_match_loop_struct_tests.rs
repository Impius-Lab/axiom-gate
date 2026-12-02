#![forbid(unsafe_code)]

//! Wave 1 / Frontier 1A (`v10-f1a-lang`) Codec Tests:
//! - Structured `type` record construction & field projection
//! - Exhaustive `match / case` (`KwMatch`, `KwCase`, `=>`) with literal, `_`, var, and record destructuring patterns
//! - `E0104_NON_EXHAUSTIVE_MATCH` rejection on empty or non-exhaustive `match` expressions
//! - Multi-variable bounded `loop(i = 0, acc = 0; i < n; i + 1, acc + i)` simultaneous desugaring
//! - `format_cnf` idempotence & `Surface -> Wire -> BinWire -> Wire -> Surface` bijection

use axiom_codec::binwire::{decode_binwire, encode_binwire};
use axiom_codec::cnf_format::format_cnf;
use axiom_codec::isomorphism::{surface_to_wire, wire_to_surface};
use axiom_codec::parse_surface;

fn assert_full_roundtrip_and_cnf_idempotence(src: &str) {
    let parsed = parse_surface(src).expect("Surface AXIOM must parse");
    let cnf1 = format_cnf(&parsed);
    let reparsed = parse_surface(&cnf1).expect("Formatted CNF must re-parse cleanly");
    let cnf2 = format_cnf(&reparsed);
    assert_eq!(cnf1, cnf2, "format_cnf must be strictly idempotent");

    let wire1 = surface_to_wire(&reparsed).expect("surface_to_wire must succeed");
    let bytes = encode_binwire(&wire1).expect("encode_binwire must succeed");
    let wire2 = decode_binwire(&bytes).expect("decode_binwire must succeed");
    assert_eq!(wire1, wire2, "BinWire roundtrip must be exact");

    let surf_back = wire_to_surface(&wire2).expect("wire_to_surface must succeed");
    let wire_direct =
        surface_to_wire(&surf_back).expect("Direct re-lowering of lifted surface must succeed");
    assert_eq!(
        wire2, wire_direct,
        "T_(A->B)(T_(B->A)(W)) == W isomorphism must hold"
    );

    let cnf_back1 = format_cnf(&surf_back);
    let surf_back_reparsed =
        parse_surface(&cnf_back1).expect("wire_to_surface CNF output must parse");
    let cnf_back2 = format_cnf(&surf_back_reparsed);
    assert_eq!(
        cnf_back1, cnf_back2,
        "wire_to_surface CNF must be idempotent"
    );
    let wire_from_cnf = surface_to_wire(&surf_back_reparsed)
        .expect("Re-lowering wire_to_surface CNF must succeed");
    assert_eq!(wire2.decls.len(), wire_from_cnf.decls.len());
    for d in &wire2.decls {
        assert!(
            wire_from_cnf.decls.contains(d),
            "Every WireDecl must be preserved identically across CNF formatting: {d:?}"
        );
    }
}

#[test]
fn test_f1a_match_literals_wildcard_var_and_bool_exhaustiveness() {
    let src = r#"
mod f1a_match_scalar

fn classify_u64(x: u64) -> u64 with [pure]
  ens ret >= 10 {
  match x {
    case 0 => 10,
    case 1 => 20;
    case v => v + 30
  }
}

fn classify_signed(x: i64) -> i64 with [pure] {
  match x {
    case -1 => 100,
    case 0 => 200,
    case _ => 300
  }
}

fn invert_bool(flag: bool) -> u64 with [pure] {
  match flag {
    case true => 1,
    case false => 0
  }
}
"#;
    assert_full_roundtrip_and_cnf_idempotence(src);
}

#[test]
fn test_f1a_match_record_destructuring_shorthand_and_renamed() {
    let src = r#"
mod f1a_match_record

type Pair = { a: u64, b: u64 }

fn sum_shorthand(p: Pair) -> u64 with [pure]
  ens ret == p.a + p.b {
  match p {
    case Pair { a, b } => a + b
  }
}

fn swap_renamed(p: Pair) -> Pair with [pure]
  ens ret.a == p.b
  ens ret.b == p.a {
  match p {
    case Pair { a: x, b: y } => Pair { a: y, b: x }
  }
}
"#;
    assert_full_roundtrip_and_cnf_idempotence(src);
}

#[test]
fn test_f1a_non_exhaustive_match_rejected_with_e0104() {
    let empty_match = r#"
mod bad_empty
fn f(x: u64) -> u64 {
  match x {
  }
}
"#;
    let err_empty = parse_surface(empty_match).expect_err("Empty match must be rejected");
    assert_eq!(err_empty.error_code, "E0104_NON_EXHAUSTIVE_MATCH");

    let missing_catchall = r#"
mod bad_lit
fn f(x: u64) -> u64 {
  match x {
    case 0 => 10,
    case 1 => 20
  }
}
"#;
    let err_lit = parse_surface(missing_catchall).expect_err("Literal-only match must be rejected");
    assert_eq!(err_lit.error_code, "E0104_NON_EXHAUSTIVE_MATCH");

    let incomplete_bool = r#"
mod bad_bool
fn f(b: bool) -> u64 {
  match b {
    case true => 1
  }
}
"#;
    let err_bool =
        parse_surface(incomplete_bool).expect_err("Single-arm bool match must be rejected");
    assert_eq!(err_bool.error_code, "E0104_NON_EXHAUSTIVE_MATCH");

    let unknown_ctor = r#"
mod bad_ctor
type Pair = { a: u64, b: u64 }
fn f(p: Pair) -> u64 {
  match p {
    case UnknownStruct { a, b } => a + b
  }
}
"#;
    let parsed_unknown = parse_surface(unknown_ctor).expect("Parses syntactically before lowering");
    let lower_err = surface_to_wire(&parsed_unknown)
        .expect_err("Unknown record pattern constructor must fail lowering");
    assert_eq!(lower_err.error_code, "E0104_NON_EXHAUSTIVE_MATCH");
}

#[test]
fn test_f1a_multivar_and_struct_bounded_loop_roundtrip() {
    let src = r#"
mod f1a_loops

type State = { i: u64, acc: u64 }

fn loop_sum_multivar(n: u64) -> u64 with [pure]
  req n <= 16 {
  loop(i = 0, acc = 0; i < n; i + 1, acc + i)
}

fn loop_sum_struct(n: u64) -> u64 with [pure]
  req n <= 16 {
  let final_s: State = loop(s = State { i: 0, acc: 0 }; s.i < n; State { i: s.i + 1, acc: s.acc + s.i });
  final_s.acc
}
"#;
    assert_full_roundtrip_and_cnf_idempotence(src);
}
