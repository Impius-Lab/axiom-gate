#![forbid(unsafe_code)]

use axiom_codec::binwire::{
    decode_binwire, encode_binwire, BINWIRE_MAGIC, BINWIRE_VERSION_MAJOR, BINWIRE_VERSION_MINOR,
};
use axiom_codec::cnf_format::format_cnf;
use axiom_codec::isomorphism::{surface_to_wire, wire_to_surface};
use axiom_codec::lexer::{tokenize, TokenKind};
use axiom_codec::parser::{
    parse_surface, SurfaceDecl, SurfaceExpr, SurfaceFunc, SurfaceMatchArm, SurfaceModule,
    SurfaceParam, SurfacePattern, SurfaceVariant,
};
use axiom_codec::wire::{format_wire_sexpr, parse_wire_sexpr, WireDecl, WireExpr};
use proptest::prelude::*;

fn assert_v50_tri_regime_bijection(src: &str) -> WireDeclCheck {
    let parsed1 = parse_surface(src).expect("Initial v5.0 surface source must parse");
    let cnf1 = format_cnf(&parsed1);
    let parsed2 = parse_surface(&cnf1).expect("CNF output must re-parse cleanly");
    let cnf2 = format_cnf(&parsed2);
    assert_eq!(cnf1, cnf2, "format_cnf must be strictly idempotent:\n{cnf1}");

    let wire1 = surface_to_wire(&parsed2).expect("surface_to_wire must succeed");

    // Verify S-expression roundtrip
    let sexpr = format_wire_sexpr(&wire1);
    let wire_sexpr = parse_wire_sexpr(&sexpr).expect("parse_wire_sexpr must succeed");
    assert_eq!(wire1.decls, wire_sexpr.decls, "Wire <-> S-expr mismatch:\n{sexpr}");
    assert_eq!(wire1.hash, wire_sexpr.hash);

    // Verify BinWire v0.2 (0x00 0x02) header & roundtrip
    let bytes = encode_binwire(&wire1).expect("encode_binwire must succeed");
    assert_eq!(&bytes[0..4], &BINWIRE_MAGIC);
    assert_eq!(bytes[4], BINWIRE_VERSION_MAJOR);
    assert_eq!(bytes[5], BINWIRE_VERSION_MINOR);
    assert_eq!(bytes[5], 0x02);
    let wire_bin = decode_binwire(&bytes).expect("decode_binwire must succeed");
    assert_eq!(wire1, wire_bin, "BinWire v0.2 roundtrip must be exact");

    // Verify T_{B -> A} lifting and T_{A -> B}(T_{B -> A}(W)) == W
    let lifted = wire_to_surface(&wire_bin).expect("wire_to_surface must succeed");
    let wire_relowered =
        surface_to_wire(&lifted).expect("Re-lowering lifted SurfaceModule must succeed");
    assert_eq!(
        wire_bin, wire_relowered,
        "T_(A->B)(T_(B->A)(W)) == W failed!\nLifted Surface:\n{lifted:#?}"
    );

    // Verify lifted CNF fixed-point & alpha-normalized BLAKE3 invariance
    let lifted_cnf1 = format_cnf(&lifted);
    let lifted_reparsed =
        parse_surface(&lifted_cnf1).expect("Lifted CNF output must re-parse cleanly");
    let lifted_cnf2 = format_cnf(&lifted_reparsed);
    assert_eq!(
        lifted_cnf1, lifted_cnf2,
        "Lifted CNF must be strictly idempotent:\n{lifted_cnf1}"
    );
    let wire_from_lifted_cnf =
        surface_to_wire(&lifted_reparsed).expect("Re-lowering lifted CNF must succeed");
    assert_eq!(wire1.decls.len(), wire_from_lifted_cnf.decls.len());
    for d in &wire1.decls {
        assert!(
            wire_from_lifted_cnf.decls.contains(d),
            "Missing WireDecl after CNF roundtrip: {d:?}\nLifted CNF:\n{lifted_cnf1}"
        );
    }

    WireDeclCheck {
        cnf: cnf1,
        lifted,
        wire_decls: wire1.decls,
    }
}

struct WireDeclCheck {
    cnf: String,
    lifted: SurfaceModule,
    wire_decls: Vec<WireDecl>,
}

#[test]
fn test_v50_kw_use_lexing_wire_encoding_and_top_of_module_cnf_sorting() {
    let toks = tokenize("use").expect("tokenize 'use'");
    assert_eq!(toks.len(), 2);
    assert_eq!(toks[0].kind, TokenKind::KwUse);
    assert_eq!(toks[1].kind, TokenKind::Eof);

    // Deliberately place `use` declarations AFTER `fn` and `type` to verify `top_sort.rs` hoists `use` to top
    let src = r#"
mod app_main

fn compute(x: u64) -> u64 with [pure] {
  x + 1
}

use axiom_std
type Boxed = { v: u64 }
use math_kernels;
"#;
    let check = assert_v50_tri_regime_bijection(src);

    // `use` headers must appear at the very top of `format_cnf` right after `mod app_main`
    let lines: Vec<&str> = check.cnf.lines().filter(|l| !l.trim().is_empty()).collect();
    assert_eq!(lines[0], "mod app_main");
    assert!(
        lines[1].starts_with("use ") && lines[2].starts_with("use "),
        "Expected `use` headers hoisted to top of CNF, got:\n{}",
        check.cnf
    );

    // Verify exact Wire lowering `__axiom_use__<module>`
    assert!(check.wire_decls.contains(&WireDecl::EffectDef {
        name: "__axiom_use__axiom_std".into(),
        ops: vec![],
    }));
    assert!(check.wire_decls.contains(&WireDecl::EffectDef {
        name: "__axiom_use__math_kernels".into(),
        ops: vec![],
    }));

    // Verify `wire_to_surface` reconstituted `SurfaceDecl::Use`
    let use_mods: Vec<&str> = check
        .lifted
        .decls
        .iter()
        .filter_map(|d| match d {
            SurfaceDecl::Use { module } => Some(module.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(use_mods.len(), 2);
    assert!(use_mods.contains(&"axiom_std"));
    assert!(use_mods.contains(&"math_kernels"));
}

#[test]
fn test_v50_all_11_slice_types_borrow_flags_and_axpy_roundtrip() {
    let elem_types = [
        "u8", "u16", "u32", "u64", "i8", "i16", "i32", "i64", "f32", "f64", "bool",
    ];

    let mut params_src = Vec::new();
    for (i, et) in elem_types.iter().enumerate() {
        params_src.push(format!("r{i}: & [ {et} ]"));
        params_src.push(format!("m{i}: & mut [ {et} ]"));
    }
    params_src.push("&legacy_pair: Pair".to_string());

    let src = format!(
        "mod slices_all\ntype Pair = {{ a: u64, b: u64 }}\nfn all_slices({}) -> u64 with [mem] {{ legacy_pair.a }}\n",
        params_src.join(", ")
    );

    let parsed = parse_surface(&src).expect("All 22 slice parameter signatures must parse");
    let func = parsed
        .decls
        .iter()
        .find_map(|d| match d {
            SurfaceDecl::Func(f) => Some(f),
            _ => None,
        })
        .expect("Expected all_slices function");

    assert_eq!(func.params.len(), 23);
    for (i, et) in elem_types.iter().enumerate() {
        let ro = &func.params[i * 2];
        assert_eq!(ro.ty, format!("&[{et}]"));
        assert!(ro.is_borrow, "Read-only slice &[{}] must set is_borrow = true", et);

        let rw = &func.params[i * 2 + 1];
        assert_eq!(rw.ty, format!("&mut [{et}]"));
        assert!(
            !rw.is_borrow,
            "Mutable slice &mut [{}] must set is_borrow = false",
            et
        );
    }
    let legacy = &func.params[22];
    assert_eq!(legacy.ty, "Pair");
    assert!(legacy.is_borrow);

    let check = assert_v50_tri_regime_bijection(&src);
    assert!(
        check.cnf.contains("r0: &[u8], m0: &mut [u8]"),
        "CNF must not double-prefix `&` on slice params:\n{}",
        check.cnf
    );
    assert!(
        check.cnf.contains("&legacy_pair: Pair"),
        "CNF must preserve leading `&` on borrowed struct params:\n{}",
        check.cnf
    );

    // Multi-buffer `axpy_f64` signature + contract round-trip
    let axpy_src = r#"
mod blas_v50
use axiom_std

fn axpy_f64(a: &[f64], b: &[f64], alpha: f64, out: &mut [f64]) -> u64 with [mem]
  req slice_len(a) == slice_len(b)
  req slice_len(out) == slice_len(a)
  ens ret == slice_len(out)
{
  loop(i = 0; i < slice_len(a); i + 1)
}
"#;
    assert_v50_tri_regime_bijection(axpy_src);

    // Reject contradictory `&x: &mut [u64]` and invalid `&[unit]`
    assert!(parse_surface("mod bad\nfn f(&x: &mut [u64]) -> u64 { 0 }\n").is_err());
    assert!(parse_surface("mod bad\nfn f(x: &[unit]) -> u64 { 0 }\n").is_err());
    assert!(parse_surface("mod bad\nfn f(x: &[&[u64]]) -> u64 { 0 }\n").is_err());
}

#[test]
fn test_v50_enum_defs_option_result_ordering_wire_layout_and_bijection() {
    let src = r#"
mod adt_v50
use axiom_std

type OptionU64 = None | Some { val: u64 }
type ResultU64 = Ok { val: u64 } | Err { code: u64 }
type Ordering = Less | Equal | Greater
type EmptyRec = {}

fn unwrap_or_u64(opt: OptionU64, fallback: u64) -> u64 with [pure] {
  match opt {
    case None => fallback,
    case Some { val } => val,
  }
}

fn map_inc(opt: OptionU64) -> OptionU64 with [pure] {
  match opt {
    case None {} => None,
    case Some { val: x } => Some { val: x + 1 },
  }
}

fn result_to_option(r: ResultU64) -> OptionU64 with [pure] {
  match r {
    case Ok { val } => Some { val: val },
    case Err { code: _ } => None,
  }
}

fn cmp_u64(a: u64, b: u64) -> Ordering with [pure] {
  if a < b then Less else if a == b then Equal else Greater
}

fn ordering_rank(o: Ordering) -> u64 with [pure] {
  let _empty = EmptyRec {};
  match o {
    case Less => 0,
    case Equal => 1,
    case Greater => 2,
  }
}

fn ordering_is_less(o: Ordering) -> bool with [pure] {
  match o {
    case Less => true,
    case _ => false,
  }
}
"#;

    let check = assert_v50_tri_regime_bijection(src);

    // Verify exact canonical WireDecl::TypeDef layout for OptionU64 & Ordering
    let opt_td = check
        .wire_decls
        .iter()
        .find_map(|d| match d {
            WireDecl::TypeDef { name, fields } if name == "OptionU64" => Some(fields),
            _ => None,
        })
        .expect("OptionU64 WireDecl::TypeDef must exist");
    assert_eq!(
        opt_td,
        &vec![
            ("__axiom_enum_tag".to_string(), "u64".to_string()),
            ("__variant__0__None____unit".to_string(), "u64".to_string()),
            ("__variant__1__Some__val".to_string(), "u64".to_string()),
        ]
    );

    let ord_td = check
        .wire_decls
        .iter()
        .find_map(|d| match d {
            WireDecl::TypeDef { name, fields } if name == "Ordering" => Some(fields),
            _ => None,
        })
        .expect("Ordering WireDecl::TypeDef must exist");
    assert_eq!(
        ord_td,
        &vec![
            ("__axiom_enum_tag".to_string(), "u64".to_string()),
            ("__variant__0__Less____unit".to_string(), "u64".to_string()),
            ("__variant__1__Equal____unit".to_string(), "u64".to_string()),
            (
                "__variant__2__Greater____unit".to_string(),
                "u64".to_string()
            ),
        ]
    );

    // Verify `wire_to_surface` reconstituted `SurfaceDecl::EnumDef`s AND `SurfaceExpr::Match`!
    assert!(check.lifted.decls.iter().any(|d| matches!(
        d,
        SurfaceDecl::EnumDef { name, type_params, variants }
            if name == "OptionU64"
                && type_params.is_empty()
                && variants.len() == 2
                && variants[0].name == "None"
                && variants[0].fields.is_empty()
                && variants[1].name == "Some"
                && variants[1].fields == vec![("val".to_string(), "u64".to_string())]
    )));

    let lifted_unwrap = check
        .lifted
        .decls
        .iter()
        .find_map(|d| match d {
            SurfaceDecl::Func(f) if f.name == "unwrap_or_u64" => Some(f),
            _ => None,
        })
        .expect("unwrap_or_u64 must exist in lifted surface");
    assert!(
        matches!(lifted_unwrap.body, SurfaceExpr::Match { ref arms, .. } if arms.len() == 2),
        "wire_to_surface must reconstitute SurfaceExpr::Match on EnumDef, got: {:?}",
        lifted_unwrap.body
    );

    // Verify `EmptyRec {}` kept braces while `None` formatted cleanly without `{}`
    assert!(check.cnf.contains("EmptyRec {}"));
    assert!(check.cnf.contains("case None => None"));

    // Verify exact `core.ctor_Ordering` tag & inactive payload slot constants
    let make_less = check
        .wire_decls
        .iter()
        .find_map(|d| match d {
            WireDecl::Func(f) if f.name == "cmp_u64" => Some(&f.body),
            _ => None,
        })
        .expect("cmp_u64 must exist");
    let WireExpr::Gamma(_, then_less, _) = make_less else {
        panic!("Expected Gamma in cmp_u64");
    };
    assert_eq!(
        then_less.as_ref(),
        &WireExpr::DialectOp {
            dialect: "core".into(),
            op: "ctor_Ordering".into(),
            args: vec![
                WireExpr::ConstU64(0),
                WireExpr::ConstU64(0),
                WireExpr::ConstU64(0),
                WireExpr::ConstU64(0),
            ],
            attrs: vec![],
        }
    );
}

#[test]
fn test_v50_inactive_typed_zero_defaults_and_recursion_depth_cap() {
    let src = r#"
mod inactive_defaults
type MultiPayload = Empty | IntPayload { a: i64 } | FloatPayload { b: f64 } | BoolPayload { c: bool }

fn make_empty() -> MultiPayload with [pure] {
  Empty
}
"#;
    let check = assert_v50_tri_regime_bijection(src);
    let body = check
        .wire_decls
        .iter()
        .find_map(|d| match d {
            WireDecl::Func(f) if f.name == "make_empty" => Some(&f.body),
            _ => None,
        })
        .unwrap();
    assert_eq!(
        body,
        &WireExpr::DialectOp {
            dialect: "core".into(),
            op: "ctor_MultiPayload".into(),
            args: vec![
                WireExpr::ConstU64(0),     // __axiom_enum_tag
                WireExpr::ConstU64(0),     // Empty____unit
                WireExpr::ConstI64(0),     // IntPayload__a
                WireExpr::ConstF64(0),     // FloatPayload__b
                WireExpr::ConstBool(false), // BoolPayload__c
            ],
            attrs: vec![],
        }
    );

    // Verify DoS recursion depth cap (DEFAULT_MAX_RECURSION_DEPTH = 256)
    let deep_parens = format!(
        "mod deep\nfn f(s: &[u64]) -> u64 {{ {}0{} }}\n",
        "(".repeat(260),
        ")".repeat(260)
    );
    let err = parse_surface(&deep_parens).expect_err("260 nested parens must exceed recursion limit");
    assert_eq!(err.error_code, "E0103_RECURSION_LIMIT_EXCEEDED");
}

#[test]
fn test_v50_p1_codec_01_field_let_dup_loop_all_unit_enum_scrutinee_and_overloaded_if() {
    let src = r#"
mod pkt_ord_remed
type Ordering = Less | Equal | Greater
type Packet = { ord: Ordering, seq: u64 }
type OptionU64 = None | Some { val: u64 }
type OptionI64 = None | Some { val: i64 }

fn score_packet_field(p: Packet) -> u64 with [pure] {
  match p.ord {
    case Less => p.seq,
    case Equal => p.seq + 1,
    case Greater => p.seq + 2,
  }
}

fn score_let_and_dup(p: Packet, flag: bool) -> u64 with [pure] {
  let local_ord = p.ord;
  let mut cur = local_ord;
  cur = if flag then Greater else cur;
  let d = match dup(cur) {
    case Less => 10,
    case Equal => 20,
    case Greater => 30,
  };
  let looped = loop(i = 0, st = Less; i < 2; i + 1, Greater);
  match looped {
    case Less => d,
    case Equal => d + 1,
    case Greater => d + 2,
  }
}

fn make_overloaded_none_first(flag: bool, v: i64) -> OptionI64 with [pure] {
  let res = if flag then None else Some { val: v };
  res
}
"#;
    let check = assert_v50_tri_regime_bijection(src);
    let lifted_cnf = format_cnf(&check.lifted);
    assert!(
        !lifted_cnf.contains("__axiom_enum_tag"),
        "Lifted CNF must never leak __axiom_enum_tag:\n{lifted_cnf}"
    );
}

#[test]
fn test_v50_p1_codec_02_mutual_block_enum_cnf_idempotency_and_permutation_invariance() {
    for fn_name in ["alpha_step", "zeta_step", "m_step", "a0_step", "b9_step", "k3_step"] {
        let src_type_first = format!(
            r#"
mod mutual_adt
mutual {{
  type Ordering = Less | Equal | Greater
  fn {fn_name}(o: Ordering) -> Ordering with [pure] {{
    match o {{
      case Less => Equal,
      case Equal => Greater,
      case Greater => Less,
    }}
  }}
}}
"#
        );
        let src_fn_first = format!(
            r#"
mod mutual_adt
mutual {{
  fn {fn_name}(o: Ordering) -> Ordering with [pure] {{
    match o {{
      case Less => Equal,
      case Equal => Greater,
      case Greater => Less,
    }}
  }}
  type Ordering = Less | Equal | Greater
}}
"#
        );

        let p_tf = parse_surface(&src_type_first).expect("parse type-first mutual");
        let p_ff = parse_surface(&src_fn_first).expect("parse fn-first mutual");

        let c_tf1 = format_cnf(&p_tf);
        let c_ff1 = format_cnf(&p_ff);
        assert_eq!(c_tf1, c_ff1, "CNF must be identical regardless of mutual member order");

        let p_tf2 = parse_surface(&c_tf1).expect("reparse mutual CNF");
        let c_tf2 = format_cnf(&p_tf2);
        assert_eq!(c_tf1, c_tf2, "Mutual CNF must be strictly idempotent");

        let w_tf = surface_to_wire(&p_tf).expect("wire type-first");
        let w_ff = surface_to_wire(&p_ff).expect("wire fn-first");
        let w_cnf = surface_to_wire(&p_tf2).expect("wire reparsed CNF");
        assert_eq!(w_tf, w_ff);
        assert_eq!(w_tf, w_cnf);

        let _ = assert_v50_tri_regime_bijection(&src_type_first);
        let _ = assert_v50_tri_regime_bijection(&src_fn_first);
    }
}

#[test]
fn test_v50_overloaded_option_variants_and_nested_struct_payloads() {
    let src = r#"
mod overloaded_options

type SpanU64 = { start: u64, len: u64 }
type OptionU64 = None | Some { val: u64 }
type OptionI64 = None | Some { val: i64 }
type OptionF64 = None | Some { val: f64 }
type OptionSpan = NoSpan | HasSpan { span: SpanU64, ok: bool }

fn make_i64(flag: bool, v: i64) -> OptionI64 with [pure] {
  if flag then Some { val: v } else None
}

fn make_f64(flag: bool, v: f64) -> OptionF64 with [pure] {
  if flag then Some { val: v } else None
}

fn unwrap_span_len(opt: OptionSpan) -> u64 with [pure] {
  match opt {
    case NoSpan => 0,
    case HasSpan { ok, span } => if ok then span.len else 0,
  }
}

fn make_no_span() -> OptionSpan with [pure] {
  NoSpan
}
"#;
    assert_v50_tri_regime_bijection(src);
}

#[test]
fn test_v50_non_exhaustive_and_invalid_enum_matches_rejected_with_e0104() {
    // 1. 2-of-3 variants on `Ordering` (missing `Greater`, no `_`)
    let two_of_three = r#"
mod bad_ord
type Ordering = Less | Equal | Greater
fn f(o: Ordering) -> u64 with [pure] {
  match o {
    case Less => 1,
    case Equal => 2,
  }
}
"#;
    let parsed_ord = parse_surface(two_of_three).expect("Syntactically parses before lowering");
    let err_ord = surface_to_wire(&parsed_ord)
        .expect_err("2-of-3 match on Ordering must fail with E0104");
    assert_eq!(err_ord.error_code, "E0104_NON_EXHAUSTIVE_MATCH");

    // 2. Sneak attempt: manual SurfaceModule using `SurfacePattern::Var("Equal")` for 2nd arm
    let manual_sneak = SurfaceModule {
        name: "sneak".into(),
        decls: vec![
            SurfaceDecl::EnumDef {
                name: "Ordering".into(),
                type_params: vec![],
                variants: vec![
                    SurfaceVariant {
                        name: "Less".into(),
                        fields: vec![],
                    },
                    SurfaceVariant {
                        name: "Equal".into(),
                        fields: vec![],
                    },
                    SurfaceVariant {
                        name: "Greater".into(),
                        fields: vec![],
                    },
                ],
            },
            SurfaceDecl::Func(SurfaceFunc {
                name: "f".into(),
                type_params: vec![],
                params: vec![SurfaceParam {
                    name: "o".into(),
                    ty: "Ordering".into(),
                    is_borrow: false,
                }],
                ret_type: "u64".into(),
                effects: vec!["pure".into()],
                requires: vec![],
                ensures: vec![],
                body: SurfaceExpr::Match {
                    scrutinee: Box::new(SurfaceExpr::Var("o".into())),
                    arms: vec![
                        SurfaceMatchArm {
                            pattern: SurfacePattern::Var("Less".into()),
                            body: SurfaceExpr::ConstU64(1),
                        },
                        SurfaceMatchArm {
                            pattern: SurfacePattern::Var("Equal".into()),
                            body: SurfaceExpr::ConstU64(2),
                        },
                    ],
                },
            }),
        ],
    };
    let err_sneak = surface_to_wire(&manual_sneak)
        .expect_err("Manual Var('Equal') sneak must NOT be treated as catch-all");
    assert_eq!(err_sneak.error_code, "E0104_NON_EXHAUSTIVE_MATCH");

    // 3. 1-of-2 variants on `OptionU64` (missing `None`)
    let missing_none = r#"
mod bad_opt
type OptionU64 = None | Some { val: u64 }
fn f(x: OptionU64) -> u64 {
  match x {
    case Some { val } => val,
  }
}
"#;
    let err_opt = surface_to_wire(&parse_surface(missing_none).unwrap()).unwrap_err();
    assert_eq!(err_opt.error_code, "E0104_NON_EXHAUSTIVE_MATCH");

    // 4. Unknown variant constructor on `OptionU64`
    let unknown_var = r#"
mod bad_var
type OptionU64 = None | Some { val: u64 }
fn f(x: OptionU64) -> u64 {
  match x {
    case None => 0,
    case Bogus { val } => val,
  }
}
"#;
    let err_unk = surface_to_wire(&parse_surface(unknown_var).unwrap()).unwrap_err();
    assert_eq!(err_unk.error_code, "E0104_NON_EXHAUSTIVE_MATCH");

    // 5. Unknown payload field on `Some`
    let unknown_field = r#"
mod bad_field
type OptionU64 = None | Some { val: u64 }
fn f(x: OptionU64) -> u64 {
  match x {
    case None => 0,
    case Some { nope } => nope,
  }
}
"#;
    let err_fld = surface_to_wire(&parse_surface(unknown_field).unwrap()).unwrap_err();
    assert_eq!(err_fld.error_code, "E0104_NON_EXHAUSTIVE_MATCH");

    // 6. Missing `{ ... }` destructuring on payload variant `Some`
    let bare_payload_var = r#"
mod bad_bare
type OptionU64 = None | Some { val: u64 }
fn f(x: OptionU64) -> u64 {
  match x {
    case None => 0,
    case Some => 1,
  }
}
"#;
    let err_bare = surface_to_wire(&parse_surface(bare_payload_var).unwrap()).unwrap_err();
    assert_eq!(err_bare.error_code, "E0104_NON_EXHAUSTIVE_MATCH");
}

fn arb_v50_module() -> impl Strategy<Value = String> {
    let elem_ty = prop_oneof![
        Just("u8"),
        Just("u16"),
        Just("u32"),
        Just("u64"),
        Just("i8"),
        Just("i16"),
        Just("i32"),
        Just("i64"),
        Just("f32"),
        Just("f64"),
        Just("bool"),
    ];

    (
        prop::bool::ANY,
        elem_ty.clone(),
        elem_ty,
        2..=4usize,
        0..1000u64,
        0..1000u64,
        prop::bool::ANY,
    )
        .prop_map(
            |(has_use, ro_elem, rw_elem, num_variants, c0, c1, use_wildcard)| {
                let mut src = String::from("mod prop_v50\n");
                if has_use {
                    src.push_str("use axiom_std\n");
                }

                // Build a 2..=4 variant sum type
                let mut v_defs = Vec::new();
                for vi in 0..num_variants {
                    if vi % 2 == 0 {
                        v_defs.push(format!("V{vi}"));
                    } else {
                        v_defs.push(format!("V{vi} {{ f{vi}: u64 }}"));
                    }
                }
                src.push_str(&format!("type MySum = {}\n", v_defs.join(" | ")));

                // Function 1: constructs a variant using slice signatures
                src.push_str(&format!(
                    "fn build_sum(s_in: &[{ro_elem}], s_out: &mut [{rw_elem}], x: u64) -> MySum with [mem] {{\n  if x <= {c0} then V0 else V1 {{ f1: x + {c1} }}\n}}\n"
                ));

                // Function 2: matches on MySum
                src.push_str("fn eval_sum(v: MySum, d: u64) -> u64 with [pure] {\n  match v {\n");
                if use_wildcard && num_variants >= 3 {
                    src.push_str(&format!("    case V0 => d + {c0},\n"));
                    src.push_str("    case V1 { f1 } => f1 + d,\n");
                    src.push_str(&format!("    case _ => {c1},\n"));
                } else {
                    for vi in 0..num_variants {
                        if vi % 2 == 0 {
                            src.push_str(&format!("    case V{vi} => d + {},\n", c0 + (vi as u64)));
                        } else {
                            src.push_str(&format!(
                                "    case V{vi} {{ f{vi} }} => f{vi} + {},\n",
                                c1 + (vi as u64)
                            ));
                        }
                    }
                }
                src.push_str("  }\n}\n");
                src
            },
        )
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(200))]

    #[test]
    fn prop_v50_slices_use_and_enums_tri_regime_bijection(src in arb_v50_module()) {
        let _ = assert_v50_tri_regime_bijection(&src);
    }
}
