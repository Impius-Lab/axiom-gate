use axiom_codec::binwire::codec::{OP_CONST_U64, OP_FUNC, OP_MODULE, OP_RET};
use axiom_codec::binwire::{decode_binwire, encode_binwire, BINWIRE_MAGIC, BINWIRE_VERSION_MAJOR, HEADER_SIZE};
use axiom_codec::cnf_format::format_cnf;
use axiom_codec::isomorphism::{lower_expr, lift_expr, surface_to_wire, wire_to_surface, LexicalEnv};
use axiom_codec::parser::{parse_surface, SurfaceDecl, SurfaceExpr, SurfaceFunc, SurfaceModule, SurfaceParam};
use axiom_codec::wire::{format_wire_sexpr, parse_wire_expr, parse_wire_sexpr, WireDecl, WireExpr};

fn assert_tri_regime_bijection(src: &str) {
    let surface_1 = parse_surface(src).expect("parse_surface failed on initial source");
    let cnf_1 = format_cnf(&surface_1);
    let surface_cnf = parse_surface(&cnf_1).expect("parse_surface failed on format_cnf output");
    let wire_1 = surface_to_wire(&surface_cnf).expect("surface_to_wire failed");

    let sexpr = format_wire_sexpr(&wire_1);
    let wire_from_sexpr = parse_wire_sexpr(&sexpr).expect("parse_wire_sexpr failed");
    assert_eq!(wire_1.decls, wire_from_sexpr.decls, "Wire <-> S-expr mismatch:\n{sexpr}");
    assert_eq!(wire_1.hash, wire_from_sexpr.hash);

    let binwire = encode_binwire(&wire_1).expect("encode_binwire failed");
    let wire_from_bin = decode_binwire(&binwire).expect("decode_binwire failed");
    assert_eq!(wire_1.decls, wire_from_bin.decls, "Wire <-> BinWire mismatch");
    assert_eq!(wire_1.hash, wire_from_bin.hash);

    let lifted = wire_to_surface(&wire_from_bin).expect("wire_to_surface failed");
    let cnf_lifted = format_cnf(&lifted);
    let reparsed = parse_surface(&cnf_lifted).expect("Reparsing lifted CNF failed");
    let wire_2 = surface_to_wire(&reparsed).expect("Re-lowering lifted Surface failed");
    assert_eq!(wire_1.decls, wire_2.decls, "Alpha-normalized Wire AST mismatch after full roundtrip:\n{cnf_lifted}");
    assert_eq!(wire_1.hash, wire_2.hash);
}

#[test]
fn test_swm_007_effect_def_tri_regime_roundtrip() {
    let src = r#"mod EffectsMod

eff Console = {
  print: (u64) -> unit,
  read_line: () -> u64,
}

fn log_val(x: u64) -> unit with [Console] {
  ()
}
"#;
    let parsed = parse_surface(src).expect("eff declaration must parse");
    assert!(
        parsed
            .decls
            .iter()
            .any(|d| matches!(d, SurfaceDecl::EffectDef { name, ops } if name == "Console" && ops.len() == 2))
    );
    assert_tri_regime_bijection(src);
}

#[test]
fn test_swm_007_record_construct_and_dialect_attrs_bijection() {
    let src = r#"mod RecordAndAttrsMod

type Point = {
  x: u64,
  y: u64,
}

type EmptyRec = {
}

fn make_and_run(a: u64, b: u64) -> u64 with [pure] {
  let p = Point { x: a, y: b };
  let _e = EmptyRec {};
  let d = tensor.matmul(p.x, p.y) @["layout": "row_major", "note": "tile\n16\"x\"16\\ok"];
  d
}
"#;
    assert_tri_regime_bijection(src);

    // Also verify standalone lower_expr <-> lift_expr without module TypeDef context
    let standalone_mod = parse_surface(
        "mod S\nfn f(a: u64) -> u64 { let p = AdHoc { left: a, right: 2 }; p.left }\n",
    )
    .unwrap();
    let wire = surface_to_wire(&standalone_mod).unwrap();
    let lifted = wire_to_surface(&wire).unwrap();
    let formatted = format_cnf(&lifted);
    assert!(
        formatted.contains("AdHoc { left: v_1, right: 2 }"),
        "Standalone RecordConstruct must survive lift -> format_cnf: {formatted}"
    );
    let reparsed = parse_surface(&formatted).expect("Formatted standalone record must re-parse");
    assert_eq!(surface_to_wire(&reparsed).unwrap().decls, wire.decls);
}

#[test]
fn test_swm_007_mutual_block_tri_regime_bijection() {
    let src = r#"mod MutualMod

mutual {
  fn is_even(n: u64) -> bool with [pure] {
    if n == 0 then true else is_odd(n - 1)
  }

  fn is_odd(n: u64) -> bool with [pure] {
    if n == 0 then false else is_even(n - 1)
  }
}
"#;
    let surface = parse_surface(src).unwrap();
    let wire = surface_to_wire(&surface).unwrap();

    let sexpr = format_wire_sexpr(&wire);
    assert!(sexpr.contains("(mutual\n"), "Wire S-expr must emit (mutual ...): {sexpr}");

    let wire_from_sexpr = parse_wire_sexpr(&sexpr).unwrap();
    assert_eq!(wire.decls, wire_from_sexpr.decls);

    let bin = encode_binwire(&wire).unwrap();
    let wire_from_bin = decode_binwire(&bin).unwrap();
    assert_eq!(wire.decls, wire_from_bin.decls);

    let lifted = wire_to_surface(&wire_from_bin).unwrap();
    assert_eq!(lifted.decls.len(), 1);
    assert!(matches!(&lifted.decls[0], SurfaceDecl::MutualBlock(members) if members.len() == 2));

    assert_tri_regime_bijection(src);
}

#[test]
fn test_swm_007_formatter_precedence_parenthesization() {
    let src = r#"mod PrecMod

fn calc(c: bool, x: i64) -> i64 with [pure] {
  let a = (2 * (if c then 3 else 4)) + 5;
  let b = (if c then 10 else 20) * 3;
  let d = -(x - (-1));
  let mut m = a + b + d;
  let r = (m = m + 1; m) * 2;
  r
}
"#;
    let parsed_1 = parse_surface(src).expect("Initial precedence test module must parse");
    let cnf = format_cnf(&parsed_1);
    let parsed_2 = parse_surface(&cnf).expect("Formatted CNF must re-parse cleanly");

    let wire_1 = surface_to_wire(&parsed_1).unwrap();
    let wire_2 = surface_to_wire(&parsed_2).unwrap();
    assert_eq!(
        wire_1.decls, wire_2.decls,
        "Precedence tree mutated across format_cnf -> parse_surface!\nCNF:\n{cnf}"
    );
    assert_tri_regime_bijection(src);
}

#[test]
fn test_swm_007_string_escaping_prevents_surface_and_sexpr_injection() {
    let tricky = "quote:\" slash:\\ newline:\n cr:\r tab:\t sexpr:\") (call \"pwned\" 1)";
    let src = format!(
        "mod EscMod\nfn msg() -> u64 with [pure] {{\n  let _s = \"{}\";\n  42\n}}\n",
        tricky
            .replace('\\', "\\\\")
            .replace('"', "\\\"")
            .replace('\n', "\\n")
            .replace('\r', "\\r")
            .replace('\t', "\\t")
    );
    let parsed = parse_surface(&src).expect("Escaped surface string must parse");
    if let SurfaceDecl::Func(f) = &parsed.decls[0] {
        if let SurfaceExpr::Let { val, .. } = &f.body {
            assert_eq!(val.as_ref(), &SurfaceExpr::StringLit(tricky.to_string()));
        } else {
            panic!("Expected Let");
        }
    }
    assert_tri_regime_bijection(&src);
}

#[test]
fn test_swm_025_loop_theta_lexical_env_binders_and_bijection() {
    let src = r#"mod LoopMod

fn sum_to(n: u64) -> u64 with [pure] {
  loop(i = 0, acc = 0; i <= n; acc + i)
}
"#;
    let parsed = parse_surface(src).expect("loop(...) expression must parse");
    let wire = surface_to_wire(&parsed).expect("surface_to_wire must lower loop");
    let WireDecl::Func(f) = &wire.decls[0] else {
        panic!("Expected Func");
    };
    let WireExpr::DialectOp { dialect, op, args, .. } = &f.body else {
        panic!("Expected core.theta DialectOp");
    };
    assert_eq!(dialect, "core");
    assert_eq!(op, "theta");
    assert_eq!(args.len(), 4);
    // Stack inside cond/step: [n, i, acc] -> acc is Var(0), i is Var(1), n is Var(2)
    assert_eq!(args[2], WireExpr::Le(Box::new(WireExpr::Var(1)), Box::new(WireExpr::Var(2))));
    assert_eq!(args[3], WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::Var(1))));

    // Also test standalone lower_expr -> lift_expr
    let mut env = LexicalEnv::new();
    env.push("n");
    if let SurfaceDecl::Func(sf) = &parsed.decls[0] {
        let lowered = lower_expr(&sf.body, &mut env).unwrap();
        let lifted = lift_expr(&lowered, 1);
        assert!(matches!(lifted, SurfaceExpr::Loop { ref init, .. } if init.len() == 2));
    }

    assert_tri_regime_bijection(src);
}

#[test]
fn test_swm_024_binwire_decode_expr_recursion_depth_cap() {
    let mut payload = Vec::new();
    payload.push(OP_MODULE);
    payload.extend_from_slice(&1u32.to_le_bytes()); // 1 decl
    payload.push(OP_FUNC);
    // name = "f"
    payload.extend_from_slice(&1u32.to_le_bytes());
    payload.push(b'f');
    // 0 params
    payload.extend_from_slice(&0u32.to_le_bytes());
    // ret = "u64"
    payload.extend_from_slice(&3u32.to_le_bytes());
    payload.extend_from_slice(b"u64");
    // 0 effects, 0 requires, 0 ensures
    payload.extend_from_slice(&0u32.to_le_bytes());
    payload.extend_from_slice(&0u32.to_le_bytes());
    payload.extend_from_slice(&0u32.to_le_bytes());
    // 300 nested OP_RET opcodes (> 256 limit)
    payload.extend(std::iter::repeat_n(OP_RET, 300));
    payload.push(OP_CONST_U64);
    payload.extend_from_slice(&42u64.to_le_bytes());

    let digest = *blake3::hash(&payload).as_bytes();
    let mut bytes = Vec::with_capacity(HEADER_SIZE + payload.len());
    bytes.extend_from_slice(&BINWIRE_MAGIC);
    bytes.push(BINWIRE_VERSION_MAJOR);
    bytes.push(0x02);
    bytes.extend_from_slice(&0u16.to_le_bytes());
    bytes.extend_from_slice(&digest);
    bytes.extend_from_slice(&payload);

    let err = decode_binwire(&bytes).expect_err("300 nested BinWire exprs must hit recursion cap");
    assert_eq!(err.error_code, "E0103_RECURSION_LIMIT_EXCEEDED");

    // Also test BinWire v0.4 (BINWIRE_VERSION_MINOR) recursion depth cap
    let mut payload_v04 = Vec::new();
    payload_v04.push(OP_MODULE);
    payload_v04.extend_from_slice(&1u32.to_le_bytes());
    payload_v04.push(OP_FUNC);
    payload_v04.extend_from_slice(&1u32.to_le_bytes());
    payload_v04.push(b'f');
    payload_v04.extend_from_slice(&0u32.to_le_bytes()); // 0 type_params in v0.4
    payload_v04.extend_from_slice(&0u32.to_le_bytes()); // 0 params
    payload_v04.extend_from_slice(&3u32.to_le_bytes());
    payload_v04.extend_from_slice(b"u64");
    payload_v04.extend_from_slice(&0u32.to_le_bytes());
    payload_v04.extend_from_slice(&0u32.to_le_bytes());
    payload_v04.extend_from_slice(&0u32.to_le_bytes());
    payload_v04.extend(std::iter::repeat_n(OP_RET, 300));
    payload_v04.push(OP_CONST_U64);
    payload_v04.extend_from_slice(&42u64.to_le_bytes());

    let digest_v04 = *blake3::hash(&payload_v04).as_bytes();
    let mut bytes_v04 = Vec::with_capacity(HEADER_SIZE + payload_v04.len());
    bytes_v04.extend_from_slice(&BINWIRE_MAGIC);
    bytes_v04.push(BINWIRE_VERSION_MAJOR);
    bytes_v04.push(0x04);
    bytes_v04.extend_from_slice(&0u16.to_le_bytes());
    bytes_v04.extend_from_slice(&digest_v04);
    bytes_v04.extend_from_slice(&payload_v04);

    let err_v04 =
        decode_binwire(&bytes_v04).expect_err("300 nested BinWire v0.4 exprs must hit recursion cap");
    assert_eq!(err_v04.error_code, "E0103_RECURSION_LIMIT_EXCEEDED");
}

#[test]
fn test_swm_053_binwire_checked_add_and_trailing_bytes_rejected() {
    let parsed = parse_surface("mod T\nfn ok() -> u64 { 1 }\n").unwrap();
    let wire = surface_to_wire(&parsed).unwrap();
    let encoded = encode_binwire(&wire).unwrap();

    // Append trailing unconsumed garbage bytes and recompute valid BLAKE3 header checksum
    let mut payload_with_trailing = encoded[HEADER_SIZE..].to_vec();
    payload_with_trailing.extend_from_slice(&[0xDE, 0xAD, 0xBE, 0xEF]);
    let new_digest = *blake3::hash(&payload_with_trailing).as_bytes();

    let mut forged = Vec::with_capacity(HEADER_SIZE + payload_with_trailing.len());
    forged.extend_from_slice(&encoded[..8]);
    forged.extend_from_slice(&new_digest);
    forged.extend_from_slice(&payload_with_trailing);

    let err = decode_binwire(&forged).expect_err("Trailing bytes in BinWire payload must be rejected");
    assert_eq!(err.error_code, "E0203_TRAILING_BYTES");
}

#[test]
fn test_swm_025_surface_to_wire_rejects_unbound_identifiers_and_misplaced_ret() {
    // 1. Undeclared identifier in function body
    let bad_body = parse_surface("mod M\nfn f(x: u64) -> u64 { x + ghost }\n").unwrap();
    let err_body = surface_to_wire(&bad_body).expect_err("Unbound body identifier must fail");
    assert_eq!(err_body.error_code, "E0103_UNDEFINED_IDENTIFIER");

    // 2. Undeclared identifier in `req` precondition
    let bad_req = parse_surface("mod M\nfn f(x: u64) -> u64 req ghost > 0 { x }\n").unwrap();
    let err_req = surface_to_wire(&bad_req).expect_err("Unbound req identifier must fail");
    assert_eq!(err_req.error_code, "E0103_UNDEFINED_IDENTIFIER");

    // 3. Undeclared non-`ret` identifier in `ens` postcondition
    let bad_ens = parse_surface("mod M\nfn f(x: u64) -> u64 ens ret > ghost { x }\n").unwrap();
    let err_ens = surface_to_wire(&bad_ens).expect_err("Unbound ens identifier must fail");
    assert_eq!(err_ens.error_code, "E0103_UNDEFINED_IDENTIFIER");

    // 4. `ret` inside `req` precondition must be rejected unless bound as a parameter
    let ret_in_req = parse_surface("mod M\nfn f(x: u64) -> u64 req ret > 0 { x }\n").unwrap();
    let err_ret_req = surface_to_wire(&ret_in_req).expect_err("`ret` in req must fail");
    assert_eq!(err_ret_req.error_code, "E0103_UNDEFINED_IDENTIFIER");

    // 5. Constructed `SurfaceExpr::Var("ret")` inside body must be rejected unless locally bound
    let manual_ret_body = SurfaceModule {
        name: "M".into(),
        decls: vec![SurfaceDecl::Func(SurfaceFunc {
            name: "f".into(),
            type_params: vec![],
            params: vec![SurfaceParam {
                name: "x".into(),
                ty: "u64".into(),
                is_borrow: false,
            }],
            ret_type: "u64".into(),
            effects: vec!["pure".into()],
            requires: vec![],
            ensures: vec![],
            body: SurfaceExpr::Var("ret".into()),
        })],
    };
    let err_ret_body = surface_to_wire(&manual_ret_body).expect_err("Unbound `ret` var in body must fail");
    assert_eq!(err_ret_body.error_code, "E0103_UNDEFINED_IDENTIFIER");

    // 6. Valid `ret` in `ens` postcondition succeeds as `WireExpr::FreeVar("ret")`
    let ok_ens = parse_surface("mod M\nfn f(x: u64) -> u64 ens ret >= x { x }\n").unwrap();
    let wire_ok = surface_to_wire(&ok_ens).expect("`ret` in ens must lower cleanly");
    if let WireDecl::Func(wf) = &wire_ok.decls[0] {
        assert_eq!(
            wf.ensures[0],
            WireExpr::Binary(
                ">=".into(),
                Box::new(WireExpr::FreeVar("ret".into())),
                Box::new(WireExpr::Var(0)),
            )
        );
    } else {
        panic!("Expected WireDecl::Func");
    }

    // 7. Standalone `lower_expr` remains open for expression-level bijective tests
    let mut open_env = LexicalEnv::new();
    assert_eq!(
        lower_expr(&SurfaceExpr::Var("open_free".into()), &mut open_env).unwrap(),
        WireExpr::FreeVar("open_free".into())
    );
}

#[test]
fn test_swm_062_sexpr_rejects_missing_or_string_indices() {
    let malformed_cases = [
        "(var)",
        "(var \"bogus\")",
        "(var bogus)",
        "(dup)",
        "(dup \"bogus\")",
        "(dup bogus)",
        "(drop)",
        "(drop \"bogus\")",
        "(drop bogus)",
        "(drop_reuse)",
        "(drop_reuse \"bogus\")",
        "(drop_reuse bogus)",
        "(reuse \"bogus\" \"Node\" 1)",
        "(reuse bogus \"Node\" 1)",
        "(assign_mut \"bogus\" 1 2)",
        "(assign_mut bogus 1 2)",
    ];

    for case in malformed_cases {
        let err = parse_wire_expr(case)
            .expect_err(&format!("Malformed S-expr index `{case}` must be rejected"));
        assert_eq!(
            err.error_code, "E0103_INVALID_SYNTAX",
            "Unexpected error code for `{case}`: {err:?}"
        );
    }
}

#[test]
fn test_spec02_let_in_separator_parses_and_normalizes_to_cnf() {
    let src = "mod main\n\nfn nested(x: u64) -> u64 with [pure] {\n  let v_1 = x + 1 in let v_2 = v_1 + 2 in let v_3 = v_2 + 3 in v_3\n}\n";
    let parsed = parse_surface(src).expect("`let ... in ...` separator must parse cleanly");
    let wire = surface_to_wire(&parsed).expect("`let ... in ...` bindings must lower with closed scope");
    let cnf = format_cnf(&parsed);
    assert!(
        cnf.contains("let v_1 = x + 1;\n"),
        "format_cnf must normalize `let ... in` to canonical `;` separator: {cnf}"
    );
    let reparsed = parse_surface(&cnf).expect("CNF output must re-parse cleanly");
    let wire_cnf = surface_to_wire(&reparsed).expect("CNF output must lower identically");
    assert_eq!(wire.decls, wire_cnf.decls);
}
