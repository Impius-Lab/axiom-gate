use axiom_codec::binwire::{
    decode_binwire, encode_binwire, BINWIRE_MAGIC, BINWIRE_VERSION_MAJOR, HEADER_SIZE,
};
use axiom_codec::isomorphism::{lift_expr, lower_expr, LexicalEnv};
use axiom_codec::lexer::{tokenize, TokenKind};
use axiom_codec::parser::parse_surface;
use axiom_codec::wire::{WireDecl, WireExpr, WireFunc, WireModule};

// =========================================================================
// 1. Single-Token Lexer Stress Tests
// =========================================================================

#[test]
fn test_lexer_unusual_symbols_and_control_chars() {
    let unmapped_chars = [
        '$', '~', '?', '\\', '`',
        '\x00', '\x01', '\x02', '\x1F', // Control chars
        '🚀', '🔥', 'λ', '∀', '∃', 'é', 'ñ', '中', '文', // Non-ASCII
    ];

    for ch in unmapped_chars {
        let src = format!("let x = {ch};");
        let res = tokenize(&src);
        assert!(res.is_err(), "Expected error for character '{ch}', got {res:?}");
        let diag = res.unwrap_err();
        assert_eq!(diag.error_code, "E0101_UNEXPECTED_TOKEN");
        assert_eq!(diag.status, "PARSE_ERROR");
        assert_eq!(diag.schema, "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json");
        // Verify JSON serializability
        let json_str = serde_json::to_string(&diag).expect("Must serialize to JSON");
        assert!(json_str.contains("E0101_UNEXPECTED_TOKEN"));
    }
}

#[test]
fn test_lexer_giant_identifiers_and_literals() {
    // 10,000-character identifier
    let giant_ident = "x".repeat(10_000);
    let src = format!("fn {giant_ident}() {{}}");
    let tokens = tokenize(&src).expect("Giant identifier should lex cleanly");
    assert_eq!(tokens[1].kind, TokenKind::Ident(giant_ident));

    // Integer overflow beyond u64::MAX
    let int_overflow = "999999999999999999999999999999999999999999999999999999999999";
    let res = tokenize(int_overflow);
    assert!(res.is_err(), "Integer overflow must return error");
    let diag = res.unwrap_err();
    assert_eq!(diag.error_code, "E0102_INVALID_LITERAL");

    // Hex overflow
    let hex_overflow = "0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF";
    let res = tokenize(hex_overflow);
    assert!(res.is_err(), "Hex overflow must return error");
    let diag = res.unwrap_err();
    assert_eq!(diag.error_code, "E0102_INVALID_LITERAL");
}

#[test]
fn test_lexer_string_corner_cases() {
    // Unterminated string at EOF
    let unterminated = "\"hello world without closing quote";
    let res = tokenize(unterminated);
    assert!(res.is_err());
    let diag = res.unwrap_err();
    assert_eq!(diag.error_code, "E0100_UNEXPECTED_EOF");

    // Trailing escape backslash at EOF
    let trailing_escape = "\"hello world\\";
    let res = tokenize(trailing_escape);
    assert!(res.is_err());
    let diag = res.unwrap_err();
    assert_eq!(diag.error_code, "E0100_UNEXPECTED_EOF");

    // Valid escape sequences
    let valid_escapes = "\"line1\\nline2\\tline3\\\\line4\\\"line5\"";
    let tokens = tokenize(valid_escapes).expect("Valid escapes must lex");
    match &tokens[0].kind {
        TokenKind::StringLit(s) => {
            assert_eq!(s, "line1\nline2\tline3\\line4\"line5");
        }
        _ => panic!("Expected StringLit"),
    }
}

// =========================================================================
// 2. Pratt Parser & DiagnosticGraph Stress Tests
// =========================================================================

#[test]
fn test_parser_severely_corrupted_inputs_emit_diagnostic_graph() {
    let malformed_snippets = [
        "mod",
        "mod 123",
        "mod foo bar",
        "fn",
        "fn ()",
        "fn 123()",
        "fn foo(",
        "fn foo(x)",
        "fn foo(x:)",
        "fn foo(x: u64",
        "fn foo() ->",
        "fn foo() -> [u64",
        "fn foo() -> [u64;",
        "fn foo() with",
        "fn foo() with [",
        "fn foo() with [pure",
        "fn foo() req",
        "fn foo() req {",
        "fn foo() ens",
        "fn foo() {",
        "fn foo() { let }",
        "fn foo() { let = 10; }",
        "fn foo() { let x }",
        "fn foo() { let x = ; }",
        "fn foo() { let x = 10; }",
        "fn foo() { if }",
        "fn foo() { if 1 }",
        "fn foo() { if 1 then }",
        "fn foo() { if 1 then 2 }",
        "fn foo() { if 1 then 2 else }",
        "fn foo() { 1 + }",
        "fn foo() { 1 + * 2 }",
        "fn foo() { * 2 }",
        "fn foo() { ! }",
        "fn foo() { - }",
        "fn foo() { x. }",
        "type",
        "type 123",
        "type T",
        "type T =",
        "type T = {",
        "type T = { a }",
        "type T = { a: }",
        "type T = { a: u64",
        "mutual",
        "mutual 123",
        "mutual {",
        "mutual { fn bad( }",
        "fn foo() { (1 + ) }",
        "fn foo() { ((1) }",
        "fn foo() { { }",
        "$$$###@@@ invalid gibberish @@@###$$$",
    ];

    for (i, snippet) in malformed_snippets.iter().enumerate() {
        let res = parse_surface(snippet);
        assert!(
            res.is_err(),
            "Snippet #{i} '{snippet}' was expected to fail, but succeeded!"
        );
        let diag = res.unwrap_err();

        // Verify DiagnosticGraph specification conformance
        assert_eq!(
            diag.schema,
            "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json",
            "Snippet #{i} schema mismatch"
        );
        assert_eq!(diag.status, "PARSE_ERROR", "Snippet #{i} status mismatch");
        assert!(
            diag.error_code.starts_with("E01"),
            "Snippet #{i} error_code '{}' must start with E01",
            diag.error_code
        );
        assert!(
            diag.source_span.start_line >= 1,
            "Snippet #{i} span start_line must be >= 1"
        );

        // Verify structured JSON serialization
        let json_value: serde_json::Value =
            serde_json::to_value(&diag).expect("Must serialize to serde_json::Value");
        assert_eq!(json_value["$schema"], "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json");
        assert_eq!(json_value["status"], "PARSE_ERROR");
        assert!(json_value["error_code"].is_string());
        assert!(json_value["message"].is_string());
    }
}

#[test]
fn test_parser_deep_nesting_stress() {
    // 60 levels of nested parentheses: (((... 42 ...)))
    let mut expr = "42".to_string();
    for _ in 0..60 {
        expr = format!("({expr})");
    }
    let src = format!("fn deep_parens() -> u64 {{ {expr} }}");
    let res = parse_surface(&src);
    assert!(res.is_ok(), "60 levels of nested parens should parse without panic: {res:?}");

    // 60 levels of nested binary additions: 1 + 1 + 1 + ...
    let bin_chain = (0..60).map(|_| "1").collect::<Vec<_>>().join(" + ");
    let src_bin = format!("fn deep_bin() -> u64 {{ {bin_chain} }}");
    let res_bin = parse_surface(&src_bin);
    assert!(res_bin.is_ok(), "60 levels of binary chain should parse without panic");

    // 40 levels of nested let expressions
    let mut let_chain = "v_40".to_string();
    for i in (1..=40).rev() {
        let_chain = format!("let v_{i} = {i}; {let_chain}");
    }
    let src_let = format!("fn deep_lets() -> u64 {{ {let_chain} }}");
    let res_let = parse_surface(&src_let);
    assert!(res_let.is_ok(), "40 levels of nested lets should parse without panic");
}

// =========================================================================
// 3. Bijective Isomorphism & de Bruijn Indexing Stress Tests
// =========================================================================

#[test]
fn test_deep_debruijn_indexing_at_depth_30() {
    // Construct a wire expression with 30 nested let expressions
    // let v_1 = 1 in let v_2 = 2 in ... let v_30 = 30 in (v_1 + v_30)
    // Note: v_30 is Var(0) (innermost), v_1 is Var(29) (outermost)
    let depth = 30;
    let mut body = WireExpr::Add(
        Box::new(WireExpr::Var(depth - 1)), // v_1
        Box::new(WireExpr::Var(0)),         // v_30
    );

    for i in (0..depth).rev() {
        body = WireExpr::Let(
            Box::new(WireExpr::ConstU64(i as u64 + 1)),
            Box::new(body),
        );
    }

    // 1. Lift Wire -> Surface: T_{B -> A}
    let surface = lift_expr(&body, 0);

    // 2. Lower Surface -> Wire: T_{A -> B}
    let mut env = LexicalEnv::new();
    let roundtrip = lower_expr(&surface, &mut env).expect("Lowering 30-level AST must succeed");

    // 3. Assert mathematical equality: T_{A -> B}(T_{B -> A}(Q)) == Q
    assert_eq!(body, roundtrip, "Bijective isomorphism failed at depth 30!");
}

#[test]
fn test_all_wire_expr_variants_roundtrip() {
    // Test comprehensive WireExpr constructors in isolation and combinations
    let test_cases = vec![
        WireExpr::ConstU64(999_999_999),
        WireExpr::ConstI64(-123_456_789),
        WireExpr::ConstF64(std::f64::consts::PI.to_bits()),
        WireExpr::ConstBool(true),
        WireExpr::ConstBool(false),
        WireExpr::ConstUnit,
        WireExpr::StringLit("canonical string content".into()),
        WireExpr::Call("compute_hash".into(), vec![WireExpr::ConstU64(1), WireExpr::ConstU64(2)]),
        WireExpr::Add(Box::new(WireExpr::ConstU64(10)), Box::new(WireExpr::ConstU64(20))),
        WireExpr::Sub(Box::new(WireExpr::ConstU64(30)), Box::new(WireExpr::ConstU64(10))),
        WireExpr::Mul(Box::new(WireExpr::ConstU64(5)), Box::new(WireExpr::ConstU64(6))),
        WireExpr::Le(Box::new(WireExpr::ConstU64(1)), Box::new(WireExpr::ConstU64(2))),
        WireExpr::Eq(Box::new(WireExpr::ConstU64(3)), Box::new(WireExpr::ConstU64(3))),
        WireExpr::Binary("^".into(), Box::new(WireExpr::ConstU64(7)), Box::new(WireExpr::ConstU64(8))),
        WireExpr::Unary("!".into(), Box::new(WireExpr::ConstBool(false))),
        WireExpr::Block(vec![WireExpr::ConstU64(1), WireExpr::ConstU64(2)]),
        WireExpr::Ret(Box::new(WireExpr::ConstU64(42))),
        WireExpr::FieldAccess(Box::new(WireExpr::FreeVar("record_val".into())), "field_a".into()),
        WireExpr::Let(
            Box::new(WireExpr::ConstU64(10)),
            Box::new(WireExpr::DropReuse(0)),
        ),
        WireExpr::Let(
            Box::new(WireExpr::ConstU64(10)),
            Box::new(WireExpr::Reuse(0, "Node".into(), vec![WireExpr::ConstU64(42)])),
        ),
        WireExpr::Let(
            Box::new(WireExpr::ConstU64(10)),
            Box::new(WireExpr::Dup(0)),
        ),
        WireExpr::Let(
            Box::new(WireExpr::ConstU64(10)),
            Box::new(WireExpr::Drop(0)),
        ),
        WireExpr::RegionScope("r".into(), Box::new(WireExpr::ConstU64(42))),
        WireExpr::RegionAlloc("r".into(), "Node".into(), vec![WireExpr::ConstU64(42)]),
        WireExpr::LetMut(Box::new(WireExpr::ConstU64(10)), Box::new(WireExpr::Var(0))),
        WireExpr::LetMut(
            Box::new(WireExpr::ConstU64(10)),
            Box::new(WireExpr::AssignMut(0, Box::new(WireExpr::ConstU64(20)), Box::new(WireExpr::Var(0)))),
        ),
    ];

    for (idx, wire) in test_cases.iter().enumerate() {
        let surface = lift_expr(wire, 0);
        let mut env = LexicalEnv::new();
        let roundtrip = lower_expr(&surface, &mut env)
            .unwrap_or_else(|e| panic!("Failed roundtripping case #{idx}: {e:?}"));
        assert_eq!(wire, &roundtrip, "Failed bijective roundtrip on case #{idx}");
    }
}

// =========================================================================
// 4. BinWire Codec Stress Tests
// =========================================================================

#[test]
fn test_binwire_corrupted_header_lengths() {
    for len in 0..HEADER_SIZE {
        let truncated = vec![0u8; len];
        let res = decode_binwire(&truncated);
        assert!(res.is_err(), "Length {len} should fail truncated check");
        let diag = res.unwrap_err();
        assert_eq!(diag.error_code, "E0204_TRUNCATED_STREAM");
    }
}

#[test]
fn test_binwire_invalid_magic_bytes() {
    let invalid_magics = [
        [0x00, 0x00, 0x00, 0x00],
        *b"BXIO",
        *b"WASM",
        [0xFF, 0xFF, 0xFF, 0xFF],
    ];

    let mut buf = vec![0u8; HEADER_SIZE + 10];
    for magic in invalid_magics {
        buf[0..4].copy_from_slice(&magic);
        let res = decode_binwire(&buf);
        assert!(res.is_err());
        let diag = res.unwrap_err();
        assert_eq!(diag.error_code, "E0200_INVALID_MAGIC");
    }
}

#[test]
fn test_binwire_unsupported_major_version() {
    let mut buf = vec![0u8; HEADER_SIZE + 10];
    buf[0..4].copy_from_slice(&BINWIRE_MAGIC);
    for bad_ver in [1u8, 2u8, 42u8, 255u8] {
        buf[4] = bad_ver;
        let res = decode_binwire(&buf);
        assert!(res.is_err());
        let diag = res.unwrap_err();
        assert_eq!(diag.error_code, "E0201_UNSUPPORTED_VERSION");
    }
}

#[test]
fn test_binwire_payload_tampering_blake3_detection() {
    let func = WireFunc::new(
        "tamper_test",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstU64(1))),
    );

    let original_mod = WireModule {
        hash: [1u8; 32],
        decls: vec![WireDecl::Func(func)],
    };

    let bytes = encode_binwire(&original_mod).expect("Encode must succeed");
    assert!(bytes.len() > HEADER_SIZE);

    // 1. Bit flip at first byte of payload
    let mut tampered_first = bytes.clone();
    tampered_first[HEADER_SIZE] ^= 0x01;
    let res = decode_binwire(&tampered_first);
    assert!(res.is_err());
    assert_eq!(res.unwrap_err().error_code, "E0202_CHECKSUM_MISMATCH");

    // 2. Bit flip at middle of payload
    let mut tampered_mid = bytes.clone();
    let mid_idx = HEADER_SIZE + (bytes.len() - HEADER_SIZE) / 2;
    tampered_mid[mid_idx] ^= 0x80;
    let res = decode_binwire(&tampered_mid);
    assert!(res.is_err());
    assert_eq!(res.unwrap_err().error_code, "E0202_CHECKSUM_MISMATCH");

    // 3. Bit flip at last byte of payload
    let mut tampered_last = bytes.clone();
    let last_idx = bytes.len() - 1;
    tampered_last[last_idx] ^= 0xFF;
    let res = decode_binwire(&tampered_last);
    assert!(res.is_err());
    assert_eq!(res.unwrap_err().error_code, "E0202_CHECKSUM_MISMATCH");

    // 4. Corrupt each byte in the 32-byte BLAKE3 checksum field (bytes 8..40)
    for chk_idx in 8..40 {
        let mut tampered_chk = bytes.clone();
        tampered_chk[chk_idx] ^= 0x42;
        let res = decode_binwire(&tampered_chk);
        assert!(res.is_err(), "Checksum byte {chk_idx} modification must be detected");
        assert_eq!(res.unwrap_err().error_code, "E0202_CHECKSUM_MISMATCH");
    }

    // 5. Truncate payload
    let truncated_payload = &bytes[0..bytes.len() - 1];
    let res = decode_binwire(truncated_payload);
    assert!(res.is_err());
    assert_eq!(res.unwrap_err().error_code, "E0202_CHECKSUM_MISMATCH");

    // 6. Append byte to payload
    let mut extended = bytes.clone();
    extended.push(0x00);
    let res = decode_binwire(&extended);
    assert!(res.is_err());
    assert_eq!(res.unwrap_err().error_code, "E0202_CHECKSUM_MISMATCH");
}

#[test]
fn test_binwire_malformed_opcodes_with_valid_checksum() {
    // Craft payloads that have valid BLAKE3 checksums in header, but invalid opcode structure
    let bad_payloads = [
        vec![0xFF],                     // Invalid root opcode (not OP_MODULE)
        vec![0x01],                     // OP_MODULE truncated (no decl_count)
        vec![0x01, 0x05, 0x00, 0x00, 0x00], // OP_MODULE claiming 5 decls, but empty
        vec![0x01, 0x01, 0x00, 0x00, 0x00, 0xFE], // Unknown decl opcode 0xFE
        vec![0x01, 0x01, 0x00, 0x00, 0x00, 0x02, 0xFF, 0xFF, 0xFF, 0xFF], // String length overflow
    ];

    for (idx, payload) in bad_payloads.iter().enumerate() {
        let payload_digest = *blake3::hash(payload).as_bytes();
        let mut buf = Vec::with_capacity(HEADER_SIZE + payload.len());
        buf.extend_from_slice(&BINWIRE_MAGIC);
        buf.push(BINWIRE_VERSION_MAJOR);
        buf.push(1); // minor
        buf.extend_from_slice(&0u16.to_le_bytes());
        buf.extend_from_slice(&payload_digest);
        buf.extend_from_slice(payload);

        let res = decode_binwire(&buf);
        assert!(
            res.is_err(),
            "Malformed opcode payload #{idx} should return Err, not succeed"
        );
        let diag = res.unwrap_err();
        assert!(
            diag.error_code == "E0203_MALFORMED_OPCODE" || diag.error_code == "E0204_TRUNCATED_STREAM",
            "Payload #{idx} returned unexpected error code {}",
            diag.error_code
        );
    }
}

// =========================================================================
// 5. Recursion Limit, Topological CNF & S-Expression Codec Tests
// =========================================================================

#[test]
fn test_parser_recursion_depth_limit_exceeded_diagnostic_graph() {
    let mut expr = "42".to_string();
    for _ in 0..1000 {
        expr = format!("({expr})");
    }
    let src = format!("fn deep_overflow() {{ {expr} }}");
    let res = parse_surface(&src);
    assert!(res.is_err(), "1000 levels of nested parens must fail with depth limit");
    let diag = res.unwrap_err();
    assert_eq!(diag.status, "PARSE_ERROR");
    assert_eq!(diag.error_code, "E0103_RECURSION_LIMIT_EXCEEDED");
    assert_eq!(diag.schema, "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json");
}

#[test]
fn test_parser_recursion_limit_custom_depth() {
    use axiom_codec::lexer::tokenize;
    use axiom_codec::parser::Parser;

    let src = "fn f() { (((42))) }";
    let tokens = tokenize(src).unwrap();
    let mut parser = Parser::with_max_depth(tokens, 2);
    let res = parser.parse_module();
    assert!(res.is_err());
    let diag = res.unwrap_err();
    assert_eq!(diag.error_code, "E0103_RECURSION_LIMIT_EXCEEDED");

    let tokens2 = tokenize(src).unwrap();
    let mut parser2 = Parser::with_max_depth(tokens2, 10);
    let res2 = parser2.parse_module();
    assert!(res2.is_ok());
}

#[test]
fn test_cnf_dependency_sorting_preserves_zero_forward_references() {
    use axiom_codec::cnf_format::format_cnf;

    let src = "mod Test\nfn run(t: Task) -> bool with [pure] {\n  t.active\n}\ntype Task = {\n  active: bool,\n}\n";
    let module = parse_surface(src).unwrap();
    let formatted = format_cnf(&module);
    let task_pos = formatted.find("type Task").expect("Task must be present");
    let run_pos = formatted.find("fn run").expect("run must be present");
    assert!(task_pos < run_pos, "type Task must precede fn run to satisfy Invariant 2");
}

#[test]
fn test_cnf_blake3_tie_breaking_for_independent_declarations() {
    use axiom_codec::cnf_format::format_cnf;

    let src1 = "mod Test\ntype Zebra = {\n  x: u64,\n}\ntype Apple = {\n  y: u64,\n}\n";
    let src2 = "mod Test\ntype Apple = {\n  y: u64,\n}\ntype Zebra = {\n  x: u64,\n}\n";

    let mod1 = parse_surface(src1).unwrap();
    let mod2 = parse_surface(src2).unwrap();

    let cnf1 = format_cnf(&mod1);
    let cnf2 = format_cnf(&mod2);

    assert_eq!(cnf1, cnf2, "CNF output must be 100% deterministic regardless of input order");
}

#[test]
fn test_wire_sexpr_all_variants_roundtrip() {
    use axiom_codec::wire::{format_wire_sexpr, parse_wire_sexpr};

    let sample_module = WireModule {
        hash: [0x42; 32],
        decls: vec![
            WireDecl::TypeDef {
                name: "Point".into(),
                fields: vec![("x".into(), "u64".into()), ("y".into(), "u64".into())],
            },
            WireDecl::Func(WireFunc::new(
                "compute",
                vec!["Point".into(), "u64".into()],
                "u64",
                vec!["pure".into()],
                WireExpr::Let(
                    Box::new(WireExpr::Add(
                        Box::new(WireExpr::FieldAccess(Box::new(WireExpr::Var(1)), "x".into())),
                        Box::new(WireExpr::Var(0)),
                    )),
                    Box::new(WireExpr::Mul(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstU64(2)))),
                ),
            )),
        ],
    };

    let sexpr = format_wire_sexpr(&sample_module);
    let parsed = parse_wire_sexpr(&sexpr).expect("Must parse wire sexpr");
    assert_eq!(sample_module.decls, parsed.decls);
    assert_eq!(sample_module.hash, parsed.hash);
}

#[test]
fn test_wire_sexpr_depth_limit() {
    use axiom_codec::wire::parse_wire_expr;

    let mut nested = "42".to_string();
    for _ in 0..1000 {
        nested = format!("(add {nested} 1)");
    }
    let res = parse_wire_expr(&nested);
    assert!(res.is_err());
    let diag = res.unwrap_err();
    assert_eq!(diag.error_code, "E0105_RECURSION_LIMIT_EXCEEDED");
}

#[test]
fn test_adversarial_ens_ret_tri_regime_roundtrip() {
    use axiom_codec::cnf_format::format_cnf;
    use axiom_codec::isomorphism::{surface_to_wire, wire_to_surface};
    use axiom_codec::wire::{format_wire_sexpr, parse_wire_sexpr};

    let src = r#"mod canonical_module

fn bar() -> u64
  ens ret > 0 {
  1
}
"#;

    let surface_1 = parse_surface(src).expect("Parse surface source with ens ret > 0");
    let cnf_1 = format_cnf(&surface_1);
    assert!(cnf_1.contains("ens ret > 0"));

    let wire_1 = surface_to_wire(&surface_1).expect("Surface to wire");
    let sexpr = format_wire_sexpr(&wire_1);
    assert!(sexpr.contains("(ens (bin \">\" (free_var \"ret\") (const_u64 0)))"));

    let wire_from_sexpr = parse_wire_sexpr(&sexpr).expect("Parse wire sexpr");
    assert_eq!(wire_1.decls, wire_from_sexpr.decls);

    let binwire = encode_binwire(&wire_1).expect("Encode binwire");
    let wire_from_bin = decode_binwire(&binwire).expect("Decode binwire");
    assert_eq!(wire_1.decls, wire_from_bin.decls);

    let surface_2 = wire_to_surface(&wire_from_bin).expect("Wire to surface");
    let cnf_2 = format_cnf(&surface_2);
    assert_eq!(cnf_1, cnf_2);

    let surface_3 = parse_surface(&cnf_2).expect("Reparse CNF output");
    let wire_2 = surface_to_wire(&surface_3).expect("Re-lower reparsed CNF");
    assert_eq!(wire_1.decls, wire_2.decls);
    assert_eq!(wire_1.hash, wire_2.hash);
}


