#![forbid(unsafe_code)]

use axiom_codec::binwire::{
    decode_binwire, encode_binwire, BINWIRE_MAGIC, BINWIRE_VERSION_MAJOR, BINWIRE_VERSION_MINOR,
    HEADER_SIZE,
};
use axiom_codec::cnf_format::format_cnf;
use axiom_codec::isomorphism::{surface_to_wire, wire_to_surface};
use axiom_codec::parser::parse_surface;
use axiom_codec::wire::{
    format_wire_sexpr, parse_wire_sexpr, WireDecl, WireExpr, WireFunc, WireModule,
};

// =========================================================================
// Area 1: Deeply Nested Contract Expressions & Boolean Precedence
// =========================================================================

#[test]
fn test_challenge_contract_boolean_precedence_mutation() {
    // Contract with mixed && and ||: (a || b) && c
    let src = "mod test\n\nfn check(a: bool, b: bool, c: bool) -> bool\n  req (a || b) && c\n{\n  ret true\n}\n";
    let surface = parse_surface(src).expect("Should parse initial surface contract");
    let cnf = format_cnf(&surface);

    let reparsed = parse_surface(&cnf).expect("Should reparse CNF formatted output");
    let wire_orig = surface_to_wire(&surface).expect("Lower initial surface");
    let wire_reparsed = surface_to_wire(&reparsed).expect("Lower reparsed surface");

    // Empirical Bug: format_cnf strips parentheses from binary operators, mutating (a || b) && c to a || (b && c)
    assert_eq!(
        wire_orig.decls, wire_reparsed.decls,
        "Contract AST boolean precedence MUST be preserved across CNF formatting!"
    );
}

// =========================================================================
// Area 2: Hoare 'ens' Contracts Referencing 'ret'
// =========================================================================

#[test]
fn test_challenge_ensures_ret_cannot_be_parsed() {
    let src = "mod test\n\nfn abs(x: i64) -> i64\n  ens ret >= 0\n{\n  ret x\n}\n";
    let res = parse_surface(src);

    // Empirical Bug: parse_prefix treats 'ret' strictly as a prefix return statement, failing on 'ens ret >= 0'
    assert!(
        res.is_ok(),
        "parse_surface MUST be able to parse postcondition contracts referencing 'ret', but got: {:?}",
        res.err()
    );
}

// =========================================================================
// Area 3: FBIP Reuse Degradation
// =========================================================================

#[test]
fn test_challenge_fbip_reuse_degraded_to_call() {
    let wire = WireModule {
        hash: [0u8; 32],
        decls: vec![WireDecl::Func(WireFunc {
            name: "test_reuse".into(),
            params: vec!["u64".into()],
            param_borrows: vec![false],
            ret_type: "unit".into(),
            effects: vec![],
            requires: vec![],
            ensures: vec![],
            body: WireExpr::Reuse(0, "Node".into(), vec![WireExpr::ConstU64(42)]),
        })],
    };

    let surface = wire_to_surface(&wire).expect("Should lift wire to surface");
    let cnf = format_cnf(&surface);
    let reparsed = parse_surface(&cnf).expect("Should parse CNF output");
    let re_lowered = surface_to_wire(&reparsed).expect("Should re-lower to wire");

    // Empirical Bug: parse.rs lacks a handler for 'reuse', turning WireExpr::Reuse into WireExpr::Call("reuse", ...)
    assert_eq!(
        wire.decls, re_lowered.decls,
        "WireExpr::Reuse MUST be preserved across Surface CNF roundtrip!"
    );
}

// =========================================================================
// Area 4: RegionAlloc CNF Syntax Mismatch
// =========================================================================

#[test]
fn test_challenge_region_alloc_cnf_unparseable() {
    let src = "mod test\n\nfn test_alloc() -> unit\n{\n  reg r {\n    let node = alloc_reg(r, Node(1, 2));\n    node\n  }\n}\n";
    let surface = parse_surface(src).expect("Should parse alloc_reg with tuple constructor args");
    let cnf = format_cnf(&surface);

    let reparsed = parse_surface(&cnf);
    // Empirical Bug: format_cnf outputs alloc_reg(r, Node { 1, 2 }) without field names, which parse.rs rejects
    assert!(
        reparsed.is_ok(),
        "CNF output for alloc_reg MUST be parseable by parse_surface, but got: {:?}",
        reparsed.err()
    );
}

// =========================================================================
// Area 5: BinWire Unbounded Capacity Allocation DoS (OOM Abort)
// =========================================================================

#[test]
fn test_challenge_binwire_capacity_overflow_dos() {
    // A 45-byte payload with valid BLAKE3 checksum claiming u32::MAX declarations
    let payload = vec![0x01, 0xFF, 0xFF, 0xFF, 0xFF];
    let payload_digest = *blake3::hash(&payload).as_bytes();

    let mut buf = Vec::with_capacity(HEADER_SIZE + payload.len());
    buf.extend_from_slice(&BINWIRE_MAGIC);
    buf.push(BINWIRE_VERSION_MAJOR);
    buf.push(BINWIRE_VERSION_MINOR);
    buf.extend_from_slice(&0u16.to_le_bytes());
    buf.extend_from_slice(&payload_digest);
    buf.extend_from_slice(&payload);

    // Empirical Bug: decode_binwire calls Vec::with_capacity(4_294_967_295), attempting to allocate >1 TB RAM and aborting the process
    let res = decode_binwire(&buf);
    assert!(
        res.is_err(),
        "decode_binwire must cleanly reject malformed declaration count instead of aborting"
    );
}

// =========================================================================
// Passing Baseline & Regression Verifications
// =========================================================================

#[test]
fn test_pass_complex_borrows_and_contracts_wire_roundtrip() {
    let wire_src = r#"(module 0000000000000000000000000000000000000000000000000000000000000000
  (func "process"
    (params [u64; 25] u64 [u64; 25])
    (borrows true false true)
    (ret u64)
    (effects pure)
    (req (bin ">" (var 1) (const_u64 0)))
    (ens (bin ">" (free_var "ret") (var 1)))
    (body (ret (add (var 1) (const_u64 1))))
  )
)
"#;
    let wire = parse_wire_sexpr(wire_src).expect("Wire S-expr should parse");
    let bin = encode_binwire(&wire).expect("Should encode to binwire");
    let decoded_wire = decode_binwire(&bin).expect("Should decode from binwire");
    assert_eq!(wire.decls, decoded_wire.decls, "Wire <-> BinWire v0.2 roundtrip failed");

    let sexpr = format_wire_sexpr(&decoded_wire);
    let reparsed_wire = parse_wire_sexpr(&sexpr).expect("Wire S-expr reparse should succeed");
    assert_eq!(wire.decls, reparsed_wire.decls, "Wire S-expression roundtrip failed");
}

#[test]
fn test_pass_binwire_v01_legacy_compatibility() {
    let mut payload = Vec::new();
    payload.push(0x01); // OP_MODULE
    payload.extend_from_slice(&1u32.to_le_bytes()); // 1 decl
    payload.push(0x02); // OP_FUNC
    payload.extend_from_slice(&(10u32).to_le_bytes());
    payload.extend_from_slice(b"legacy_add");
    payload.extend_from_slice(&2u32.to_le_bytes());
    payload.extend_from_slice(&3u32.to_le_bytes());
    payload.extend_from_slice(b"u64");
    payload.extend_from_slice(&3u32.to_le_bytes());
    payload.extend_from_slice(b"u64");
    payload.extend_from_slice(&3u32.to_le_bytes());
    payload.extend_from_slice(b"u64");
    payload.extend_from_slice(&1u32.to_le_bytes());
    payload.extend_from_slice(&4u32.to_le_bytes());
    payload.extend_from_slice(b"pure");
    payload.push(0x60); // OP_ADD
    payload.push(0x10); // OP_VAR
    payload.extend_from_slice(&0u32.to_le_bytes());
    payload.push(0x10); // OP_VAR
    payload.extend_from_slice(&1u32.to_le_bytes());

    let payload_digest = *blake3::hash(&payload).as_bytes();

    let mut buf = Vec::with_capacity(HEADER_SIZE + payload.len());
    buf.extend_from_slice(&BINWIRE_MAGIC);
    buf.push(BINWIRE_VERSION_MAJOR);
    buf.push(0x01); // v0.1 legacy minor version
    buf.extend_from_slice(&0u16.to_le_bytes());
    buf.extend_from_slice(&payload_digest);
    buf.extend_from_slice(&payload);

    let wire_mod = decode_binwire(&buf).expect("Legacy v0.1 payload should decode cleanly");
    assert_eq!(wire_mod.decls.len(), 1);

    match &wire_mod.decls[0] {
        WireDecl::Func(f) => {
            assert_eq!(f.name, "legacy_add");
            assert_eq!(f.params, vec!["u64", "u64"]);
            assert_eq!(f.param_borrows, vec![false, false]);
            assert!(f.requires.is_empty());
            assert!(f.ensures.is_empty());
        }
        _ => panic!("Expected Func"),
    }
}

#[test]
fn test_pass_binwire_v01_and_v02_truncated_stream_error_handling() {
    let func = WireFunc {
        name: "test_trunc".into(),
        params: vec!["u64".into()],
        param_borrows: vec![true],
        ret_type: "u64".into(),
        effects: vec![],
        requires: vec![],
        ensures: vec![],
        body: WireExpr::ConstU64(42),
    };

    let module = WireModule {
        hash: [0u8; 32],
        decls: vec![WireDecl::Func(func)],
    };

    let encoded = encode_binwire(&module).expect("Encode must succeed");
    let payload = &encoded[HEADER_SIZE..];

    for cut in 0..payload.len() {
        let truncated = &payload[..cut];
        let digest = *blake3::hash(truncated).as_bytes();

        let mut buf = Vec::with_capacity(HEADER_SIZE + truncated.len());
        buf.extend_from_slice(&encoded[..8]);
        buf.extend_from_slice(&digest);
        buf.extend_from_slice(truncated);

        let res = decode_binwire(&buf);
        assert!(res.is_err());
        let diag = res.unwrap_err();
        assert!(
            diag.error_code == "E0203_MALFORMED_OPCODE" || diag.error_code == "E0204_TRUNCATED_STREAM",
            "Unexpected error code: {}",
            diag.error_code
        );
    }
}

#[test]
fn test_pass_let_mut_and_assign_mut_full_cycle() {
    let src = r#"mod test

fn mut_test(v_1: u64) -> u64 {
  let mut v_2 = v_1;
  v_2 = v_2 + 1;
  v_2
}
"#;
    let surface = parse_surface(src).expect("Should parse let mut and assign mut");
    let wire = surface_to_wire(&surface).expect("Should lower to wire");
    let lifted = wire_to_surface(&wire).expect("Should lift");
    let cnf = format_cnf(&lifted);
    let reparsed = parse_surface(&cnf).expect("Should re-parse CNF");
    let re_lowered = surface_to_wire(&reparsed).expect("Should re-lower");
    assert_eq!(wire.decls, re_lowered.decls);
}

#[test]
fn test_pass_region_scope_full_cycle() {
    let src = r#"mod test

fn test_reg(v_1: u64) -> u64 {
  reg r {
    v_1 + 1
  }
}
"#;
    let surface = parse_surface(src).expect("Should parse reg block");
    let wire = surface_to_wire(&surface).expect("Should lower reg block");
    let lifted = wire_to_surface(&wire).expect("Should lift");
    let cnf = format_cnf(&lifted);
    let reparsed = parse_surface(&cnf).expect("Should reparse CNF");
    let re_lowered = surface_to_wire(&reparsed).expect("Should re-lower");
    assert_eq!(wire.decls, re_lowered.decls);
}

#[test]
fn test_pass_dup_drop_block_roundtrip() {
    let src = r#"mod test

fn test_dup_drop(v_1: u64) -> u64 {
  dup(v_1);
  drop(v_1);
  v_1
}
"#;
    let surface = parse_surface(src).expect("Should parse dup/drop block");
    let wire = surface_to_wire(&surface).expect("Should lower dup/drop");
    let lifted = wire_to_surface(&wire).expect("Should lift dup/drop");
    let cnf = format_cnf(&lifted);
    let reparsed = parse_surface(&cnf).expect("Should reparse dup/drop CNF");
    let re_lowered = surface_to_wire(&reparsed).expect("Should re-lower dup/drop");
    assert_eq!(wire.decls, re_lowered.decls);
}
