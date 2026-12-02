#![forbid(unsafe_code)]

use axiom_codec::binwire::{decode_binwire, encode_binwire, HEADER_SIZE, OP_EFFECT};
use axiom_codec::isomorphism::{surface_to_wire, wire_to_surface};
use axiom_codec::parser::surface::{SurfaceDecl, SurfaceFunc, SurfaceModule, SurfaceParam, SurfaceExpr};
use axiom_codec::wire::{format_wire_sexpr, parse_wire_sexpr, WireDecl, WireModule};

#[test]
fn test_challenge_effect_empty_ops_roundtrip() {
    let effect = SurfaceDecl::EffectDef {
        name: "EmptyEffect".into(),
        ops: vec![],
    };

    let surf_mod = SurfaceModule {
        name: "test_empty_effect".into(),
        decls: vec![effect.clone()],
    };

    // Surface -> Wire
    let wire_mod = surface_to_wire(&surf_mod).expect("surface_to_wire empty effect");
    assert_eq!(wire_mod.decls.len(), 1);
    assert_eq!(wire_mod.decls[0], WireDecl::EffectDef {
        name: "EmptyEffect".into(),
        ops: vec![],
    });

    // Wire -> Surface
    let surf_back = wire_to_surface(&wire_mod).expect("wire_to_surface empty effect");
    assert_eq!(surf_back.decls[0], effect);

    // S-expression roundtrip
    let sexpr = format_wire_sexpr(&wire_mod);
    assert!(sexpr.contains("(effect \"EmptyEffect\""));
    let wire_from_sexpr = parse_wire_sexpr(&sexpr).expect("parse empty effect sexpr");
    assert_eq!(wire_from_sexpr.decls, wire_mod.decls);

    // BinWire roundtrip
    let bin = encode_binwire(&wire_mod).expect("encode empty effect binwire");
    assert!(bin.contains(&OP_EFFECT));
    let wire_from_bin = decode_binwire(&bin).expect("decode empty effect binwire");
    assert_eq!(wire_from_bin.decls, wire_mod.decls);
}

#[test]
fn test_challenge_effect_many_complex_ops_roundtrip() {
    let mut ops = Vec::new();
    for i in 0..50 {
        ops.push((
            format!("op_handler_{i}"),
            format!("fn(Map<String, Tuple<u64, i64>>, fn(bool) -> Result<unit, Err_{i}>) -> Option<f64>"),
        ));
    }

    let effect = SurfaceDecl::EffectDef {
        name: "MegaIO".into(),
        ops: ops.clone(),
    };

    let surf_mod = SurfaceModule {
        name: "mega_io_mod".into(),
        decls: vec![effect.clone()],
    };

    let wire_mod = surface_to_wire(&surf_mod).expect("surface_to_wire mega effect");
    let surf_back = wire_to_surface(&wire_mod).expect("wire_to_surface mega effect");
    assert_eq!(surf_back.decls[0], effect);

    let sexpr = format_wire_sexpr(&wire_mod);
    let wire_from_sexpr = parse_wire_sexpr(&sexpr).expect("parse mega effect sexpr");
    assert_eq!(wire_from_sexpr.decls, wire_mod.decls);

    let bin = encode_binwire(&wire_mod).expect("encode mega effect binwire");
    let wire_from_bin = decode_binwire(&bin).expect("decode mega effect binwire");
    assert_eq!(wire_from_bin.decls, wire_mod.decls);
}

#[test]
fn test_challenge_interleaved_declarations_tri_regime() {
    let type_a = SurfaceDecl::TypeDef {
        name: "TypeA".into(),
        type_params: vec![],
        fields: vec![("x".into(), "u64".into())],
    };
    let eff_1 = SurfaceDecl::EffectDef {
        name: "Eff1".into(),
        ops: vec![("op1".into(), "fn() -> unit".into())],
    };
    let fn_a = SurfaceDecl::Func(SurfaceFunc {
        name: "fn_a".into(),
        type_params: vec![],
        params: vec![SurfaceParam {
            name: "a".into(),
            ty: "u64".into(),
            is_borrow: false,
        }],
        ret_type: "u64".into(),
        effects: vec!["Eff1".into()],
        requires: vec![],
        ensures: vec![],
        body: SurfaceExpr::Var("a".into()),
    });
    let eff_2 = SurfaceDecl::EffectDef {
        name: "Eff2".into(),
        ops: vec![
            ("read".into(), "fn(u64) -> u8".into()),
            ("write".into(), "fn(u64, u8) -> unit".into()),
        ],
    };

    let surf_mod = SurfaceModule {
        name: "interleaved_mod".into(),
        decls: vec![type_a, eff_1, fn_a, eff_2],
    };

    let wire_mod = surface_to_wire(&surf_mod).expect("surface_to_wire interleaved");
    assert_eq!(wire_mod.decls.len(), 4);

    let sexpr = format_wire_sexpr(&wire_mod);
    let wire_from_sexpr = parse_wire_sexpr(&sexpr).expect("parse interleaved sexpr");
    assert_eq!(wire_from_sexpr.decls, wire_mod.decls);

    let bin = encode_binwire(&wire_mod).expect("encode interleaved binwire");
    let wire_from_bin = decode_binwire(&bin).expect("decode interleaved binwire");
    assert_eq!(wire_from_bin.decls, wire_mod.decls);

    let surf_back = wire_to_surface(&wire_from_bin).expect("wire_to_surface interleaved");
    assert_eq!(surf_back.decls.len(), 4);
}

#[test]
fn test_challenge_binwire_op_effect_malformed_truncated_robustness() {
    let wire_mod = WireModule {
        hash: [7u8; 32],
        decls: vec![WireDecl::EffectDef {
            name: "Logger".into(),
            ops: vec![("log".into(), "fn(String) -> unit".into())],
        }],
    };

    let valid_bytes = encode_binwire(&wire_mod).expect("encode binwire");
    assert!(valid_bytes.contains(&OP_EFFECT));

    // Find position of OP_EFFECT inside payload (past 40-byte header where minor_version == 0x04 == OP_EFFECT)
    let op_idx = HEADER_SIZE
        + valid_bytes[HEADER_SIZE..]
            .iter()
            .position(|&b| b == OP_EFFECT)
            .expect("find OP_EFFECT");

    // 1. Truncate exactly at OP_EFFECT
    let truncated_at_op = &valid_bytes[..op_idx + 1];
    let res = decode_binwire(truncated_at_op);
    assert!(res.is_err(), "Decoding truncated at OP_EFFECT must fail gracefully");

    // 2. Truncate inside name
    let truncated_in_name = &valid_bytes[..op_idx + 4];
    let res = decode_binwire(truncated_in_name);
    assert!(res.is_err(), "Decoding truncated in name must fail gracefully");

    // 3. Test adversarial huge op_count with valid checksum
    let mut tampered = valid_bytes.clone();
    // Locate the op_count u32 after "Logger" string
    // "Logger" encoded as u32 length (6) + 6 bytes "Logger" = 10 bytes after OP_EFFECT
    let op_count_pos = op_idx + 1 + 4 + 6;
    if op_count_pos + 4 <= tampered.len() {
        // Set op_count to 0x7FFFFFFF (2 billion)
        tampered[op_count_pos..op_count_pos + 4].copy_from_slice(&0x7FFFFFFFu32.to_le_bytes());
        // Recompute blake3 checksum at offset 8
        let payload = &tampered[40..];
        let new_hash = blake3::hash(payload);
        tampered[8..40].copy_from_slice(new_hash.as_bytes());

        // Decode must reject with unexpected EOF or safe_capacity clamp without OOM
        let res = decode_binwire(&tampered);
        assert!(res.is_err(), "Adversarial giant op_count must be caught and rejected cleanly");
    }
}
