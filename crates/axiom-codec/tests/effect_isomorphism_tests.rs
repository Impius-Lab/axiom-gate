#![forbid(unsafe_code)]

use axiom_codec::binwire::{decode_binwire, encode_binwire, OP_EFFECT};
use axiom_codec::isomorphism::{surface_to_wire, wire_to_surface};
use axiom_codec::parser::surface::{SurfaceDecl, SurfaceModule};
use axiom_codec::wire::{format_wire_sexpr, parse_wire_sexpr, WireDecl};

#[test]
fn test_rev_cor_001_effect_def_tri_regime_isomorphism() {
    let effect_surface = SurfaceDecl::EffectDef {
        name: "Console".into(),
        ops: vec![
            ("log".into(), "fn(u64) -> unit".into()),
            ("flush".into(), "fn() -> unit".into()),
        ],
    };

    let surf_mod = SurfaceModule {
        name: "test_effect_mod".into(),
        decls: vec![effect_surface.clone()],
    };

    // 1. Surface -> Wire
    let wire_mod = surface_to_wire(&surf_mod).expect("surface_to_wire should succeed");
    assert_eq!(wire_mod.decls.len(), 1);
    match &wire_mod.decls[0] {
        WireDecl::EffectDef { name, ops } => {
            assert_eq!(name, "Console");
            assert_eq!(ops.len(), 2);
            assert_eq!(ops[0], ("log".to_string(), "fn(u64) -> unit".to_string()));
            assert_eq!(ops[1], ("flush".to_string(), "fn() -> unit".to_string()));
        }
        _ => panic!("Expected WireDecl::EffectDef"),
    }

    // 2. Wire -> Surface
    let surf_back = wire_to_surface(&wire_mod).expect("wire_to_surface should succeed");
    assert_eq!(surf_back.name, "canonical_module");
    assert_eq!(surf_back.decls.len(), 1);
    assert_eq!(surf_back.decls[0], effect_surface);

    // 3. Wire S-expression format & parse
    let sexpr = format_wire_sexpr(&wire_mod);
    assert!(sexpr.contains("(effect \"Console\""));
    assert!(sexpr.contains("(op \"log\" \"fn(u64) -> unit\")"));
    assert!(sexpr.contains("(op \"flush\" \"fn() -> unit\")"));

    let wire_from_sexpr = parse_wire_sexpr(&sexpr).expect("parse_wire_sexpr should succeed");
    assert_eq!(wire_from_sexpr.decls, wire_mod.decls);

    // 4. Wire -> BinWire -> Wire
    let bin_bytes = encode_binwire(&wire_mod).expect("encode_binwire should succeed");
    // Verify OP_EFFECT = 0x04 is present in the payload
    assert!(bin_bytes.contains(&OP_EFFECT));

    let wire_from_bin = decode_binwire(&bin_bytes).expect("decode_binwire should succeed");
    assert_eq!(wire_from_bin.decls, wire_mod.decls);

    // 5. Complete Tri-Regime cycle: BinWire -> Wire -> Surface == original
    let final_surf = wire_to_surface(&wire_from_bin).expect("final wire_to_surface should succeed");
    assert_eq!(final_surf.decls[0], effect_surface);
}
