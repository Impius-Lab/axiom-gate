use axiom_codec::binwire::{decode_binwire, encode_binwire, HEADER_SIZE};
use axiom_codec::cnf_format::format_cnf;
use axiom_codec::isomorphism::{surface_to_wire, wire_to_surface};
use axiom_codec::parser::parse_surface;
use axiom_codec::wire::{format_wire_sexpr, parse_wire_sexpr};
use std::fs;
use std::path::{Path, PathBuf};

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

#[test]
fn test_all_five_rosetta_fixtures_full_tri_regime_roundtrip() {
    let root = workspace_root();
    let rosetta_dir = root.join("fixtures").join("rosetta");

    let modules = [
        ("01_tensor_matmul", "matmul", "NeuralCore"),
        ("02_agent_task_scheduler", "scheduler", "AgentScheduler"),
        ("03_perceus_tree_fusion", "tree_fusion", "TreeFusion"),
        ("04_merkle_dag_consensus", "consensus", "MerkleConsensus"),
        ("05_verified_crypto_keccak", "keccak", "CryptoKeccak"),
    ];

    for (dir_name, file_name, expected_mod_name) in &modules {
        let mod_dir = rosetta_dir.join(dir_name);
        let axiom_path = mod_dir.join(format!("{file_name}.axiom"));
        let wire_path = mod_dir.join(format!("{file_name}.wire"));
        let binwire_path = mod_dir.join(format!("{file_name}.binwire"));

        assert!(axiom_path.exists(), "Missing fixture: {}", axiom_path.display());
        assert!(wire_path.exists(), "Missing wire fixture: {}", wire_path.display());
        assert!(binwire_path.exists(), "Missing binwire fixture: {}", binwire_path.display());

        let raw_src = fs::read_to_string(&axiom_path).unwrap();

        // Step 1: Parse Surface .axiom
        let surface_mod = parse_surface(&raw_src).unwrap_or_else(|e| {
            panic!("Failed parsing fixture {file_name}.axiom: {e:?}");
        });
        assert_eq!(&surface_mod.name, expected_mod_name);
        assert!(!surface_mod.decls.is_empty(), "Fixture declarations must not be empty");

        // Step 2: Format CNF & check idempotence
        let cnf_1 = format_cnf(&surface_mod);
        let surface_from_cnf = parse_surface(&cnf_1).expect("CNF output must be parseable");
        let cnf_2 = format_cnf(&surface_from_cnf);
        assert_eq!(cnf_1, cnf_2, "CNF formatting must be idempotent for {file_name}");
        assert_eq!(raw_src.trim(), cnf_1.trim(), "Fixture {file_name}.axiom is not in CNF format");

        // Step 3: Lower Surface -> Wire
        let wire_mod = surface_to_wire(&surface_mod).unwrap_or_else(|e| {
            panic!("Failed lowering {file_name} to wire: {e:?}");
        });
        assert_eq!(wire_mod.decls.len(), surface_mod.decls.len());

        // Step 4: Serialize Wire -> S-expression
        let wire_sexpr = format_wire_sexpr(&wire_mod);
        assert!(wire_sexpr.starts_with("(module "));
        assert!(wire_sexpr.ends_with(")\n"));

        // Verify parenthesis balance in S-expression
        let l_count = wire_sexpr.chars().filter(|&c| c == '(').count();
        let r_count = wire_sexpr.chars().filter(|&c| c == ')').count();
        assert_eq!(l_count, r_count, "S-expression parenthesis balance mismatch in {file_name}");

        // Step 4b: Parse Wire S-expression and assert exact match
        let parsed_wire = parse_wire_sexpr(&wire_sexpr).unwrap_or_else(|e| {
            panic!("Failed parsing S-expression for {file_name}: {e:?}");
        });
        assert_eq!(wire_mod.decls, parsed_wire.decls, "Wire S-expr roundtrip mismatch in {file_name}");

        let disk_wire_src = fs::read_to_string(&wire_path).unwrap();
        let disk_wire_mod = parse_wire_sexpr(&disk_wire_src).unwrap_or_else(|e| {
            panic!("Failed parsing disk wire fixture {file_name}.wire: {e:?}");
        });
        assert_eq!(wire_mod.decls, disk_wire_mod.decls, "Disk wire mismatch in {file_name}");

        // Step 5: Encode Wire -> BinWire
        let binwire_bytes = encode_binwire(&wire_mod).unwrap_or_else(|e| {
            panic!("Failed encoding {file_name} to BinWire: {e:?}");
        });
        assert!(binwire_bytes.len() >= HEADER_SIZE);
        assert_eq!(&binwire_bytes[0..4], b"AXIO");
        assert_eq!(binwire_bytes[4], 0); // major
        assert_eq!(binwire_bytes[5], axiom_codec::binwire::BINWIRE_VERSION_MINOR); // minor

        // Step 6: Decode BinWire back to WireModule
        let decoded_wire = decode_binwire(&binwire_bytes).unwrap_or_else(|e| {
            panic!("Failed decoding BinWire for {file_name}: {e:?}");
        });
        assert_eq!(wire_mod.decls, decoded_wire.decls, "BinWire roundtrip lost declarations in {file_name}");

        // Step 7: Lift Wire -> Surface
        let lifted_surface = wire_to_surface(&decoded_wire).unwrap_or_else(|e| {
            panic!("Failed lifting {file_name} to surface: {e:?}");
        });
        assert_eq!(lifted_surface.decls.len(), surface_mod.decls.len());

        // Step 8: Lower lifted surface again and assert exact Wire equality
        let re_lowered = surface_to_wire(&lifted_surface).unwrap();
        assert_eq!(wire_mod.decls, re_lowered.decls, "Bijective isomorphism failed on fixture {file_name}");
    }
}
