#![forbid(unsafe_code)]
#![allow(clippy::uninlined_format_args)]

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_codec::wire::parse_wire_sexpr;
use axiom_perceus::pipeline::run_memory_passes;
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
fn test_rosetta_03_perceus_tree_fusion_pipeline_integration() {
    let root = workspace_root();
    let fixture_path = root
        .join("fixtures")
        .join("rosetta")
        .join("03_perceus_tree_fusion")
        .join("tree_fusion.wire");

    assert!(fixture_path.exists(), "Missing fixture: {}", fixture_path.display());
    let raw_wire = fs::read_to_string(&fixture_path).expect("Failed reading tree_fusion.wire");
    let mut module = parse_wire_sexpr(&raw_wire).expect("Failed parsing tree_fusion.wire");

    assert!(!module.decls.is_empty());

    let summary = run_memory_passes(&mut module).expect("run_memory_passes failed on tree_fusion.wire");

    assert_eq!(summary.module_hash, module.hash);
    println!("Rosetta tree fusion memory pass summary: {:?}", summary);
}

#[test]
fn test_end_to_end_pipeline_with_regions_borrows_fbip_and_exclusivity() {
    // A complete module containing:
    // 1. TypeDef Point = { x: i64, y: i64 }
    // 2. TypeDef Tree = { val: i64, left: u64, right: u64 }
    // 3. func inspect(t: Tree) -> i64 (read-only traversal -> inferred borrow)
    // 4. func scoped_point() -> i64 (region scratchpad with scalar field extraction)
    // 5. func mutate_point() -> unit (LetMut with AssignMut)
    let inspect_fn = WireFunc::new(
        "inspect",
        vec!["Tree".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "val".into()),
    );

    let scoped_fn = WireFunc::new(
        "scoped_point",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::RegionAlloc(
                    "r".into(),
                    "Point".into(),
                    vec![WireExpr::ConstI64(10), WireExpr::ConstI64(20)],
                )),
                Box::new(WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "x".into())),
            )),
        ),
    );

    let mutate_fn = WireFunc::new(
        "mutate_point",
        vec![],
        "unit",
        vec![],
        WireExpr::LetMut(
            Box::new(WireExpr::ConstI64(100)),
            Box::new(WireExpr::AssignMut(
                0,
                Box::new(WireExpr::ConstI64(200)),
                Box::new(WireExpr::ConstUnit),
            )),
        ),
    );

    let mut module = WireModule {
        hash: [1u8; 32],
        decls: vec![
            WireDecl::TypeDef {
                name: "Point".into(),
                fields: vec![("x".into(), "i64".into()), ("y".into(), "i64".into())],
            },
            WireDecl::TypeDef {
                name: "Tree".into(),
                fields: vec![
                    ("val".into(), "i64".into()),
                    ("left".into(), "u64".into()),
                    ("right".into(), "u64".into()),
                ],
            },
            WireDecl::Func(inspect_fn),
            WireDecl::Func(scoped_fn),
            WireDecl::Func(mutate_fn),
        ],
    };

    let summary = run_memory_passes(&mut module).expect("Pipeline failed on synthetic module");

    assert_eq!(summary.regions_checked, 1);
    assert_eq!(summary.borrows_inferred, 1);
    assert_eq!(summary.assign_muts_verified, 1);
    assert!(summary.exclusivity_checks_passed >= 1);
}
