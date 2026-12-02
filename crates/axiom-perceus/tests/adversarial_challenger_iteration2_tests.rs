#![forbid(unsafe_code)]
#![allow(clippy::uninlined_format_args)]

//! Milestone P2-M3a Iteration 2 Gate 2 Challenger Test Suite
//! Testing edge cases and potential loopholes in Iteration 2 remediation:
//! 1. Non-scalar field extraction bypass via heuristic `is_likely_scalar_field` (Pass 1)
//! 2. Non-scalar field extraction borrow inference bypass via `is_likely_scalar_field` (Pass 2)
//! 3. Shadowed region constructor reuse pairing across distinct scope instances (Pass 3)

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_perceus::borrow::infer_borrow_parameters;
use axiom_perceus::fbip::insert_perceus_dup_drop_and_reuse;
use axiom_perceus::region_escape::check_region_escape;

fn make_test_module(decls: Vec<WireDecl>) -> WireModule {
    WireModule {
        hash: [0xEE; 32],
        decls,
    }
}

#[test]
fn test_non_scalar_field_named_val_region_escape_soundness() {
    // Soundness probe:
    // A Container has field "val" of non-scalar type "Payload".
    // Inside `reg r`, both are allocated in region `r`.
    // Then `container.val` is extracted and returned across the region boundary.
    //
    // Soundness Requirement:
    // Because "val" has non-scalar type "Payload" (which was allocated in region r),
    // returning it MUST be rejected with RegionEscape!
    // If the compiler treats "val" as a scalar purely because the field name is "val",
    // it allows a region pointer to escape the arena teardown, causing a dangling pointer.
    let func = WireFunc::new(
        "escape_val",
        vec![],
        "Payload",
        vec!["pure".into()],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                // let payload = RegionAlloc("r", "Payload", [42])
                Box::new(WireExpr::RegionAlloc(
                    "r".into(),
                    "Payload".into(),
                    vec![WireExpr::ConstI64(42)],
                )),
                // let container = RegionAlloc("r", "Container", [payload])
                Box::new(WireExpr::Let(
                    Box::new(WireExpr::RegionAlloc(
                        "r".into(),
                        "Container".into(),
                        vec![WireExpr::Var(0)],
                    )),
                    // container.val (field name "val", but type is non-scalar Payload!)
                    Box::new(WireExpr::FieldAccess(
                        Box::new(WireExpr::Var(0)),
                        "val".into(),
                    )),
                )),
            )),
        ),
    );

    let module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Payload".into(),
            fields: vec![("data_value".into(), "i64".into())],
        },
        WireDecl::TypeDef {
            name: "Container".into(),
            fields: vec![("val".into(), "Payload".into())], // NON-SCALAR field!
        },
        WireDecl::Func(func),
    ]);

    let res = check_region_escape(&module);
    println!("DEBUG test_non_scalar_field_named_val_region_escape_soundness: res = {res:?}");
    assert!(
        res.is_err(),
        "SOUNDNESS HOLE: Non-scalar field 'val' of type 'Payload' allocated in region 'r' escaped region scope because 'val' was falsely assumed to be scalar by is_likely_scalar_field heuristic!"
    );
}

#[test]
fn test_non_scalar_field_named_data_borrow_soundness() {
    // Soundness probe:
    // A Container has field "data" of non-scalar type "Payload".
    // Function extract_data(c: Container) -> Payload returns c.data.
    //
    // Soundness Requirement:
    // Because c.data is a non-scalar heap/pointer type, returning c.data
    // transfers/escapes a heap component of c.
    // Therefore, parameter `c` MUST NOT be inferred as @borrow!
    // If `c` is inferred as @borrow, the caller will drop `c` after extract_data returns,
    // leading to use-after-free when using the returned Payload.
    let func = WireFunc::new(
        "extract_data",
        vec!["Container".into()],
        "Payload",
        vec!["pure".into()],
        WireExpr::FieldAccess(
            Box::new(WireExpr::Var(0)),
            "data".into(), // field name "data", but type is non-scalar Payload!
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Payload".into(),
            fields: vec![("num".into(), "i64".into())],
        },
        WireDecl::TypeDef {
            name: "Container".into(),
            fields: vec![("data".into(), "Payload".into())], // NON-SCALAR field!
        },
        WireDecl::Func(func),
    ]);

    let res = infer_borrow_parameters(&mut module).expect("Borrow inference must succeed");
    let borrows = res.per_function_borrows.get("extract_data").unwrap();
    println!("DEBUG test_non_scalar_field_named_data_borrow_soundness: borrows = {borrows:?}");
    assert!(
        !borrows[0],
        "SOUNDNESS HOLE: Parameter 'c' was inferred as @borrow even though non-scalar field 'c.data' is returned! This causes use-after-free when caller frees 'c'."
    );
}

#[test]
fn test_shadowed_region_reuse_across_nested_scopes() {
    // Adversarial Scenario:
    // Outer scope: reg r {
    //   let outer_tree = RegionAlloc("r", "Tree", [10]) (allocated in scope #1)
    //   Inner scope: reg r {
    //     Block([
    //       Drop(outer_tree), // dropping cell allocated in outer scope #1
    //       RegionAlloc("r", "Tree", [20]) // allocating in inner scope #2
    //     ])
    //   }
    // }
    //
    // Soundness Requirement:
    // Outer tree is allocated in outer region scope #1.
    // The inner allocation is in inner region scope #2.
    // When inner region scope #2 exits, scope #2's arena is destroyed/rolled back.
    // A cell from outer scope #1 must NEVER be paired with an allocation in inner scope #2 (or vice versa),
    // because doing so conflates distinct arena memory regions with different lifetimes!
    let func = WireFunc::new(
        "shadowed_reuse",
        vec![],
        "unit",
        vec![],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                // outer_tree in outer r
                Box::new(WireExpr::RegionAlloc(
                    "r".into(),
                    "Tree".into(),
                    vec![WireExpr::ConstI64(10)],
                )),
                // inner scope
                Box::new(WireExpr::RegionScope(
                    "r".into(),
                    Box::new(WireExpr::Block(vec![
                        WireExpr::Drop(0), // drop outer_tree
                        WireExpr::RegionAlloc(
                            "r".into(),
                            "Tree".into(),
                            vec![WireExpr::ConstI64(20)],
                        ),
                    ])),
                )),
            )),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![("val".into(), "i64".into())],
        },
        WireDecl::Func(func),
    ]);

    let stats = insert_perceus_dup_drop_and_reuse(&mut module)
        .expect("FBIP pass must run");
    println!("DEBUG test_shadowed_region_reuse_across_nested_scopes: reuse_pairs = {}", stats.reuse_pairs_formed);
    assert_eq!(
        stats.reuse_pairs_formed, 0,
        "SOUNDNESS HOLE: specialize_reuse paired outer region 'r' (scope #1) drop with inner shadowed region 'r' (scope #2) allocation! Distinct scope instances must not share reuse tokens."
    );
}
