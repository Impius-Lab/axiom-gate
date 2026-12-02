#![forbid(unsafe_code)]
#![allow(clippy::uninlined_format_args)]

//! Adversarial empirical stress tests for REV-BCK-001:
//! Memory safety error propagation from Perceus to AxiomBackendCompiler.

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_mlir::{AxiomBackendCompiler, BackendCompiler, MlirError, TargetTriple};

const ALL_TARGETS: [TargetTriple; 6] = [
    TargetTriple::Wasm32Wasi,
    TargetTriple::X86_64Native,
    TargetTriple::Aarch64Native,
    TargetTriple::SpirV,
    TargetTriple::NvvmPtx,
    TargetTriple::CirctRtl,
];

fn make_test_module(decls: Vec<WireDecl>) -> WireModule {
    WireModule {
        hash: [42u8; 32],
        decls,
    }
}

#[test]
fn test_adv_region_escape_e0401_rejected_all_targets() {
    let compiler = AxiomBackendCompiler::new();

    // Escape Vector 1: Scope Tail Return
    // reg r { alloc_reg(r, Point, [1, 2]) } -> E0401 Region Escape!
    let escape_func = WireFunc::new(
        "escape_scope_exit".to_string(),
        vec![],
        "Point".to_string(),
        vec!["pure".to_string()],
        WireExpr::RegionScope(
            "r".to_string(),
            Box::new(WireExpr::RegionAlloc(
                "r".to_string(),
                "Point".to_string(),
                vec![WireExpr::ConstI64(1), WireExpr::ConstI64(2)],
            )),
        ),
    );

    let module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Point".to_string(),
            fields: vec![
                ("x".to_string(), "i64".to_string()),
                ("y".to_string(), "i64".to_string()),
            ],
        },
        WireDecl::Func(escape_func),
    ]);

    for target in ALL_TARGETS {
        let res = compiler.compile_module(&module, target);
        match res {
            Err(MlirError::Memory(msg)) => {
                assert!(
                    msg.contains("E0401") || msg.to_lowercase().contains("escape"),
                    "Target {:?} returned Memory error without E0401: {}",
                    target,
                    msg
                );
            }
            Ok(_) => panic!(
                "CRITICAL SOUNDNESS BUG: Target {:?} silently compiled a module with E0401 Region Escape!",
                target
            ),
            Err(other) => panic!(
                "Expected Err(MlirError::Memory), got {:?} for target {:?}",
                other, target
            ),
        }
    }
}

#[test]
fn test_adv_exclusivity_e0402_rejected_all_targets() {
    let compiler = AxiomBackendCompiler::new();

    // Callee takes two mutable trees
    let kernel = WireFunc::new(
        "kernel".to_string(),
        vec!["mut Tree".to_string(), "mut Tree".to_string()],
        "unit".to_string(),
        vec![],
        WireExpr::ConstUnit,
    );

    // Caller passes identical overlapping paths (x.left, x.left) -> E0402 Exclusivity Hazard!
    let caller = WireFunc::new(
        "caller".to_string(),
        vec!["mut Tree".to_string()],
        "unit".to_string(),
        vec![],
        WireExpr::Call(
            "kernel".to_string(),
            vec![
                WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "left".to_string()),
                WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "left".to_string()),
            ],
        ),
    );

    let module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".to_string(),
            fields: vec![
                ("left".to_string(), "Tree".to_string()),
                ("right".to_string(), "Tree".to_string()),
            ],
        },
        WireDecl::Func(kernel),
        WireDecl::Func(caller),
    ]);

    for target in ALL_TARGETS {
        let res = compiler.compile_module(&module, target);
        match res {
            Err(MlirError::Memory(msg)) => {
                assert!(
                    msg.contains("E0402") || msg.to_lowercase().contains("exclusivity"),
                    "Target {:?} returned Memory error without E0402: {}",
                    target,
                    msg
                );
            }
            Ok(_) => panic!(
                "CRITICAL SOUNDNESS BUG: Target {:?} silently compiled a module with E0402 Exclusivity Violation!",
                target
            ),
            Err(other) => panic!(
                "Expected Err(MlirError::Memory), got {:?} for target {:?}",
                other, target
            ),
        }
    }
}

#[test]
fn test_adv_undefined_region_e0406_rejected_all_targets() {
    let compiler = AxiomBackendCompiler::new();

    // Allocation into undeclared region -> E0406 Undefined Region
    let bad_alloc_func = WireFunc::new(
        "alloc_undeclared".to_string(),
        vec![],
        "Point".to_string(),
        vec![],
        WireExpr::RegionAlloc(
            "nonexistent_region".to_string(),
            "Point".to_string(),
            vec![WireExpr::ConstI64(10), WireExpr::ConstI64(20)],
        ),
    );

    let module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Point".to_string(),
            fields: vec![
                ("x".to_string(), "i64".to_string()),
                ("y".to_string(), "i64".to_string()),
            ],
        },
        WireDecl::Func(bad_alloc_func),
    ]);

    for target in ALL_TARGETS {
        let res = compiler.compile_module(&module, target);
        match res {
            Err(MlirError::Memory(msg)) => {
                assert!(
                    msg.contains("E0406") || msg.contains("nonexistent_region"),
                    "Target {:?} returned Memory error without E0406: {}",
                    target,
                    msg
                );
            }
            Ok(_) => panic!(
                "CRITICAL SOUNDNESS BUG: Target {:?} silently compiled a module with E0406 Undefined Region!",
                target
            ),
            Err(other) => panic!(
                "Expected Err(MlirError::Memory), got {:?} for target {:?}",
                other, target
            ),
        }
    }
}

#[test]
fn test_adv_valid_module_does_not_false_positive() {
    let compiler = AxiomBackendCompiler::new();

    // Sound scalar function: fn add(a: i64, b: i64) -> i64 { a + b }
    let valid_func = WireFunc::new(
        "safe_add".to_string(),
        vec!["i64".to_string(), "i64".to_string()],
        "i64".to_string(),
        vec!["pure".to_string()],
        WireExpr::Add(
            Box::new(WireExpr::Var(1)),
            Box::new(WireExpr::Var(0)),
        ),
    );

    let module = make_test_module(vec![WireDecl::Func(valid_func)]);

    // Must compile cleanly to Wasm32Wasi and X86_64Native
    let wasm_artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Valid module must compile to Wasm");
    assert!(!wasm_artifact.target_bytes.is_empty());

    let llvm_artifact = compiler
        .compile_module(&module, TargetTriple::X86_64Native)
        .expect("Valid module must compile to LLVM");
    assert!(!llvm_artifact.target_bytes.is_empty());
}
