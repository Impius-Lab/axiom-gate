#![forbid(unsafe_code)]

//! Adversarial Empirical Re-check Test Suite for Milestone P3-W2B (crates/axiom-mlir).
//!
//! Subagent: `p3w2b_chall_recheck_1` (Teamwork Empirical Challenger: critic, specialist).
//!
//! Re-check Verification Matrix:
//! 1. Non-commutative operand order live execution:
//!    - Subtraction: x - 5 vs 20 - x vs x - y
//!    - Division & Remainder: x / y vs y / x, x % y vs y % x
//!    - Relational comparisons: n <= 1 vs 1 <= n
//! 2. SSA local variable reuse & stack balance:
//!    - (x + 1) * (x + 1) = 121
//!    - (x + 1)^3 = 27
//!    - (x + 1) * 4 = 44
//!    - Diamond SSA DAG: let a = x + 1 in let b = a * 2 in (a + b) * (a + b) = 81
//! 3. Rosetta benchmarks 01 through 05 compiled live through AxiomBackendCompiler and executed in wasmi 2.0 with fuel metering:
//!    - 01 Fibonacci: fib(0)=0, fib(1)=1, fib(2)=1, fib(5)=5, fib(10)=55, fib(12)=144
//!    - 02 Matrix multiply: 2x2 matrix product
//!    - 03 Merkle tree node update: chained FBIP reuse
//!    - 04 Typed expression evaluator: ((a * b) + (c * d)) - e
//!    - 05 Concolic engine step: multi-branch bitmask generation
//! 4. Bytecode BLAKE3 tamper detection:
//!    - Bit-flipped payload rejection
//!    - Bit-flipped checksum rejection
//!    - Stripped footer rejection
//! 5. CIRCT and GPU structural error handling:
//!    - CIRCT Mux short inputs returns Err(HwError::StructuralHazard)
//!    - GPU Opcode 54 short words returns Err(GpuError::SpirvValidation)

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_dialects::hw_spatial::{
    AluOp, HwAlu, HwError, HwPort, HwType, PortDirection, Signal, SpatialCircuit,
};
use axiom_mlir::ast::module::MlirModule;
use axiom_mlir::bytecode::reader::decode_bytecode;
use axiom_mlir::bytecode::varint::BytecodeError;
use axiom_mlir::bytecode::writer::encode_bytecode;
use axiom_mlir::targets::circt::CirctRtlBridge;
use axiom_mlir::targets::gpu::{GpuError, SpirvEmitter};
use axiom_mlir::targets::wasm::WasmCompiler;
use axiom_mlir::{AxiomBackendCompiler, BackendCompiler, TargetTriple};
use wasmi::Val;

fn assert_i64(res: &[Val], expected: i64) {
    assert_eq!(res.len(), 1, "Expected 1 return value");
    match res[0] {
        Val::I64(v) => assert_eq!(v, expected, "Expected {expected}, got {v}"),
        ref other => panic!("Expected Val::I64, got {other:?}"),
    }
}

// ============================================================================
// 1. Non-Commutative Operand Order Live Execution Re-check
// ============================================================================

#[test]
fn test_recheck_subtraction_operand_order_comprehensive() {
    let compiler = AxiomBackendCompiler::new();
    let wasm_exec = WasmCompiler::new();

    // 1a. sub_const_rhs: f(x) = x - 5
    let f1 = WireFunc::new(
        "sub_const_rhs",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Sub(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(5))),
    );

    // 1b. sub_const_lhs: f(x) = 20 - x
    let f2 = WireFunc::new(
        "sub_const_lhs",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Sub(Box::new(WireExpr::ConstI64(20)), Box::new(WireExpr::Var(0))),
    );

    // 1c. sub_two_vars: f(x, y) = x - y
    let f3 = WireFunc::new(
        "sub_two_vars",
        vec!["i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Sub(Box::new(WireExpr::Var(1)), Box::new(WireExpr::Var(0))),
    );

    let module = WireModule {
        hash: [10u8; 32],
        decls: vec![WireDecl::Func(f1), WireDecl::Func(f2), WireDecl::Func(f3)],
    };

    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation must succeed");

    // Test sub_const_rhs: 20 - 5 = 15, 5 - 5 = 0, 0 - 5 = -5
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "sub_const_rhs", &[Val::I64(20)], Some(10_000)).unwrap();
    assert_i64(&res, 15);
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "sub_const_rhs", &[Val::I64(5)], Some(10_000)).unwrap();
    assert_i64(&res, 0);
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "sub_const_rhs", &[Val::I64(0)], Some(10_000)).unwrap();
    assert_i64(&res, -5);

    // Test sub_const_lhs: 20 - 5 = 15, 20 - 20 = 0, 20 - 25 = -5
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "sub_const_lhs", &[Val::I64(5)], Some(10_000)).unwrap();
    assert_i64(&res, 15);
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "sub_const_lhs", &[Val::I64(20)], Some(10_000)).unwrap();
    assert_i64(&res, 0);
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "sub_const_lhs", &[Val::I64(25)], Some(10_000)).unwrap();
    assert_i64(&res, -5);

    // Test sub_two_vars: 20 - 5 = 15, 5 - 20 = -15
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "sub_two_vars", &[Val::I64(20), Val::I64(5)], Some(10_000)).unwrap();
    assert_i64(&res, 15);
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "sub_two_vars", &[Val::I64(5), Val::I64(20)], Some(10_000)).unwrap();
    assert_i64(&res, -15);
}

#[test]
fn test_recheck_division_and_remainder_operand_order() {
    let compiler = AxiomBackendCompiler::new();
    let wasm_exec = WasmCompiler::new();

    // div_vars: f(x, y) = x / y
    let f1 = WireFunc::new(
        "div_vars",
        vec!["i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Binary("/".into(), Box::new(WireExpr::Var(1)), Box::new(WireExpr::Var(0))),
    );

    // rem_vars: f(x, y) = x % y
    let f2 = WireFunc::new(
        "rem_vars",
        vec!["i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Binary("%".into(), Box::new(WireExpr::Var(1)), Box::new(WireExpr::Var(0))),
    );

    let module = WireModule {
        hash: [11u8; 32],
        decls: vec![WireDecl::Func(f1), WireDecl::Func(f2)],
    };

    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation must succeed");

    // 100 / 5 = 20
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "div_vars", &[Val::I64(100), Val::I64(5)], Some(10_000)).unwrap();
    assert_i64(&res, 20);
    // 5 / 100 = 0
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "div_vars", &[Val::I64(5), Val::I64(100)], Some(10_000)).unwrap();
    assert_i64(&res, 0);

    // 17 % 5 = 2
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "rem_vars", &[Val::I64(17), Val::I64(5)], Some(10_000)).unwrap();
    assert_i64(&res, 2);
    // 5 % 17 = 5
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "rem_vars", &[Val::I64(5), Val::I64(17)], Some(10_000)).unwrap();
    assert_i64(&res, 5);
}

#[test]
fn test_recheck_relational_comparisons_operand_order() {
    let compiler = AxiomBackendCompiler::new();
    let wasm_exec = WasmCompiler::new();

    // le_const_rhs: if n <= 1 then 100 else 200
    let f1 = WireFunc::new(
        "le_const_rhs",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Gamma(
            Box::new(WireExpr::Le(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(1)))),
            Box::new(WireExpr::ConstI64(100)),
            Box::new(WireExpr::ConstI64(200)),
        ),
    );

    // le_const_lhs: if 1 <= n then 100 else 200
    let f2 = WireFunc::new(
        "le_const_lhs",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Gamma(
            Box::new(WireExpr::Le(Box::new(WireExpr::ConstI64(1)), Box::new(WireExpr::Var(0)))),
            Box::new(WireExpr::ConstI64(100)),
            Box::new(WireExpr::ConstI64(200)),
        ),
    );

    let module = WireModule {
        hash: [12u8; 32],
        decls: vec![WireDecl::Func(f1), WireDecl::Func(f2)],
    };

    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation must succeed");

    // n <= 1: 0 <= 1 (true -> 100), 1 <= 1 (true -> 100), 2 <= 1 (false -> 200), 10 <= 1 (false -> 200)
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "le_const_rhs", &[Val::I64(0)], Some(10_000)).unwrap();
    assert_i64(&res, 100);
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "le_const_rhs", &[Val::I64(1)], Some(10_000)).unwrap();
    assert_i64(&res, 100);
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "le_const_rhs", &[Val::I64(2)], Some(10_000)).unwrap();
    assert_i64(&res, 200);
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "le_const_rhs", &[Val::I64(10)], Some(10_000)).unwrap();
    assert_i64(&res, 200);

    // 1 <= n: 1 <= 0 (false -> 200), 1 <= 1 (true -> 100), 1 <= 2 (true -> 100)
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "le_const_lhs", &[Val::I64(0)], Some(10_000)).unwrap();
    assert_i64(&res, 200);
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "le_const_lhs", &[Val::I64(1)], Some(10_000)).unwrap();
    assert_i64(&res, 100);
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "le_const_lhs", &[Val::I64(2)], Some(10_000)).unwrap();
    assert_i64(&res, 100);
}

// ============================================================================
// 2. SSA Local Variable Reuse & Stack Balance Re-check
// ============================================================================

#[test]
fn test_recheck_ssa_local_variable_reuse_multiple_patterns() {
    let compiler = AxiomBackendCompiler::new();
    let wasm_exec = WasmCompiler::new();

    // 2a. square: let y = x + 1 in y * y (reuse count = 2)
    let f1 = WireFunc::new(
        "square_plus1",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Let(
            Box::new(WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(1)))),
            Box::new(WireExpr::Mul(Box::new(WireExpr::Var(0)), Box::new(WireExpr::Var(0)))),
        ),
    );

    // 2b. cube: let y = x + 1 in (y * y) * y (reuse count = 3)
    let f2 = WireFunc::new(
        "cube_plus1",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Let(
            Box::new(WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(1)))),
            Box::new(WireExpr::Mul(
                Box::new(WireExpr::Mul(Box::new(WireExpr::Var(0)), Box::new(WireExpr::Var(0)))),
                Box::new(WireExpr::Var(0)),
            )),
        ),
    );

    // 2c. quad_add: let y = x + 1 in ((y + y) + y) + y (reuse count = 4)
    let f3 = WireFunc::new(
        "quad_add",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Let(
            Box::new(WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(1)))),
            Box::new(WireExpr::Add(
                Box::new(WireExpr::Add(
                    Box::new(WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::Var(0)))),
                    Box::new(WireExpr::Var(0)),
                )),
                Box::new(WireExpr::Var(0)),
            )),
        ),
    );

    // 2d. diamond DAG: let a = x + 1 in let b = a * 2 in (a + b) * (a + b)
    // In inner body: b is Var(0), a is Var(1)
    let f4 = WireFunc::new(
        "diamond_dag",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Let(
            Box::new(WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(1)))),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::Mul(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(2)))),
                Box::new(WireExpr::Mul(
                    Box::new(WireExpr::Add(Box::new(WireExpr::Var(1)), Box::new(WireExpr::Var(0)))),
                    Box::new(WireExpr::Add(Box::new(WireExpr::Var(1)), Box::new(WireExpr::Var(0)))),
                )),
            )),
        ),
    );

    let module = WireModule {
        hash: [13u8; 32],
        decls: vec![
            WireDecl::Func(f1),
            WireDecl::Func(f2),
            WireDecl::Func(f3),
            WireDecl::Func(f4),
        ],
    };

    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation must succeed");

    // square_plus1(10) = (10 + 1) * (10 + 1) = 121
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "square_plus1", &[Val::I64(10)], Some(10_000)).unwrap();
    assert_i64(&res, 121);

    // cube_plus1(2) = (2 + 1)^3 = 27
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "cube_plus1", &[Val::I64(2)], Some(10_000)).unwrap();
    assert_i64(&res, 27);

    // quad_add(10) = 4 * 11 = 44
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "quad_add", &[Val::I64(10)], Some(10_000)).unwrap();
    assert_i64(&res, 44);

    // diamond_dag(2): a = 3, b = 6 => (3 + 6) * (3 + 6) = 9 * 9 = 81
    let (res, _) = wasm_exec.execute_live(&artifact.target_bytes, "diamond_dag", &[Val::I64(2)], Some(10_000)).unwrap();
    assert_i64(&res, 81);
}

// ============================================================================
// 3. Rosetta Benchmarks 01 Through 05 Live Execution Re-check
// ============================================================================

#[test]
fn test_recheck_rosetta_01_fibonacci_multi_point_verification() {
    let compiler = AxiomBackendCompiler::new();
    let wasm_exec = WasmCompiler::new();

    let wire_func = WireFunc::new(
        "fib",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Gamma(
            Box::new(WireExpr::Le(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(1)))),
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::Add(
                Box::new(WireExpr::Call("fib".into(), vec![WireExpr::Sub(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(1)))])),
                Box::new(WireExpr::Call("fib".into(), vec![WireExpr::Sub(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(2)))])),
            )),
        ),
    );

    let module = WireModule {
        hash: [21u8; 32],
        decls: vec![WireDecl::Func(wire_func)],
    };

    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation to Wasm must succeed");

    let test_vectors = [(0, 0), (1, 1), (2, 1), (3, 2), (4, 3), (5, 5), (6, 8), (7, 13), (10, 55), (12, 144)];
    for (n, expected) in test_vectors {
        let (res, stats) = wasm_exec
            .execute_live(&artifact.target_bytes, "fib", &[Val::I64(n)], Some(2_000_000))
            .unwrap_or_else(|e| panic!("fib({n}) failed: {e:?}"));
        assert_i64(&res, expected);
        assert!(stats.fuel_consumed > 0);
    }
}

#[test]
fn test_recheck_rosetta_02_matrix_multiply_2x2_full_product() {
    let compiler = AxiomBackendCompiler::new();
    let wasm_exec = WasmCompiler::new();

    // dot2(a0, a1, b0, b1) = a0 * b0 + a1 * b1
    let wire_func = WireFunc::new(
        "dot2",
        vec!["i64".into(), "i64".into(), "i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Add(
            Box::new(WireExpr::Mul(Box::new(WireExpr::Var(3)), Box::new(WireExpr::Var(1)))),
            Box::new(WireExpr::Mul(Box::new(WireExpr::Var(2)), Box::new(WireExpr::Var(0)))),
        ),
    );

    let module = WireModule {
        hash: [22u8; 32],
        decls: vec![WireDecl::Func(wire_func)],
    };

    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation to Wasm must succeed");

    // A = [[1, 2], [3, 4]], B = [[5, 6], [7, 8]]
    // C00 = 1*5 + 2*7 = 5 + 14 = 19
    let (c00, _) = wasm_exec.execute_live(&artifact.target_bytes, "dot2", &[Val::I64(1), Val::I64(2), Val::I64(5), Val::I64(7)], Some(10_000)).unwrap();
    assert_i64(&c00, 19);

    // C01 = 1*6 + 2*8 = 6 + 16 = 22
    let (c01, _) = wasm_exec.execute_live(&artifact.target_bytes, "dot2", &[Val::I64(1), Val::I64(2), Val::I64(6), Val::I64(8)], Some(10_000)).unwrap();
    assert_i64(&c01, 22);

    // C10 = 3*5 + 4*7 = 15 + 28 = 43
    let (c10, _) = wasm_exec.execute_live(&artifact.target_bytes, "dot2", &[Val::I64(3), Val::I64(4), Val::I64(5), Val::I64(7)], Some(10_000)).unwrap();
    assert_i64(&c10, 43);

    // C11 = 3*6 + 4*8 = 18 + 32 = 50
    let (c11, _) = wasm_exec.execute_live(&artifact.target_bytes, "dot2", &[Val::I64(3), Val::I64(4), Val::I64(6), Val::I64(8)], Some(10_000)).unwrap();
    assert_i64(&c11, 50);
}

#[test]
fn test_recheck_rosetta_03_merkle_tree_sequential_fusions() {
    let compiler = AxiomBackendCompiler::new();
    let wasm_exec = WasmCompiler::new();

    let wire_func = WireFunc::new(
        "fuse_node",
        vec!["i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Let(
            Box::new(WireExpr::Add(Box::new(WireExpr::Var(1)), Box::new(WireExpr::Var(0)))),
            Box::new(WireExpr::Var(0)),
        ),
    );

    let module = WireModule {
        hash: [23u8; 32],
        decls: vec![WireDecl::Func(wire_func)],
    };

    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation to Wasm must succeed");

    // Simulate 5 sequential Merkle node updates
    let mut current_hash = 1000i64;
    let deltas = [10, 25, 45, 100, 200];
    for delta in deltas {
        let (res, _) = wasm_exec
            .execute_live(&artifact.target_bytes, "fuse_node", &[Val::I64(current_hash), Val::I64(delta)], Some(10_000))
            .unwrap();
        current_hash += delta;
        assert_i64(&res, current_hash);
    }
    assert_eq!(current_hash, 1380);
}

#[test]
fn test_recheck_rosetta_04_deep_typed_expression_evaluation() {
    let compiler = AxiomBackendCompiler::new();
    let wasm_exec = WasmCompiler::new();

    // eval_complex(a, b, c, d, e) = ((a * b) + (c * d)) - e
    let wire_func = WireFunc::new(
        "eval_complex",
        vec!["i64".into(), "i64".into(), "i64".into(), "i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Sub(
            Box::new(WireExpr::Add(
                Box::new(WireExpr::Mul(Box::new(WireExpr::Var(4)), Box::new(WireExpr::Var(3)))),
                Box::new(WireExpr::Mul(Box::new(WireExpr::Var(2)), Box::new(WireExpr::Var(1)))),
            )),
            Box::new(WireExpr::Var(0)),
        ),
    );

    let module = WireModule {
        hash: [24u8; 32],
        decls: vec![WireDecl::Func(wire_func)],
    };

    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation to Wasm must succeed");

    // a=10, b=20 => 200; c=3, d=4 => 12; e=50 => (200 + 12) - 50 = 162
    let (res, _) = wasm_exec
        .execute_live(
            &artifact.target_bytes,
            "eval_complex",
            &[Val::I64(10), Val::I64(20), Val::I64(3), Val::I64(4), Val::I64(50)],
            Some(10_000),
        )
        .unwrap();
    assert_i64(&res, 162);
}

#[test]
fn test_recheck_rosetta_05_concolic_engine_multi_step_path_exploration() {
    let compiler = AxiomBackendCompiler::new();
    let wasm_exec = WasmCompiler::new();

    let wire_func = WireFunc::new(
        "concolic_step",
        vec!["i64".into(), "i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Let(
            Box::new(WireExpr::Gamma(
                Box::new(WireExpr::Le(Box::new(WireExpr::Var(1)), Box::new(WireExpr::Var(2)))),
                Box::new(WireExpr::ConstI64(1)),
                Box::new(WireExpr::ConstI64(0)),
            )),
            Box::new(WireExpr::Add(
                Box::new(WireExpr::Mul(Box::new(WireExpr::Var(1)), Box::new(WireExpr::ConstI64(2)))),
                Box::new(WireExpr::Var(0)),
            )),
        ),
    );

    let module = WireModule {
        hash: [25u8; 32],
        decls: vec![WireDecl::Func(wire_func)],
    };

    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation to Wasm must succeed");

    // Simulate 4-step path accumulation:
    // Step 1: val=10, threshold=5, mask=0 => 5 <= 10 (1) => mask = 0*2 + 1 = 1 (0b1)
    let (s1, _) = wasm_exec.execute_live(&artifact.target_bytes, "concolic_step", &[Val::I64(10), Val::I64(5), Val::I64(0)], Some(10_000)).unwrap();
    assert_i64(&s1, 1);

    // Step 2: val=2, threshold=5, mask=1 => 5 <= 2 (0) => mask = 1*2 + 0 = 2 (0b10)
    let (s2, _) = wasm_exec.execute_live(&artifact.target_bytes, "concolic_step", &[Val::I64(2), Val::I64(5), Val::I64(1)], Some(10_000)).unwrap();
    assert_i64(&s2, 2);

    // Step 3: val=7, threshold=5, mask=2 => 5 <= 7 (1) => mask = 2*2 + 1 = 5 (0b101)
    let (s3, _) = wasm_exec.execute_live(&artifact.target_bytes, "concolic_step", &[Val::I64(7), Val::I64(5), Val::I64(2)], Some(10_000)).unwrap();
    assert_i64(&s3, 5);

    // Step 4: val=1, threshold=5, mask=5 => 5 <= 1 (0) => mask = 5*2 + 0 = 10 (0b1010)
    let (s4, _) = wasm_exec.execute_live(&artifact.target_bytes, "concolic_step", &[Val::I64(1), Val::I64(5), Val::I64(5)], Some(10_000)).unwrap();
    assert_i64(&s4, 10);
}

// ============================================================================
// 4. Bytecode BLAKE3 Tamper & Footer Rejection Re-check
// ============================================================================

#[test]
fn test_recheck_bytecode_blake3_payload_bit_flip_rejected() {
    let module = MlirModule::new("test_blake3_payload");
    let mut encoded = encode_bytecode(&module).expect("Encode must succeed");

    assert!(encoded.len() > 34);
    encoded[8] ^= 0x40;

    let res = decode_bytecode(&encoded);
    match res {
        Err(BytecodeError::ChecksumMismatch { expected, calculated }) => {
            assert_ne!(expected, calculated);
        }
        other => panic!("Expected ChecksumMismatch on payload tamper, got {other:?}"),
    }
}

#[test]
fn test_recheck_bytecode_blake3_footer_bit_flip_rejected() {
    let module = MlirModule::new("test_blake3_footer");
    let mut encoded = encode_bytecode(&module).expect("Encode must succeed");

    let last = encoded.len() - 1;
    encoded[last] ^= 0x01;

    let res = decode_bytecode(&encoded);
    match res {
        Err(BytecodeError::ChecksumMismatch { expected, calculated }) => {
            assert_ne!(expected, calculated);
        }
        other => panic!("Expected ChecksumMismatch on footer tamper, got {other:?}"),
    }
}

#[test]
fn test_recheck_bytecode_stripped_footer_rejected() {
    let module = MlirModule::new("test_blake3_stripped");
    let encoded = encode_bytecode(&module).expect("Encode must succeed");

    let stripped = &encoded[..encoded.len() - 34];
    let res = decode_bytecode(stripped);
    assert!(res.is_err(), "Stripping BLAKE3 section must fail decoding");
}

// ============================================================================
// 5. CIRCT and GPU Structural Error Handling Re-check
// ============================================================================

#[test]
fn test_recheck_circt_mux_short_inputs_error_handling() {
    let circuit = SpatialCircuit {
        name: "test_mux_short_recheck".to_string(),
        ports: vec![
            HwPort {
                name: "clk".to_string(),
                direction: PortDirection::In,
                ty: HwType::Clock,
            },
            HwPort {
                name: "rst".to_string(),
                direction: PortDirection::In,
                ty: HwType::Reset,
            },
        ],
        registers: Vec::new(),
        alus: vec![HwAlu {
            name: "bad_mux".to_string(),
            op: AluOp::Mux,
            inputs: vec![Signal::Const(1, HwType::Bool)], // Only 1 input instead of 3!
            out_ty: HwType::Bits(32),
        }],
        stages: Vec::new(),
    };

    let err = CirctRtlBridge::emit_systemverilog(&circuit).unwrap_err();
    match err {
        HwError::InvalidArity(msg) | HwError::StructuralHazard(msg) => {
            assert!(msg.contains("Mux") || msg.contains("inputs"), "Got: {msg}");
        }
        _ => panic!("Expected InvalidArity or StructuralHazard error, got: {err:?}"),
    }
}

#[test]
fn test_recheck_gpu_spirv_opcode_54_short_words_error_handling() {
    let words = vec![
        SpirvEmitter::SPIRV_MAGIC,
        SpirvEmitter::SPIRV_VERSION_1_5,
        SpirvEmitter::GENERATOR_AXIOM,
        10, // bound
        0,  // schema
        // OpFunction (opcode 54) with word_count = 2 (malformed: requires >= 5 words in SPIR-V spec)
        (2 << 16) | 54,
        1, // only 1 operand word instead of >= 4
    ];

    let val_res = SpirvEmitter::validate_spirv(&words);
    match val_res {
        Err(GpuError::SpirvValidation(msg)) => {
            assert!(msg.contains("OpFunction requires at least 4 operand words") || msg.contains("OpFunction"));
        }
        other => panic!("Expected Err(GpuError::SpirvValidation), got {other:?}"),
    }
}
