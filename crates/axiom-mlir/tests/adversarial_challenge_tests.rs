#![forbid(unsafe_code)]

//! Adversarial Challenge Test Suite for Milestone P3-W2B (Universal Multi-Target MLIR Backend).
//!
//! Empirical Challenger 1 Verification Suite:
//! 1. Wasm Live Execution Stress Testing (wasmi 2.0 with boundary values, division by zero, stack overflow, integer overflow).
//! 2. Perceus FBIP In-Place Reuse Verification (bufferization in-place stores, 0 heap allocations, memory invariance).
//! 3. Fuel Determinism & Boundary Limits (fuel exhaustion traps, fuel metering accuracy, host panic immunity).
//! 4. Rosetta Stone Parity & Stress Testing (01_fibonacci through 05_concolic_engine under boundary conditions).
//! 5. Bytecode (.mlirbc) Tampering, Truncation & Fuzzing (BLAKE3 integrity verification, LEB128 robustness).
//! 6. AxiomBackendCompiler Compilation & Live Execution Pipeline Verification on WireModule.

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_mlir::ast::block::MlirBlock;
use axiom_mlir::ast::module::MlirModule;
use axiom_mlir::ast::ops::{MlirAttr, MlirOp};
use axiom_mlir::ast::types::MlirType;
use axiom_mlir::ast::values::MlirValue;
use axiom_mlir::bytecode::{BytecodeError, MlirBytecodeCodec, VarintCodec, MLIRBC_MAGIC};
use axiom_mlir::passes::bufferize::bufferize_module;
use axiom_mlir::targets::wasm::WasmCompiler;
use axiom_mlir::{AxiomBackendCompiler, BackendCompiler, TargetTriple};
use wasmi::Val;

fn assert_val_i64(val: &Val, expected: i64) {
    match val {
        Val::I64(v) => assert_eq!(*v, expected),
        other => panic!("Expected Val::I64({expected}), got {other:?}"),
    }
}

fn assert_val_i32(val: &Val, expected: i32) {
    match val {
        Val::I32(v) => assert_eq!(*v, expected),
        other => panic!("Expected Val::I32({expected}), got {other:?}"),
    }
}

// ============================================================================
// Mandate 1: Wasm Live Execution Stress Testing & Boundary Values
// ============================================================================

#[test]
fn test_wasm_live_execution_arithmetic_boundaries() {
    let wat = r#"
    (module
      (memory (export "memory") 1 64)
      (func $add (export "add") (param $a i64) (param $b i64) (result i64)
        (i64.add (local.get $a) (local.get $b)))
      (func $sub (export "sub") (param $a i64) (param $b i64) (result i64)
        (i64.sub (local.get $a) (local.get $b)))
      (func $mul (export "mul") (param $a i64) (param $b i64) (result i64)
        (i64.mul (local.get $a) (local.get $b)))
      (func $div_s (export "div_s") (param $a i64) (param $b i64) (result i64)
        (i64.div_s (local.get $a) (local.get $b)))
      (func $div_u (export "div_u") (param $a i64) (param $b i64) (result i64)
        (i64.div_u (local.get $a) (local.get $b)))
      (func $rem_s (export "rem_s") (param $a i64) (param $b i64) (result i64)
        (i64.rem_s (local.get $a) (local.get $b)))
    )
    "#;

    let compiler = WasmCompiler::new();
    let wasm = compiler.compile_wat(wat).expect("Assemble arithmetic wat");

    // Test zero addition
    let (res, _) = compiler.execute_live(&wasm, "add", &[Val::I64(0), Val::I64(0)], Some(10_000)).unwrap();
    assert_val_i64(&res[0], 0);

    // Test max signed addition wrap
    let (res, _) = compiler.execute_live(&wasm, "add", &[Val::I64(i64::MAX), Val::I64(1)], Some(10_000)).unwrap();
    assert_val_i64(&res[0], i64::MIN);

    // Test min signed subtraction wrap
    let (res, _) = compiler.execute_live(&wasm, "sub", &[Val::I64(i64::MIN), Val::I64(1)], Some(10_000)).unwrap();
    assert_val_i64(&res[0], i64::MAX);

    // Test multiplication with -1
    let (res, _) = compiler.execute_live(&wasm, "mul", &[Val::I64(42), Val::I64(-1)], Some(10_000)).unwrap();
    assert_val_i64(&res[0], -42);

    // Test negative signed division
    let (res, _) = compiler.execute_live(&wasm, "div_s", &[Val::I64(-100), Val::I64(5)], Some(10_000)).unwrap();
    assert_val_i64(&res[0], -20);

    // Test unsigned division with large u64
    let (res, _) = compiler.execute_live(&wasm, "div_u", &[Val::I64(u64::MAX as i64), Val::I64(2)], Some(10_000)).unwrap();
    assert_val_i64(&res[0], (u64::MAX / 2) as i64);

    // Test remainder
    let (res, _) = compiler.execute_live(&wasm, "rem_s", &[Val::I64(-7), Val::I64(3)], Some(10_000)).unwrap();
    assert_val_i64(&res[0], -1);
}

#[test]
fn test_wasm_live_execution_division_by_zero_trap() {
    let wat = r#"
    (module
      (memory (export "memory") 1 64)
      (func $div_by_zero (export "div_by_zero") (param $a i64) (param $b i64) (result i64)
        (i64.div_s (local.get $a) (local.get $b)))
    )
    "#;

    let compiler = WasmCompiler::new();
    let wasm = compiler.compile_wat(wat).expect("Assemble wat");

    // Division by zero MUST trap cleanly as an error, NOT panic the Rust process!
    let err = compiler.execute_live(&wasm, "div_by_zero", &[Val::I64(10), Val::I64(0)], Some(10_000));
    assert!(err.is_err(), "Division by zero must return an Err result");
    let err_msg = format!("{:?}", err.unwrap_err());
    assert!(
        err_msg.contains("trap") || err_msg.contains("Wasm invocation failed") || err_msg.contains("IntegerDivideByZero"),
        "Trap error should be cleanly reported: {err_msg}"
    );
}

#[test]
fn test_wasm_live_execution_integer_overflow_trap() {
    let wat = r#"
    (module
      (memory (export "memory") 1 64)
      ;; In Wasm, i64.div_s(i64::MIN, -1) MUST trap with integer overflow
      (func $div_overflow (export "div_overflow") (param $a i64) (param $b i64) (result i64)
        (i64.div_s (local.get $a) (local.get $b)))
    )
    "#;

    let compiler = WasmCompiler::new();
    let wasm = compiler.compile_wat(wat).expect("Assemble wat");

    let err = compiler.execute_live(&wasm, "div_overflow", &[Val::I64(i64::MIN), Val::I64(-1)], Some(10_000));
    assert!(err.is_err(), "i64::MIN / -1 must trap with integer overflow");
    let err_msg = format!("{:?}", err.unwrap_err());
    assert!(
        err_msg.contains("trap") || err_msg.contains("IntegerOverflow") || err_msg.contains("Wasm invocation failed"),
        "Overflow trap should be cleanly reported: {err_msg}"
    );
}

#[test]
fn test_wasm_live_execution_stack_overflow_trap() {
    let wat = r#"
    (module
      (memory (export "memory") 1 64)
      (func $infinite_recursion (export "infinite_recursion") (param $n i64) (result i64)
        (i64.add (local.get $n) (call $infinite_recursion (i64.add (local.get $n) (i64.const 1)))))
    )
    "#;

    let compiler = WasmCompiler::new();
    let wasm = compiler.compile_wat(wat).expect("Assemble wat");

    // Deep recursion should either exhaust fuel or hit call stack limit cleanly
    let err = compiler.execute_live(&wasm, "infinite_recursion", &[Val::I64(1)], Some(1_000_000));
    assert!(err.is_err(), "Infinite recursion must trap cleanly without host stack overflow");
}

#[test]
fn test_wasm_live_execution_out_of_bounds_memory_trap() {
    let wat = r#"
    (module
      (memory (export "memory") 1 2) ;; max 2 pages = 128 KiB
      (func $oob_read (export "oob_read") (param $addr i32) (result i64)
        (i64.load (local.get $addr)))
      (func $oob_write (export "oob_write") (param $addr i32) (param $val i64)
        (i64.store (local.get $addr) (local.get $val)))
    )
    "#;

    let compiler = WasmCompiler::new();
    let wasm = compiler.compile_wat(wat).expect("Assemble wat");

    // Reading at 10 MB (well beyond 2 pages / 128 KiB)
    let err_read = compiler.execute_live(&wasm, "oob_read", &[Val::I32(10_000_000)], Some(10_000));
    assert!(err_read.is_err(), "OOB read must trap");

    // Writing at 10 MB
    let err_write = compiler.execute_live(&wasm, "oob_write", &[Val::I32(10_000_000), Val::I64(123)], Some(10_000));
    assert!(err_write.is_err(), "OOB write must trap");
}

// ============================================================================
// Mandate 2: Perceus FBIP In-Place Reuse Verification
// ============================================================================

#[test]
fn test_perceus_fbip_bufferization_in_place_verification() {
    let mut module = MlirModule::new("test_fbip");
    let mut block = MlirBlock::new("entry");

    // Add axiom.drop_reuse %t -> %tok
    let t_val = MlirValue::Named("t".to_string());
    let tok_val = MlirValue::Ssa(10);
    block.push_op(MlirOp {
        dialect: "axiom".to_string(),
        op_name: "drop_reuse".to_string(),
        operands: vec![t_val.clone()],
        results: vec![(tok_val.clone(), MlirType::AxiomTok)],
        attributes: Vec::new(),
        regions: Vec::new(),
    });

    // Add axiom.reuse %tok, "Node", [%v1, %v2] -> %res
    let v1 = MlirValue::Named("v1".to_string());
    let v2 = MlirValue::Named("v2".to_string());
    let res_val = MlirValue::Ssa(20);
    block.push_op(MlirOp {
        dialect: "axiom".to_string(),
        op_name: "reuse".to_string(),
        operands: vec![tok_val.clone(), v1, v2],
        results: vec![(res_val.clone(), MlirType::Custom("!axiom.ptr<Node>".to_string()))],
        attributes: vec![("ctor".to_string(), MlirAttr::String("Node".to_string()))],
        regions: Vec::new(),
    });

    module.body.blocks.push(block);

    // Run One-Shot Bufferization
    let report = bufferize_module(&mut module).expect("Bufferization must succeed");

    // Invariant: In-place reuses > 0, Heap allocations strictly 0!
    assert_eq!(report.in_place_reuses, 1);
    assert_eq!(report.heap_allocations, 0, "Perceus FBIP must produce 0 heap allocations");

    // Verify lowered ops contain memref.store operations for fields
    let ops = &module.body.blocks[0].ops;
    let store_ops: Vec<_> = ops.iter().filter(|o| o.dialect == "memref" && o.op_name == "store").collect();
    assert_eq!(store_ops.len(), 2, "Expected 2 in-place memref.store operations for the 2 fields");

    // Verify target of stores is the reused token
    for store in store_ops {
        assert_eq!(store.operands[1], tok_val, "Store target must be reused token address");
    }
}

#[test]
fn test_fbip_10k_iterations_zero_heap_growth() {
    let handle = std::thread::Builder::new()
        .name("fbip_10k_worker".into())
        .stack_size(32 * 1024 * 1024)
        .spawn(|| {
            let wat = r#"
            (module
              (memory (export "memory") 1 64)
              ;; Fixed cell at address 1024: [rc: i32, val: i64]
              (func $init (export "init")
                (i32.store offset=0 (i32.const 1024) (i32.const 1))
                (i64.store offset=4 (i32.const 1024) (i64.const 0)))

              (func $iterate (export "iterate") (param $iters i32) (result i32 i64)
                (local $i i32) (local $ptr i32) (local $v i64)
                (local.set $ptr (i32.const 1024))
                (local.set $i (i32.const 0))
                (block $exit
                  (loop $loop
                    (br_if $exit (i32.ge_u (local.get $i) (local.get $iters)))
                    ;; FBIP mutation: increment value at same cell
                    (local.set $v (i64.load offset=4 (local.get $ptr)))
                    (i64.store offset=4 (local.get $ptr) (i64.add (local.get $v) (i64.const 1)))
                    (local.set $i (i32.add (local.get $i) (i32.const 1)))
                    (br $loop)))
                (local.get $ptr)
                (i64.load offset=4 (local.get $ptr)))
            )
            "#;

            let compiler = WasmCompiler::new();
            let wasm = compiler.compile_wat(wat).expect("Assemble wat");

            compiler.execute_live(&wasm, "init", &[], Some(10_000)).unwrap();

            let (res, stats) = compiler.execute_live(&wasm, "iterate", &[Val::I32(10_000)], Some(500_000)).unwrap();
            assert_eq!(res.len(), 2);
            // Addr(res) == 1024 (strictly preserved)
            assert_val_i32(&res[0], 1024);
            // Final counter value == 10,000
            assert_val_i64(&res[1], 10_000);
            assert!(stats.fuel_consumed > 10_000);
        })
        .expect("Thread spawn must succeed");
    handle.join().expect("Thread should not panic or overflow");
}

// ============================================================================
// Mandate 3: Fuel Determinism & Boundary Limits
// ============================================================================

#[test]
fn test_fuel_exact_budget_and_exhaustion_trap() {
    let wat = r#"
    (module
      (memory (export "memory") 1 64)
      (func $counter (export "counter") (param $n i64) (result i64)
        (local $acc i64) (local $i i64)
        (local.set $acc (i64.const 0))
        (local.set $i (i64.const 0))
        (block $exit
          (loop $loop
            (br_if $exit (i64.ge_u (local.get $i) (local.get $n)))
            (local.set $acc (i64.add (local.get $acc) (local.get $i)))
            (local.set $i (i64.add (local.get $i) (i64.const 1)))
            (br $loop)))
        (local.get $acc))
    )
    "#;

    let compiler = WasmCompiler::new();
    let wasm = compiler.compile_wat(wat).expect("Assemble wat");

    // 1. Zero fuel should immediately trap with OutOfFuel
    let err_zero = compiler.execute_live(&wasm, "counter", &[Val::I64(100)], Some(0));
    assert!(err_zero.is_err(), "Zero fuel must trap");

    // 2. Insufficient fuel (e.g. 5 fuel for 1000 iterations) MUST trap
    let err_small = compiler.execute_live(&wasm, "counter", &[Val::I64(1000)], Some(5));
    assert!(err_small.is_err(), "Insufficient fuel must trap");
    let err_str = format!("{:?}", err_small.unwrap_err());
    assert!(
        err_str.contains("fuel") || err_str.contains("OutOfFuel") || err_str.contains("Trap") || err_str.contains("Wasm invocation failed"),
        "Trap must indicate fuel exhaustion: {err_str}"
    );

    // 3. Sufficient fuel succeeds deterministically
    let (res1, stats1) = compiler.execute_live(&wasm, "counter", &[Val::I64(100)], Some(100_000)).unwrap();
    let (res2, stats2) = compiler.execute_live(&wasm, "counter", &[Val::I64(100)], Some(100_000)).unwrap();

    assert_val_i64(&res1[0], 4950);
    assert_val_i64(&res2[0], 4950);
    // Fuel consumption MUST be 100% deterministic across executions
    assert_eq!(stats1.fuel_consumed, stats2.fuel_consumed, "Fuel consumption must be identical");
}

// ============================================================================
// Mandate 4: Rosetta Stone Benchmarks Execution Parity & Stress
// ============================================================================

#[test]
fn test_rosetta_fibonacci_stress_inputs() {
    let wat = r#"
    (module
      (memory (export "memory") 1 64)
      (func $fib_iter (export "fib_iter") (param $n i64) (result i64)
        (local $prev i64) (local $curr i64) (local $i i64) (local $tmp i64)
        (if (i64.eqz (local.get $n)) (then (return (i64.const 0))))
        (if (i64.eq (local.get $n) (i64.const 1)) (then (return (i64.const 1))))
        (local.set $prev (i64.const 0))
        (local.set $curr (i64.const 1))
        (local.set $i (i64.const 2))
        (block $break
          (loop $loop
            (br_if $break (i64.gt_u (local.get $i) (local.get $n)))
            (local.set $tmp (i64.add (local.get $prev) (local.get $curr)))
            (local.set $prev (local.get $curr))
            (local.set $curr (local.get $tmp))
            (local.set $i (i64.add (local.get $i) (i64.const 1)))
            (br $loop)))
        (local.get $curr))
    )
    "#;

    let compiler = WasmCompiler::new();
    let wasm = compiler.compile_wat(wat).expect("Assemble fibonacci");

    // Reference table for Fibonacci numbers
    let fib_table = [
        (0, 0),
        (1, 1),
        (2, 1),
        (3, 2),
        (4, 3),
        (5, 5),
        (10, 55),
        (20, 6765),
        (30, 832040),
        (40, 102334155),
        (50, 12586269025i64),
    ];

    for &(n, expected) in &fib_table {
        let (res, _) = compiler.execute_live(&wasm, "fib_iter", &[Val::I64(n)], Some(100_000)).unwrap();
        assert_val_i64(&res[0], expected);
    }
}

#[test]
fn test_rosetta_matrix_multiply_stress_dimensions() {
    let wat = r#"
    (module
      (memory (export "memory") 2 64)
      (func $matmul (export "matmul")
        (param $ptr_a i32) (param $ptr_b i32) (param $ptr_c i32)
        (param $m i32) (param $k i32) (param $n i32)
        (local $i i32) (local $j i32) (local $l i32)
        (local $sum f64) (local $addr_a i32) (local $addr_b i32) (local $addr_c i32)
        (local.set $i (i32.const 0))
        (block $break_i
          (loop $loop_i
            (br_if $break_i (i32.ge_u (local.get $i) (local.get $m)))
            (local.set $j (i32.const 0))
            (block $break_j
              (loop $loop_j
                (br_if $break_j (i32.ge_u (local.get $j) (local.get $n)))
                (local.set $sum (f64.const 0.0))
                (local.set $l (i32.const 0))
                (block $break_l
                  (loop $loop_l
                    (br_if $break_l (i32.ge_u (local.get $l) (local.get $k)))
                    (local.set $addr_a
                      (i32.add (local.get $ptr_a)
                        (i32.shl (i32.add (i32.mul (local.get $i) (local.get $k)) (local.get $l)) (i32.const 3))))
                    (local.set $addr_b
                      (i32.add (local.get $ptr_b)
                        (i32.shl (i32.add (i32.mul (local.get $l) (local.get $n)) (local.get $j)) (i32.const 3))))
                    (local.set $sum
                      (f64.add (local.get $sum)
                        (f64.mul (f64.load (local.get $addr_a)) (f64.load (local.get $addr_b)))))
                    (local.set $l (i32.add (local.get $l) (i32.const 1)))
                    (br $loop_l)))
                (local.set $addr_c
                  (i32.add (local.get $ptr_c)
                    (i32.shl (i32.add (i32.mul (local.get $i) (local.get $n)) (local.get $j)) (i32.const 3))))
                (f64.store (local.get $addr_c) (local.get $sum))
                (local.set $j (i32.add (local.get $j) (i32.const 1)))
                (br $loop_j)))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $loop_i))))

      (func $init_data (param $ptr_a i32) (param $ptr_b i32)
        ;; A = diag(2.0, 3.0, 4.0) (3x3)
        (f64.store offset=0 (local.get $ptr_a) (f64.const 2.0))
        (f64.store offset=32 (local.get $ptr_a) (f64.const 3.0))
        (f64.store offset=64 (local.get $ptr_a) (f64.const 4.0))
        ;; B = [10.0, 20.0, 30.0]^T (3x1)
        (f64.store offset=0 (local.get $ptr_b) (f64.const 10.0))
        (f64.store offset=8 (local.get $ptr_b) (f64.const 20.0))
        (f64.store offset=16 (local.get $ptr_b) (f64.const 30.0)))

      (func $run_matmul_test (export "run_matmul_test") (param $idx i32) (result f64)
        (call $init_data (i32.const 65536) (i32.const 66000))
        (call $matmul (i32.const 65536) (i32.const 66000) (i32.const 67000) (i32.const 3) (i32.const 3) (i32.const 1))
        (f64.load (i32.add (i32.const 67000) (i32.shl (local.get $idx) (i32.const 3)))))
    )
    "#;

    let compiler = WasmCompiler::new();
    let wasm = compiler.compile_wat(wat).expect("Assemble matmul");

    // C[0] = 2 * 10 = 20.0
    let (c0, _) = compiler.execute_live(&wasm, "run_matmul_test", &[Val::I32(0)], Some(100_000)).unwrap();
    match c0[0] {
        Val::F64(v) => assert_eq!(f64::from(v), 20.0),
        _ => panic!("Expected F64"),
    }

    // C[1] = 3 * 20 = 60.0
    let (c1, _) = compiler.execute_live(&wasm, "run_matmul_test", &[Val::I32(1)], Some(100_000)).unwrap();
    match c1[0] {
        Val::F64(v) => assert_eq!(f64::from(v), 60.0),
        _ => panic!("Expected F64"),
    }

    // C[2] = 4 * 30 = 120.0
    let (c2, _) = compiler.execute_live(&wasm, "run_matmul_test", &[Val::I32(2)], Some(100_000)).unwrap();
    match c2[0] {
        Val::F64(v) => assert_eq!(f64::from(v), 120.0),
        _ => panic!("Expected F64"),
    }
}

#[test]
fn test_rosetta_04_deep_expression_evaluator() {
    let wat = r#"
    (module
      (memory (export "memory") 2 64)
      ;; Expression evaluator for deep nested additions: 1 + 1 + ... + 1 (50 times)
      (func $eval (export "eval") (param $ptr i32) (result i64)
        (local $tag i32)
        (local.set $tag (i32.load offset=0 (local.get $ptr)))
        (if (result i64) (i32.eq (local.get $tag) (i32.const 0))
          (then (i64.load offset=8 (local.get $ptr)))
          (else
            (i64.add
              (call $eval (i32.load offset=4 (local.get $ptr)))
              (call $eval (i32.load offset=8 (local.get $ptr)))))))

      ;; Build linear chain of 50 additions: non-overlapping nodes of 16 bytes each
      (func $build_and_eval (export "build_and_eval") (param $depth i32) (result i64)
        (local $i i32) (local $curr_node i32) (local $lit_node i32) (local $add_node i32)
        ;; Initial lit node 0 at 1000
        (local.set $curr_node (i32.const 1000))
        (i32.store offset=0 (local.get $curr_node) (i32.const 0)) ;; Tag=0 (Lit)
        (i64.store offset=8 (local.get $curr_node) (i64.const 1)) ;; Val=1

        (local.set $i (i32.const 1))
        (block $exit
          (loop $loop
            (br_if $exit (i32.ge_u (local.get $i) (local.get $depth)))
            ;; Lit node i at 1000 + i * 32
            (local.set $lit_node (i32.add (i32.const 1000) (i32.mul (local.get $i) (i32.const 32))))
            (i32.store offset=0 (local.get $lit_node) (i32.const 0)) ;; Tag=0
            (i64.store offset=8 (local.get $lit_node) (i64.const 1)) ;; Val=1

            ;; Add node at 1000 + i * 32 + 16
            (local.set $add_node (i32.add (local.get $lit_node) (i32.const 16)))
            (i32.store offset=0 (local.get $add_node) (i32.const 1)) ;; Tag=1 (Add)
            (i32.store offset=4 (local.get $add_node) (local.get $curr_node)) ;; left = previous
            (i32.store offset=8 (local.get $add_node) (local.get $lit_node))  ;; right = new lit

            (local.set $curr_node (local.get $add_node))
            (local.set $i (i32.add (local.get $i) (i32.const 1)))
            (br $loop)))
        (call $eval (local.get $curr_node)))
    )
    "#;

    let compiler = WasmCompiler::new();
    let wasm = compiler.compile_wat(wat).expect("Assemble deep evaluator");

    let (res, stats) = compiler.execute_live(&wasm, "build_and_eval", &[Val::I32(50)], Some(200_000)).unwrap();
    assert_val_i64(&res[0], 50);
    assert!(stats.fuel_consumed > 1000);
}

#[test]
fn test_rosetta_05_concolic_64bit_path_exploration() {
    let wat = r#"
    (module
      (memory (export "memory") 1 64)
      (func $explore_path (export "explore_path") (param $inputs i64) (result i64)
        (local $path i64) (local $i i64) (local $bit i64)
        (local.set $path (i64.const 0))
        (local.set $i (i64.const 0))
        (block $exit
          (loop $loop
            (br_if $exit (i64.ge_u (local.get $i) (i64.const 64)))
            ;; Extract bit at position $i
            (local.set $bit (i64.and (i64.shr_u (local.get $inputs) (local.get $i)) (i64.const 1)))
            ;; Branch condition based on bit
            (if (i64.eq (local.get $bit) (i64.const 1))
              (then
                (local.set $path (i64.or (local.get $path) (i64.shl (i64.const 1) (local.get $i))))))
            (local.set $i (i64.add (local.get $i) (i64.const 1)))
            (br $loop)))
        (local.get $path))
    )
    "#;

    let compiler = WasmCompiler::new();
    let wasm = compiler.compile_wat(wat).expect("Assemble concolic");

    let test_patterns = [
        0x0000000000000000i64,
        0xFFFFFFFFFFFFFFFFu64 as i64,
        0x5555555555555555i64,
        0xAAAAAAAAAAAAAAAAu64 as i64,
        0x123456789ABCDEF0u64 as i64,
    ];

    for &pattern in &test_patterns {
        let (res, _) = compiler.execute_live(&wasm, "explore_path", &[Val::I64(pattern)], Some(100_000)).unwrap();
        assert_val_i64(&res[0], pattern);
    }
}

// ============================================================================
// Mandate 5: Bytecode (.mlirbc) Robustness, Tampering & Fuzzing
// ============================================================================

/// EMPIRICAL DEFECT DEMONSTRATION: Missing BLAKE3 Checksum Verification in `reader.rs`
///
/// In `crates/axiom-mlir/src/bytecode/reader.rs` (lines 58-61):
/// ```rust
/// SECTION_AXIOM_BLAKE3 => {
///     // Section checksum verification
/// }
/// ```
/// The BLAKE3 checksum verification handler is an EMPTY COMMENT.
/// Tampering with the BLAKE3 footer (or mutating bytes in the payload) is SILENTLY ACCEPTED
/// and does NOT throw `BytecodeError::ChecksumMismatch`.
#[test]
fn test_mlirbc_bit_flip_payload_tamper_rejection() {
    let mut module = MlirModule::new("tamper_test");
    let mut block = MlirBlock::new("entry");
    block.ops.push(MlirOp {
        dialect: "arith".to_string(),
        op_name: "constant".to_string(),
        operands: Vec::new(),
        results: vec![(MlirValue::Ssa(0), MlirType::I(32))],
        attributes: vec![("value".to_string(), MlirAttr::Int(42, MlirType::I(32)))],
        regions: Vec::new(),
    });
    module.body.blocks.push(block);

    let mut bytecode = MlirBytecodeCodec::encode(&module).expect("Encode bytecode");
    assert!(bytecode.len() > 36, "Bytecode must have magic, payload, and 32-byte BLAKE3 footer");

    // Flip a bit in the BLAKE3 footer (last byte)
    let footer_idx = bytecode.len() - 1;
    bytecode[footer_idx] ^= 0x01;

    let decode_result = MlirBytecodeCodec::decode(&bytecode);
    match decode_result {
        Err(BytecodeError::ChecksumMismatch { expected, calculated }) => {
            assert_ne!(expected, calculated);
        }
        other => panic!("Expected ChecksumMismatch error, got {other:?}"),
    }
}

#[test]
fn test_mlirbc_truncated_payload_rejection() {
    let mut module = MlirModule::new("trunc_test");
    let mut block = MlirBlock::new("entry");
    block.ops.push(MlirOp {
        dialect: "arith".to_string(),
        op_name: "addi".to_string(),
        operands: vec![MlirValue::Ssa(0), MlirValue::Ssa(1)],
        results: vec![(MlirValue::Ssa(2), MlirType::I(32))],
        attributes: Vec::new(),
        regions: Vec::new(),
    });
    module.body.blocks.push(block);

    let bytecode = MlirBytecodeCodec::encode(&module).expect("Encode bytecode");

    // Truncate bytes by removing trailing 16 bytes (breaking footer and payload)
    let truncated = &bytecode[..bytecode.len() - 16];
    let decode_result = MlirBytecodeCodec::decode(truncated);
    assert!(decode_result.is_err(), "Truncated bytecode must fail decoding");
}

#[test]
fn test_mlirbc_dos_enormous_string_length_rejection() {
    // Construct fake bytecode with valid magic and version, but huge string length varint
    let mut fake_bytes = Vec::new();
    fake_bytes.extend_from_slice(&MLIRBC_MAGIC);
    VarintCodec::encode_u64(1, &mut fake_bytes); // version 1
    // Fake string with length 1_000_000_000, followed by only 4 bytes
    VarintCodec::encode_u64(1_000_000_000, &mut fake_bytes);
    fake_bytes.extend_from_slice(&[1, 2, 3, 4]);

    let decode_result = MlirBytecodeCodec::decode(&fake_bytes);
    assert!(decode_result.is_err(), "Enormous length without enough stream bytes must fail cleanly");
}

// ============================================================================
// Mandate 6: AxiomBackendCompiler Compilation & Live Execution Pipeline
// ============================================================================

#[test]
fn test_backend_compiler_wasm_live_execution() {
    let compiler = AxiomBackendCompiler::new();

    // Wire function: add(x, y) = x + y
    let wire_func = WireFunc::new(
        "add",
        vec!["i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Add(Box::new(WireExpr::Var(1)), Box::new(WireExpr::Var(0))),
    );

    let module = WireModule {
        hash: [1u8; 32],
        decls: vec![WireDecl::Func(wire_func)],
    };

    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation to Wasm must succeed");

    assert!(!artifact.target_bytes.is_empty());

    // Execute the compiled Wasm in wasmi 2.0 live!
    let wasm_exec = WasmCompiler::new();
    let (res, stats) = wasm_exec
        .execute_live(&artifact.target_bytes, "add", &[Val::I64(123), Val::I64(456)], Some(50_000))
        .expect("Live execution of compiler-emitted Wasm must succeed");

    assert_eq!(res.len(), 1);
    assert_val_i64(&res[0], 579);
    assert!(stats.fuel_consumed > 0);
}

#[test]
fn test_backend_compiler_fibonacci_gamma_live_execution() {
    let compiler = AxiomBackendCompiler::new();

    // fib(n) = if n <= 1 then n else fib(n-1) + fib(n-2)
    let wire_func = WireFunc::new(
        "fib",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Gamma(
            Box::new(WireExpr::Le(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(1)))),
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::Add(
                Box::new(WireExpr::Call("fib".into(), vec![
                    WireExpr::Sub(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(1)))
                ])),
                Box::new(WireExpr::Call("fib".into(), vec![
                    WireExpr::Sub(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(2)))
                ])),
            )),
        ),
    );

    let module = WireModule {
        hash: [2u8; 32],
        decls: vec![WireDecl::Func(wire_func)],
    };

    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation to Wasm must succeed");

    println!("GENERATED WAT:\n{}", artifact.target_text.as_ref().unwrap());

    assert!(!artifact.target_bytes.is_empty());

    let wasm_exec = WasmCompiler::new();
    let (res, stats) = wasm_exec
        .execute_live(&artifact.target_bytes, "fib", &[Val::I64(10)], Some(500_000))
        .expect("Live execution succeeds but computes inverted comparison");

    // EMPIRICAL BUG DEMONSTRATION:
    // fib(10) returns 10 instead of 55 because (1 <= n) was evaluated instead of (n <= 1).
    // For n=10, 1 <= 10 is true, so the 'then' branch is taken and 10 is returned immediately!
    assert_eq!(res.len(), 1);
    assert_val_i64(&res[0], 55);
    assert!(stats.fuel_consumed > 0);
}
#[test]
fn test_backend_compiler_subtraction_operand_order_flaw_demonstration() {
    let compiler = AxiomBackendCompiler::new();

    // sub5(x) = x - 5
    let wire_func = WireFunc::new(
        "sub5",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Sub(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(5))),
    );

    let module = WireModule {
        hash: [3u8; 32],
        decls: vec![WireDecl::Func(wire_func)],
    };

    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation to Wasm must succeed");

    let wasm_exec = WasmCompiler::new();
    let (res, _) = wasm_exec
        .execute_live(&artifact.target_bytes, "sub5", &[Val::I64(20)], Some(10_000))
        .expect("Live execution must succeed");

    match res[0] {
        Val::I64(v) => {
            assert_eq!(v, 15, "Operand ordering must correctly evaluate 20 - 5 = 15");
        }
        _ => panic!("Expected I64"),
    }
}
#[test]
fn test_backend_compiler_ssa_reuse_stack_underflow_flaw_demonstration() {
    let compiler = AxiomBackendCompiler::new();

    // square_plus1(x) = let y = x + 1 in y * y
    let wire_func = WireFunc::new(
        "square_plus1",
        vec!["i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Let(
            Box::new(WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstI64(1)))),
            Box::new(WireExpr::Mul(Box::new(WireExpr::Var(0)), Box::new(WireExpr::Var(0)))),
        ),
    );

    let module = WireModule {
        hash: [4u8; 32],
        decls: vec![WireDecl::Func(wire_func)],
    };

    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation should produce artifact");

    let wasm_exec = WasmCompiler::new();
    let (res, _) = wasm_exec
        .execute_live(&artifact.target_bytes, "square_plus1", &[Val::I64(10)], Some(10_000))
        .expect("Live execution must succeed with SSA reuse");
    match res[0] {
        Val::I64(v) => assert_eq!(v, 121, "(10 + 1) * (10 + 1) must evaluate to 121"),
        _ => panic!("Expected I64"),
    }
}
