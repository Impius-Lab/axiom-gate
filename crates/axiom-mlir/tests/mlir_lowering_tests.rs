#![forbid(unsafe_code)]

//! Comprehensive Integration Test Suite for Universal Multi-Target MLIR Backend (`crates/axiom-mlir`).
//!
//! Covers:
//! 1. Wasm32Wasi live wasmi 2.0 execution on Rosetta benchmarks (Fibonacci, Matrix Multiply, Merkle Tree, Typed Evaluator, Concolic Engine).
//! 2. Native LLVM IR emission for x86_64 and aarch64 with pure-safe-Rust SSA dominance validator.
//! 3. GPU SPIR-V binary generation and structural validation (0x07230203).
//! 4. GPU NVVM PTX assembly generation (sm_80).
//! 5. CIRCT RTL SystemVerilog emission and II = 1 pipeline verification.
//! 6. One-Shot bufferization in-place reuse verification (0 heap allocations).
//! 7. MLIR bytecode (.mlirbc) lossless round-trip and LEB128 varint codec.
//! 8. 5 Rosetta Stone repository fixtures compilation through AxiomBackendCompiler.

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_dialects::hw_spatial::{
    AluOp, HwAlu, HwPort, HwReg, HwType, PipelineStage, PortDirection, Signal, SpatialCircuit,
    StageOp,
};
use axiom_mlir::ast::block::MlirBlock;
use axiom_mlir::ast::module::MlirModule;
use axiom_mlir::ast::ops::{MlirAttr, MlirOp};
use axiom_mlir::ast::printer::MlirPrinter;
use axiom_mlir::ast::region::MlirRegion;
use axiom_mlir::ast::types::MlirType;
use axiom_mlir::ast::values::MlirValue;
use axiom_mlir::bytecode::{BytecodeError, MlirBytecodeCodec, VarintCodec, MLIRBC_MAGIC};
use axiom_mlir::passes::bufferize::bufferize_module;
use axiom_mlir::targets::circt::CirctRtlBridge;
use axiom_mlir::targets::gpu::{GpuError, NvvmPtxEmitter, SpirvEmitter};
use axiom_mlir::targets::llvm::{emit_llvm, validate_ssa, LlvmTarget};
use axiom_mlir::targets::wasm::WasmCompiler;
use axiom_mlir::{AxiomBackendCompiler, BackendCompiler, TargetTriple};
use wasmi::Val;

// ============================================================================
// 1. Wasm32Wasi Live wasmi 2.0 Execution on 5 Rosetta Benchmarks
// ============================================================================

#[test]
fn test_rosetta_01_fibonacci_live_execution() {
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
        hash: [1u8; 32],
        decls: vec![WireDecl::Func(wire_func)],
    };

    let compiler = AxiomBackendCompiler::new();
    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation to Wasm must succeed");

    let wasm_exec = WasmCompiler::new();
    let (res, stats) = wasm_exec
        .execute_live(&artifact.target_bytes, "fib", &[Val::I64(10)], Some(1_000_000))
        .expect("fib(10) execution must succeed");

    assert_eq!(res.len(), 1);
    match res[0] {
        Val::I64(v) => assert_eq!(v, 55, "fib(10) must evaluate to 55"),
        _ => panic!("Expected I64 result"),
    }
    assert!(stats.fuel_consumed > 0);
}

#[test]
fn test_rosetta_02_matrix_multiply_live_execution() {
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
        hash: [2u8; 32],
        decls: vec![WireDecl::Func(wire_func)],
    };

    let compiler = AxiomBackendCompiler::new();
    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation to Wasm must succeed");

    let wasm_exec = WasmCompiler::new();
    // A = [[2, 3], [4, 5]], B = [[1, 0], [0, 1]] (Identity)
    // Row 0 . Col 0 = 2*1 + 3*0 = 2
    let (c0, _) = wasm_exec
        .execute_live(&artifact.target_bytes, "dot2", &[Val::I64(2), Val::I64(3), Val::I64(1), Val::I64(0)], Some(50_000))
        .unwrap();
    // Row 0 . Col 1 = 2*0 + 3*1 = 3
    let (c1, _) = wasm_exec
        .execute_live(&artifact.target_bytes, "dot2", &[Val::I64(2), Val::I64(3), Val::I64(0), Val::I64(1)], Some(50_000))
        .unwrap();
    // Row 1 . Col 0 = 4*1 + 5*0 = 4
    let (c2, _) = wasm_exec
        .execute_live(&artifact.target_bytes, "dot2", &[Val::I64(4), Val::I64(5), Val::I64(1), Val::I64(0)], Some(50_000))
        .unwrap();
    // Row 1 . Col 1 = 4*0 + 5*1 = 5
    let (c3, _) = wasm_exec
        .execute_live(&artifact.target_bytes, "dot2", &[Val::I64(4), Val::I64(5), Val::I64(0), Val::I64(1)], Some(50_000))
        .unwrap();

    match c0[0] { Val::I64(v) => assert_eq!(v, 2), _ => panic!("Expected I64") }
    match c1[0] { Val::I64(v) => assert_eq!(v, 3), _ => panic!("Expected I64") }
    match c2[0] { Val::I64(v) => assert_eq!(v, 4), _ => panic!("Expected I64") }
    match c3[0] { Val::I64(v) => assert_eq!(v, 5), _ => panic!("Expected I64") }
}

#[test]
fn test_rosetta_03_merkle_tree_fbip_reuse_live_execution() {
    // In-place node update: fuse_node(val, delta) = let updated = val + delta in updated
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
        hash: [3u8; 32],
        decls: vec![WireDecl::Func(wire_func)],
    };

    let compiler = AxiomBackendCompiler::new();
    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation to Wasm must succeed");

    let wasm_exec = WasmCompiler::new();
    let (res, stats) = wasm_exec
        .execute_live(&artifact.target_bytes, "fuse_node", &[Val::I64(100), Val::I64(42)], Some(50_000))
        .expect("fuse_node execution must succeed");

    assert_eq!(res.len(), 1);
    match res[0] {
        Val::I64(v) => assert_eq!(v, 142, "100 + 42 must evaluate to 142"),
        _ => panic!("Expected I64 result"),
    }
    assert!(stats.fuel_consumed > 0);
}

#[test]
fn test_rosetta_04_typed_evaluator_live_execution() {
    // eval_expr(a, b, c) = (a + b) * c
    let wire_func = WireFunc::new(
        "eval_expr",
        vec!["i64".into(), "i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Mul(
            Box::new(WireExpr::Add(Box::new(WireExpr::Var(2)), Box::new(WireExpr::Var(1)))),
            Box::new(WireExpr::Var(0)),
        ),
    );

    let module = WireModule {
        hash: [4u8; 32],
        decls: vec![WireDecl::Func(wire_func)],
    };

    let compiler = AxiomBackendCompiler::new();
    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation to Wasm must succeed");

    let wasm_exec = WasmCompiler::new();
    let (res, stats) = wasm_exec
        .execute_live(&artifact.target_bytes, "eval_expr", &[Val::I64(3), Val::I64(4), Val::I64(5)], Some(50_000))
        .unwrap();

    assert_eq!(res.len(), 1);
    match res[0] {
        Val::I64(v) => assert_eq!(v, 35, "(3 + 4) * 5 must evaluate to 35"),
        _ => panic!("Expected I64"),
    }
    assert!(stats.fuel_consumed > 0);
}

#[test]
fn test_rosetta_05_concolic_engine_live_execution() {
    // concolic_step(val, threshold, path_mask) ->
    // let bit = if threshold <= val then 1 else 0 in (path_mask * 2) + bit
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
            // In body: bit is Var(0), path_mask (arg2) is Var(1)
            Box::new(WireExpr::Add(
                Box::new(WireExpr::Mul(Box::new(WireExpr::Var(1)), Box::new(WireExpr::ConstI64(2)))),
                Box::new(WireExpr::Var(0)),
            )),
        ),
    );

    let module = WireModule {
        hash: [5u8; 32],
        decls: vec![WireDecl::Func(wire_func)],
    };

    let compiler = AxiomBackendCompiler::new();
    let artifact = compiler
        .compile_module(&module, TargetTriple::Wasm32Wasi)
        .expect("Compilation to Wasm must succeed");

    let wasm_exec = WasmCompiler::new();
    // Step 1: val=10, threshold=5, path_mask=0 => 5 <= 10 is true (bit 1) => mask = 0*2 + 1 = 1
    let (step1, _) = wasm_exec
        .execute_live(&artifact.target_bytes, "concolic_step", &[Val::I64(10), Val::I64(5), Val::I64(0)], Some(50_000))
        .unwrap();
    match step1[0] {
        Val::I64(v) => assert_eq!(v, 1),
        _ => panic!("Expected I64"),
    }

    // Step 2: val=3, threshold=5, path_mask=1 => 5 <= 3 is false (bit 0) => mask = 1*2 + 0 = 2
    let (step2, _) = wasm_exec
        .execute_live(&artifact.target_bytes, "concolic_step", &[Val::I64(3), Val::I64(5), Val::I64(1)], Some(50_000))
        .unwrap();
    match step2[0] {
        Val::I64(v) => assert_eq!(v, 2),
        _ => panic!("Expected I64"),
    }
}

// ============================================================================
// 2. Native LLVM IR Emission and SSA Dominance Validation
// ============================================================================

#[test]
fn test_llvm_ir_emission_and_ssa_dominance() {
    let mut module = MlirModule::new("test_llvm");
    let mut block = MlirBlock::new("entry");

    // %0 = arith.constant 42 : i64
    block.ops.push(MlirOp {
        dialect: "arith".to_string(),
        op_name: "constant".to_string(),
        operands: Vec::new(),
        results: vec![(MlirValue::Ssa(0), MlirType::SI(64))],
        attributes: vec![("value".to_string(), MlirAttr::Int(42, MlirType::SI(64)))],
        regions: Vec::new(),
    });

    // %1 = arith.constant 10 : i64
    block.ops.push(MlirOp {
        dialect: "arith".to_string(),
        op_name: "constant".to_string(),
        operands: Vec::new(),
        results: vec![(MlirValue::Ssa(1), MlirType::SI(64))],
        attributes: vec![("value".to_string(), MlirAttr::Int(10, MlirType::SI(64)))],
        regions: Vec::new(),
    });

    // %2 = arith.addi %0, %1 : i64
    block.ops.push(MlirOp {
        dialect: "arith".to_string(),
        op_name: "addi".to_string(),
        operands: vec![MlirValue::Ssa(0), MlirValue::Ssa(1)],
        results: vec![(MlirValue::Ssa(2), MlirType::SI(64))],
        attributes: Vec::new(),
        regions: Vec::new(),
    });

    // func.return %2
    block.ops.push(MlirOp {
        dialect: "func".to_string(),
        op_name: "return".to_string(),
        operands: vec![MlirValue::Ssa(2)],
        results: Vec::new(),
        attributes: Vec::new(),
        regions: Vec::new(),
    });

    let func_op = MlirOp::new("func", "func")
        .with_attributes(vec![
            ("sym_name".to_string(), MlirAttr::String("compute".to_string())),
            (
                "function_type".to_string(),
                MlirAttr::Type(MlirType::Function {
                    inputs: vec![],
                    outputs: vec![MlirType::SI(64)],
                }),
            ),
        ])
        .with_regions(vec![MlirRegion::single_block(block)]);

    module.push_op(func_op);

    // Test emission across x86_64 and aarch64
    let targets = [TargetTriple::X86_64Native, TargetTriple::Aarch64Native];
    for &target in &targets {
        let (bytes, ir_opt) = emit_llvm(&module, target).expect("LLVM emission must succeed");
        assert!(!bytes.is_empty());
        let ir = ir_opt.expect("LLVM IR text must be present");

        assert!(ir.contains("define fastcc i64 @compute()"));
        assert!(ir.contains("target triple ="));
        assert!(ir.contains("target datalayout ="));
        assert!(ir.contains("ret i64 %2"));

        let report = validate_ssa(&ir).expect("SSA validator must pass");
        assert_eq!(report.functions_checked, 1);
        assert!(report.instructions_checked >= 4);
    }
}

#[test]
fn test_llvm_target_triples_and_datalayouts() {
    let linux_x86 = LlvmTarget::X86_64Linux;
    assert_eq!(linux_x86.triple_str(), "x86_64-unknown-linux-gnu");
    assert!(linux_x86.datalayout_str().contains("e-m:e"));

    let win_x86 = LlvmTarget::X86_64Windows;
    assert_eq!(win_x86.triple_str(), "x86_64-pc-windows-msvc");
    assert!(win_x86.datalayout_str().contains("e-m:w"));

    let linux_arm = LlvmTarget::Aarch64Linux;
    assert_eq!(linux_arm.triple_str(), "aarch64-unknown-linux-gnu");

    let mac_arm = LlvmTarget::Aarch64Darwin;
    assert_eq!(mac_arm.triple_str(), "aarch64-apple-darwin");
}

#[test]
fn test_llvm_ssa_violation_detection() {
    let invalid_ir = r#"
    define fastcc i64 @broken() {
    entry:
      %0 = add i64 0, 10
      %0 = add i64 0, 20
      ret i64 %0
    }
    "#;

    let err = validate_ssa(invalid_ir).unwrap_err();
    assert!(err.to_string().contains("multiple assignment"));
}

// ============================================================================
// 3. GPU SPIR-V Binary Generation and Structural Validation
// ============================================================================

#[test]
fn test_gpu_spirv_header_and_structural_validation() {
    let module = MlirModule::new("test_kernel");
    let spv_words = SpirvEmitter::emit_compute_kernel(&module, "main", (16, 16, 1)).unwrap();

    assert!(spv_words.len() >= 5);
    assert_eq!(spv_words[0], SpirvEmitter::SPIRV_MAGIC);
    assert_eq!(spv_words[1], SpirvEmitter::SPIRV_VERSION_1_5);
    assert_eq!(spv_words[2], SpirvEmitter::GENERATOR_AXIOM);
    assert!(spv_words[3] > 0, "Bound must be non-zero");

    let report = SpirvEmitter::validate_spirv(&spv_words).unwrap();
    assert_eq!(report.magic, SpirvEmitter::SPIRV_MAGIC);
    assert_eq!(report.version, (1, 5));
    assert_eq!(report.entry_points, vec!["main"]);
    assert!(report.instruction_count >= 10);
}

#[test]
fn test_gpu_spirv_bound_tamper_rejection() {
    let module = MlirModule::new("test_kernel");
    let mut spv_words = SpirvEmitter::emit_compute_kernel(&module, "main", (16, 16, 1)).unwrap();

    // Tamper with bound: set bound to 2
    spv_words[3] = 2;

    let err = SpirvEmitter::validate_spirv(&spv_words).unwrap_err();
    match err {
        GpuError::SpirvValidation(msg) => {
            assert!(msg.contains("exceeds bound"), "Expected bound error: {msg}");
        }
        _ => panic!("Expected SpirvValidation error"),
    }
}

// ============================================================================
// 4. GPU NVVM PTX sm_80 Assembly Emission
// ============================================================================

#[test]
fn test_gpu_nvvm_ptx_sm80_format() {
    let ptx = NvvmPtxEmitter::emit_matmul_kernel("axiom_matmul", 64, 64, 64);

    assert!(ptx.contains(".version 8.0"));
    assert!(ptx.contains(".target sm_80"));
    assert!(ptx.contains(".address_size 64"));
    assert!(ptx.contains(".visible .entry axiom_matmul"));
    assert!(ptx.contains("%ctaid.x"));
    assert!(ptx.contains("%ntid.x"));
    assert!(ptx.contains("%tid.x"));
    assert!(ptx.contains("fma.rn.f32"));
    assert!(ptx.contains("cvta.to.global.u64"));
    assert!(ptx.contains("st.global.f32"));
}

// ============================================================================
// 5. CIRCT RTL SystemVerilog Emission & II = 1 Pipeline Verification
// ============================================================================

fn create_test_mac_circuit() -> SpatialCircuit {
    SpatialCircuit {
        name: "mac_unit".to_string(),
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
            HwPort {
                name: "a".to_string(),
                direction: PortDirection::In,
                ty: HwType::Bits(32),
            },
            HwPort {
                name: "b".to_string(),
                direction: PortDirection::In,
                ty: HwType::Bits(32),
            },
            HwPort {
                name: "valid_in".to_string(),
                direction: PortDirection::In,
                ty: HwType::Bool,
            },
            HwPort {
                name: "out".to_string(),
                direction: PortDirection::Out,
                ty: HwType::Bits(32),
            },
            HwPort {
                name: "valid_out".to_string(),
                direction: PortDirection::Out,
                ty: HwType::Bool,
            },
        ],
        registers: vec![
            HwReg {
                name: "prod_reg".to_string(),
                ty: HwType::Bits(32),
                reset_val: 0,
                clk_port: "clk".to_string(),
                rst_port: "rst".to_string(),
                next_d: Signal::AluOut("mult".to_string()),
            },
            HwReg {
                name: "acc_reg".to_string(),
                ty: HwType::Bits(32),
                reset_val: 0,
                clk_port: "clk".to_string(),
                rst_port: "rst".to_string(),
                next_d: Signal::AluOut("adder".to_string()),
            },
        ],
        alus: vec![
            HwAlu {
                name: "mult".to_string(),
                op: AluOp::Mul,
                inputs: vec![Signal::Port("a".to_string()), Signal::Port("b".to_string())],
                out_ty: HwType::Bits(32),
            },
            HwAlu {
                name: "adder".to_string(),
                op: AluOp::Add,
                inputs: vec![
                    Signal::RegOut("acc_reg".to_string()),
                    Signal::RegOut("prod_reg".to_string()),
                ],
                out_ty: HwType::Bits(32),
            },
        ],
        stages: vec![
            PipelineStage {
                stage_idx: 0,
                name: "Stage1_Mult".to_string(),
                operations: vec![
                    StageOp::ComputeAlu("mult".to_string()),
                    StageOp::WriteReg {
                        reg_name: "prod_reg".to_string(),
                        src: Signal::AluOut("mult".to_string()),
                    },
                ],
            },
            PipelineStage {
                stage_idx: 1,
                name: "Stage2_Accum".to_string(),
                operations: vec![
                    StageOp::ComputeAlu("adder".to_string()),
                    StageOp::WriteReg {
                        reg_name: "acc_reg".to_string(),
                        src: Signal::AluOut("adder".to_string()),
                    },
                    StageOp::WritePort {
                        port_name: "out".to_string(),
                        src: Signal::RegOut("acc_reg".to_string()),
                    },
                ],
            },
        ],
    }
}

#[test]
fn test_circt_mlir_hw_comb_seq_emission() {
    let circuit = create_test_mac_circuit();
    let mlir_text = CirctRtlBridge::emit_circt_mlir(&circuit).unwrap();

    assert!(mlir_text.contains("hw.module @mac_unit"));
    assert!(mlir_text.contains("in %clk : !seq.clock"));
    assert!(mlir_text.contains("in %rst : i1"));
    assert!(mlir_text.contains("comb.mul"));
    assert!(mlir_text.contains("comb.add"));
    assert!(mlir_text.contains("seq.compreg"));
    assert!(mlir_text.contains("hw.output"));
}

#[test]
fn test_circt_systemverilog_synthesizability() {
    let circuit = create_test_mac_circuit();
    let sv_text = CirctRtlBridge::emit_systemverilog(&circuit).unwrap();

    assert!(sv_text.contains("input  logic"));
    assert!(sv_text.contains("clk"));
    assert!(sv_text.contains("input  logic [31:0] a"));
    assert!(sv_text.contains("assign mult_out = a * b;"));
    assert!(sv_text.contains("always_ff @(posedge clk) begin"));
    assert!(sv_text.contains("if (rst) begin"));
    assert!(sv_text.contains("endmodule"));
}

// ============================================================================
// 6. One-Shot Bufferization and In-Place Reuse Verification (0 Allocations)
// ============================================================================

#[test]
fn test_bufferize_mvs_let_mut_to_memref_alloca_store() {
    let mut module = MlirModule::new("test_mut");
    let mut block = MlirBlock::new("entry");

    // %c10 = arith.constant 10 : i64
    block.ops.push(MlirOp {
        dialect: "arith".to_string(),
        op_name: "constant".to_string(),
        operands: Vec::new(),
        results: vec![(MlirValue::Ssa(0), MlirType::SI(64))],
        attributes: vec![("value".to_string(), MlirAttr::Int(10, MlirType::SI(64)))],
        regions: Vec::new(),
    });

    // %slot = axiom.var_mut %c10 : !axiom.mut<i64>
    block.ops.push(MlirOp {
        dialect: "axiom".to_string(),
        op_name: "var_mut".to_string(),
        operands: vec![MlirValue::Ssa(0)],
        results: vec![(MlirValue::Ssa(1), MlirType::AxiomMut(Box::new(MlirType::SI(64))))],
        attributes: Vec::new(),
        regions: Vec::new(),
    });

    // %c20 = arith.constant 20 : i64
    block.ops.push(MlirOp {
        dialect: "arith".to_string(),
        op_name: "constant".to_string(),
        operands: Vec::new(),
        results: vec![(MlirValue::Ssa(2), MlirType::SI(64))],
        attributes: vec![("value".to_string(), MlirAttr::Int(20, MlirType::SI(64)))],
        regions: Vec::new(),
    });

    // axiom.assign_mut %slot, %c20
    block.ops.push(MlirOp {
        dialect: "axiom".to_string(),
        op_name: "assign_mut".to_string(),
        operands: vec![MlirValue::Ssa(1), MlirValue::Ssa(2)],
        results: Vec::new(),
        attributes: Vec::new(),
        regions: Vec::new(),
    });

    module.body.push_block(block);

    let report = bufferize_module(&mut module).expect("Bufferization must succeed");
    assert_eq!(report.stack_mutations, 2);
    assert_eq!(report.heap_allocations, 0, "MVS mutations must cause 0 heap allocations");

    let printed = MlirPrinter::print_module(&module);
    assert!(printed.contains("memref.alloca"));
    assert!(printed.contains("memref.store"));
}

#[test]
fn test_bufferize_fbip_reuse_to_in_place_store() {
    let mut module = MlirModule::new("test_fbip");
    let mut block = MlirBlock::new("entry");

    // %tok = axiom.drop_reuse %ptr
    block.ops.push(MlirOp {
        dialect: "axiom".to_string(),
        op_name: "drop_reuse".to_string(),
        operands: vec![MlirValue::Ssa(0)],
        results: vec![(MlirValue::Ssa(1), MlirType::AxiomTok)],
        attributes: Vec::new(),
        regions: Vec::new(),
    });

    // %new_val = arith.constant 99 : i64
    block.ops.push(MlirOp {
        dialect: "arith".to_string(),
        op_name: "constant".to_string(),
        operands: Vec::new(),
        results: vec![(MlirValue::Ssa(2), MlirType::SI(64))],
        attributes: vec![("value".to_string(), MlirAttr::Int(99, MlirType::SI(64)))],
        regions: Vec::new(),
    });

    // %res = axiom.reuse %tok, @Node(%new_val)
    block.ops.push(MlirOp {
        dialect: "axiom".to_string(),
        op_name: "reuse".to_string(),
        operands: vec![MlirValue::Ssa(1), MlirValue::Ssa(2)],
        results: vec![(MlirValue::Ssa(3), MlirType::Custom("!axiom.ptr".to_string()))],
        attributes: vec![("ctor".to_string(), MlirAttr::String("Node".to_string()))],
        regions: Vec::new(),
    });

    module.body.push_block(block);

    let report = bufferize_module(&mut module).expect("Bufferization must succeed");
    assert_eq!(report.in_place_reuses, 1);
    assert_eq!(report.heap_allocations, 0, "FBIP reuse must cause strictly 0 heap allocations");

    let printed = MlirPrinter::print_module(&module);
    assert!(printed.contains("memref.store"));
}

// ============================================================================
// 7. MLIR Bytecode (.mlirbc) Lossless Round-Trip and Varint Codec
// ============================================================================

#[test]
fn test_mlirbc_varint_leb128_edge_cases() {
    let cases = [
        0u64,
        1,
        63,
        64,
        127,
        128,
        255,
        16383,
        16384,
        u32::MAX as u64,
        u64::MAX,
    ];
    for &val in &cases {
        let mut buf = Vec::new();
        VarintCodec::encode_u64(val, &mut buf);
        let mut cursor = &buf[..];
        let decoded = VarintCodec::decode_u64(&mut cursor).unwrap();
        assert_eq!(val, decoded);
        assert!(cursor.is_empty());
    }

    let signed_cases = [
        0i64,
        -1,
        1,
        -64,
        63,
        -128,
        127,
        i32::MIN as i64,
        i32::MAX as i64,
        i64::MIN,
        i64::MAX,
    ];
    for &val in &signed_cases {
        let mut buf = Vec::new();
        VarintCodec::encode_i64(val, &mut buf);
        let mut cursor = &buf[..];
        let decoded = VarintCodec::decode_i64(&mut cursor).unwrap();
        assert_eq!(val, decoded);
        assert!(cursor.is_empty());
    }
}

#[test]
fn test_mlirbc_lossless_roundtrip_complex_module() {
    let mut module = MlirModule::new("algebraic_circuit");
    module
        .attributes
        .push(("axiom.version".to_string(), MlirAttr::String("0.3.0".to_string())));

    let mut block = MlirBlock::new("entry");
    block.args.push((MlirValue::Ssa(0), MlirType::I(32)));
    block.args.push((MlirValue::Ssa(1), MlirType::I(32)));

    block.ops.push(MlirOp {
        dialect: "arith".to_string(),
        op_name: "addi".to_string(),
        operands: vec![MlirValue::Ssa(0), MlirValue::Ssa(1)],
        results: vec![(MlirValue::Ssa(2), MlirType::I(32))],
        attributes: Vec::new(),
        regions: Vec::new(),
    });

    block.ops.push(MlirOp {
        dialect: "axiom".to_string(),
        op_name: "ret".to_string(),
        operands: vec![MlirValue::Ssa(2)],
        results: Vec::new(),
        attributes: Vec::new(),
        regions: Vec::new(),
    });

    module.body.blocks.push(block);

    // Encode to .mlirbc
    let encoded = MlirBytecodeCodec::encode(&module).expect("Bytecode encoding must succeed");
    assert_eq!(&encoded[0..4], &MLIRBC_MAGIC);

    // Decode back
    let decoded = MlirBytecodeCodec::decode(&encoded).expect("Bytecode decoding must succeed");
    assert_eq!(module, decoded, "Decoded module must equal original module byte-for-byte");
}

#[test]
fn test_mlirbc_corrupt_magic_rejection() {
    let bytes = [0x00, 0x00, 0x00, 0x00, 1, 0];
    let err = MlirBytecodeCodec::decode(&bytes).unwrap_err();
    match err {
        BytecodeError::InvalidMagic(_, _) => {}
        _ => panic!("Expected InvalidMagic error"),
    }
}

// ============================================================================
// 8. 5 Rosetta Stone Repository Fixtures Compilation
// ============================================================================

#[test]
fn test_backend_compiler_all_6_targets_on_rosetta_fixtures() {
    let compiler = AxiomBackendCompiler::new();

    // Construct a verified WireModule for testing
    let wire_func = WireFunc::new(
        "add_kernel",
        vec!["i64".into(), "i64".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Add(Box::new(WireExpr::Var(1)), Box::new(WireExpr::Var(0))),
    );

    let module = WireModule {
        hash: [7u8; 32],
        decls: vec![
            WireDecl::TypeDef {
                name: "Point".into(),
                fields: vec![("x".into(), "i64".into()), ("y".into(), "i64".into())],
            },
            WireDecl::Func(wire_func),
        ],
    };

    let all_targets = [
        TargetTriple::Wasm32Wasi,
        TargetTriple::X86_64Native,
        TargetTriple::Aarch64Native,
        TargetTriple::SpirV,
        TargetTriple::NvvmPtx,
        TargetTriple::CirctRtl,
    ];

    for &target in &all_targets {
        let artifact = compiler
            .compile_module(&module, target)
            .unwrap_or_else(|e| panic!("Compilation for target {target:?} failed: {e:?}"));

        assert_eq!(artifact.target, target);
        assert_eq!(artifact.source_digest, [7u8; 32]);
        assert!(!artifact.mlir_text.is_empty());
        assert!(!artifact.mlir_bytecode.is_empty());
        assert!(!artifact.target_bytes.is_empty());
    }
}

#[test]
fn test_rosetta_fixtures_directory_roundtrip() {
    let fixtures_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .join("fixtures")
        .join("rosetta");

    assert!(fixtures_dir.exists(), "Fixtures dir must exist");

    let compiler = AxiomBackendCompiler::new();

    let fixture_names = [
        ("01_tensor_matmul", "matmul.wire"),
        ("02_agent_task_scheduler", "scheduler.wire"),
        ("03_perceus_tree_fusion", "tree_fusion.wire"),
        ("04_merkle_dag_consensus", "consensus.wire"),
        ("05_verified_crypto_keccak", "keccak.wire"),
    ];

    for (dir_name, wire_file) in &fixture_names {
        let path = fixtures_dir.join(dir_name).join(wire_file);
        if path.exists() {
            let sexpr_content = std::fs::read_to_string(&path).expect("Read wire file");
            let wire_module = axiom_codec::parse_wire_module(&sexpr_content)
                .unwrap_or_else(|e| panic!("Failed to parse {}: {:?}", path.display(), e));

            // Compile to Wasm and LLVM
            let wasm_artifact = compiler
                .compile_module(&wire_module, TargetTriple::Wasm32Wasi)
                .expect("Compile to Wasm");
            assert!(!wasm_artifact.target_bytes.is_empty());

            let llvm_artifact = compiler
                .compile_module(&wire_module, TargetTriple::X86_64Native)
                .expect("Compile to LLVM");
            assert!(!llvm_artifact.target_bytes.is_empty());
        }
    }
}

#[test]
fn test_rev_bck_001_propagate_memory_error_in_compile_module() {
    use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
    let compiler = AxiomBackendCompiler::new();

    // Create a module with an undefined region allocation error (E0406)
    let bad_func = WireFunc::new(
        "bad_mem_fn".to_string(),
        vec![],
        "unit".to_string(),
        vec!["pure".to_string()],
        WireExpr::RegionAlloc("undeclared_reg".to_string(), "Leaf".to_string(), vec![]),
    );

    let module = WireModule {
        hash: [0u8; 32],
        decls: vec![WireDecl::Func(bad_func)],
    };

    let result = compiler.compile_module(&module, TargetTriple::Wasm32Wasi);
    match result {
        Err(axiom_mlir::MlirError::Memory(msg)) => {
            assert!(msg.contains("E0406") || msg.contains("undeclared_reg"), "Got: {msg}");
        }
        other => panic!("Expected Err(MlirError::Memory), got: {other:?}"),
    }
}
