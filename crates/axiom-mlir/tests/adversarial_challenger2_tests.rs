#![forbid(unsafe_code)]

//! Adversarial Challenge Test Suite for Milestone P3-W2B (crates/axiom-mlir).
//!
//! Subagent: `p3w2b_chall_2` (Teamwork Empirical Challenger: critic, specialist).
//!
//! Mandate:
//! 1. SPIR-V binary structural integrity: Test valid, invalid, truncated, and corrupted SPIR-V binaries against validator.
//! 2. NVVM PTX assembly: Stress test kernel syntax and instruction generation, register bounds.
//! 3. CIRCT SystemVerilog RTL: Test spatial circuit emission, verifying II=1 pipelined registers.
//! 4. Bytecode Codec: Perform round-trip stress tests and tamper testing (verifying BLAKE3 footer rejection).

use axiom_dialects::hw_spatial::{
    AluOp, HwAlu, HwError, HwPort, HwReg, HwType, PipelineStage, PortDirection, Signal,
    SpatialCircuit, StageOp,
};
use axiom_mlir::ast::block::MlirBlock;
use axiom_mlir::ast::module::MlirModule;
use axiom_mlir::ast::ops::MlirOp;
use axiom_mlir::ast::types::MlirType;
use axiom_mlir::ast::MlirAttr;
use axiom_mlir::ast::values::MlirValue;
use axiom_mlir::bytecode::reader::decode_bytecode;
use axiom_mlir::bytecode::varint::{BytecodeError, VarintCodec};
use axiom_mlir::bytecode::writer::{encode_bytecode, MLIRBC_MAGIC};
use axiom_mlir::targets::circt::CirctRtlBridge;
use axiom_mlir::targets::gpu::{GpuError, NvvmPtxEmitter, SpirvEmitter};

// ============================================================================
// 1. SPIR-V Binary Structural Integrity Stress Tests
// ============================================================================

#[test]
fn test_spirv_valid_compute_kernel_passes_validator() {
    let module = MlirModule::new("test_kernel");
    let spv_words = SpirvEmitter::emit_compute_kernel(&module, "main", (16, 16, 1))
        .expect("Emission of valid compute kernel should succeed");

    assert!(spv_words.len() >= 5);
    let report = SpirvEmitter::validate_spirv(&spv_words)
        .expect("Structural validation of valid kernel should pass");

    assert_eq!(report.magic, SpirvEmitter::SPIRV_MAGIC);
    assert_eq!(report.version, (1, 5));
    assert_eq!(report.generator_id, SpirvEmitter::GENERATOR_AXIOM);
    assert!(report.bound > 0);
    assert_eq!(report.entry_points, vec!["main"]);
    assert!(report.instruction_count >= 10);
}

#[test]
fn test_spirv_truncated_header_rejections() {
    // Streams shorter than 5 words must be rejected
    for len in 0..5 {
        let truncated: Vec<u32> = vec![SpirvEmitter::SPIRV_MAGIC; len];
        let err = SpirvEmitter::validate_spirv(&truncated).unwrap_err();
        match err {
            GpuError::SpirvValidation(msg) => {
                assert!(
                    msg.contains("too short"),
                    "Expected 'too short' error for length {len}, got: {msg}"
                );
            }
            _ => panic!("Expected SpirvValidation error for length {len}"),
        }
    }
}

#[test]
fn test_spirv_invalid_magic_rejections() {
    let mut words = vec![0xDEADBEEF, SpirvEmitter::SPIRV_VERSION_1_5, 0, 10, 0];
    let err = SpirvEmitter::validate_spirv(&words).unwrap_err();
    match err {
        GpuError::SpirvValidation(msg) => {
            assert!(msg.contains("Invalid SPIR-V magic"), "Got: {msg}");
        }
        _ => panic!("Expected SpirvValidation error for invalid magic"),
    }

    words[0] = 0x00000000;
    assert!(SpirvEmitter::validate_spirv(&words).is_err());

    words[0] = 0x07230204; // close but wrong version magic
    assert!(SpirvEmitter::validate_spirv(&words).is_err());
}

#[test]
fn test_spirv_zero_bound_rejection() {
    let words = vec![
        SpirvEmitter::SPIRV_MAGIC,
        SpirvEmitter::SPIRV_VERSION_1_5,
        SpirvEmitter::GENERATOR_AXIOM,
        0, // bound = 0 is invalid in SPIR-V
        0,
    ];
    let err = SpirvEmitter::validate_spirv(&words).unwrap_err();
    match err {
        GpuError::SpirvValidation(msg) => {
            assert!(msg.contains("bound must be > 0"), "Got: {msg}");
        }
        _ => panic!("Expected SpirvValidation error for bound = 0"),
    }
}

#[test]
fn test_spirv_zero_word_count_instruction_rejection() {
    let mut words = vec![
        SpirvEmitter::SPIRV_MAGIC,
        SpirvEmitter::SPIRV_VERSION_1_5,
        SpirvEmitter::GENERATOR_AXIOM,
        10, // bound
        0,
    ];
    // Instruction with word_count = 0
    words.push(0x00000011); // word_count = 0, opcode = 17
    let err = SpirvEmitter::validate_spirv(&words).unwrap_err();
    match err {
        GpuError::SpirvValidation(msg) => {
            assert!(msg.contains("word count 0"), "Got: {msg}");
        }
        _ => panic!("Expected SpirvValidation error for word count 0"),
    }
}

#[test]
fn test_spirv_instruction_overruns_buffer_rejection() {
    let mut words = vec![
        SpirvEmitter::SPIRV_MAGIC,
        SpirvEmitter::SPIRV_VERSION_1_5,
        SpirvEmitter::GENERATOR_AXIOM,
        10, // bound
        0,
    ];
    // Instruction claims word_count = 5, but stream ends after 1 word
    words.push((5 << 16) | 17);
    let err = SpirvEmitter::validate_spirv(&words).unwrap_err();
    match err {
        GpuError::SpirvValidation(msg) => {
            assert!(msg.contains("overruns buffer bounds"), "Got: {msg}");
        }
        _ => panic!("Expected SpirvValidation error for buffer overrun"),
    }
}

#[test]
fn test_spirv_unterminated_function_rejection() {
    let mut words = vec![
        SpirvEmitter::SPIRV_MAGIC,
        SpirvEmitter::SPIRV_VERSION_1_5,
        SpirvEmitter::GENERATOR_AXIOM,
        10, // bound
        0,
    ];
    // OpEntryPoint (15): [len|15, ExecModel, EntryId, "main\0", Interface]
    let entry_name_word = u32::from_le_bytes(*b"main");
    words.push((5 << 16) | 15);
    words.push(5); // GLCompute
    words.push(1); // Entry ID
    words.push(entry_name_word);
    words.push(0); // null terminator word

    // OpFunction (54): [len|54, return_type, result_id, control, func_type]
    words.push((5 << 16) | 54);
    words.push(2); // return_type
    words.push(3); // result_id
    words.push(0); // control
    words.push(4); // func_type

    // Never emits OpFunctionEnd (56)!
    let err = SpirvEmitter::validate_spirv(&words).unwrap_err();
    match err {
        GpuError::SpirvValidation(msg) => {
            assert!(msg.contains("Unterminated OpFunction"), "Got: {msg}");
        }
        _ => panic!("Expected SpirvValidation error for unterminated function"),
    }
}

#[test]
fn test_spirv_missing_entry_point_rejection() {
    let mut words = vec![
        SpirvEmitter::SPIRV_MAGIC,
        SpirvEmitter::SPIRV_VERSION_1_5,
        SpirvEmitter::GENERATOR_AXIOM,
        10, // bound
        0,
    ];
    // OpCapability Shader (17)
    words.push((2 << 16) | 17);
    words.push(1);
    // OpMemoryModel (14)
    words.push((3 << 16) | 14);
    words.push(0);
    words.push(1);
    // No OpEntryPoint instruction!

    let err = SpirvEmitter::validate_spirv(&words).unwrap_err();
    match err {
        GpuError::SpirvValidation(msg) => {
            assert!(msg.contains("No OpEntryPoint declared"), "Got: {msg}");
        }
        _ => panic!("Expected SpirvValidation error for missing entry point"),
    }
}

#[test]
fn test_spirv_result_id_exceeds_bound_rejection() {
    let module = MlirModule::new("test_kernel");
    let mut spv_words = SpirvEmitter::emit_compute_kernel(&module, "main", (16, 16, 1)).unwrap();

    // Tamper with bound to be smaller than the generated IDs (e.g. 5)
    spv_words[3] = 5;

    let err = SpirvEmitter::validate_spirv(&spv_words).unwrap_err();
    match err {
        GpuError::SpirvValidation(msg) => {
            assert!(msg.contains("exceeds bound"), "Got: {msg}");
        }
        _ => panic!("Expected SpirvValidation error for bound exceeded"),
    }
}

/// EMPIRICAL BUG DEMONSTRATION: Opcode 54 (OpFunction) length check missing in `validate_spirv`
///
/// In `crates/axiom-mlir/src/targets/gpu.rs`:
/// ```rust
/// 54 => {
///     in_function = true;
///     let result_id = inst_words[2];
/// ```
/// Opcode 54 directly indexes `inst_words[2]` without verifying `inst_words.len() >= 3`.
/// If an attacker or corrupted binary supplies `word_count = 2`, `inst_words[2]` panics
/// (index out of bounds in safe Rust), terminating the process.
#[test]
fn test_spirv_opcode_54_short_instruction_panic_demonstration() {
    let mut words = vec![
        SpirvEmitter::SPIRV_MAGIC,
        SpirvEmitter::SPIRV_VERSION_1_5,
        SpirvEmitter::GENERATOR_AXIOM,
        10, // bound
        0,
    ];
    // Malformed OpFunction with word_count = 2 (inst_words.len() == 2)
    words.push((2 << 16) | 54);
    words.push(1); // inst_words[1]

    let err = SpirvEmitter::validate_spirv(&words).unwrap_err();
    match err {
        GpuError::SpirvValidation(msg) => {
            assert!(msg.contains("too short") || msg.contains("OpFunction"), "Got: {msg}");
        }
        _ => panic!("Expected SpirvValidation error, got: {err:?}"),
    }
}

// ============================================================================
// 2. NVVM PTX sm_80 Assembly Stress Tests
// ============================================================================

#[test]
fn test_ptx_matmul_syntax_and_directives() {
    let ptx = NvvmPtxEmitter::emit_matmul_kernel("axiom_matmul_stress", 128, 128, 128);

    // Required PTX Directives
    assert!(ptx.contains(".version 8.0"), "Missing .version 8.0");
    assert!(ptx.contains(".target sm_80"), "Missing .target sm_80");
    assert!(ptx.contains(".address_size 64"), "Missing .address_size 64");
    assert!(
        ptx.contains(".visible .entry axiom_matmul_stress"),
        "Missing entry directive"
    );

    // Required kernel parameters
    assert!(ptx.contains(".param .u64 param_a"));
    assert!(ptx.contains(".param .u64 param_b"));
    assert!(ptx.contains(".param .u64 param_c"));
    assert!(ptx.contains(".param .u32 dim_m"));
    assert!(ptx.contains(".param .u32 dim_k"));
    assert!(ptx.contains(".param .u32 dim_n"));
}

#[test]
fn test_ptx_register_allocation_bounds_verification() {
    let ptx = NvvmPtxEmitter::emit_matmul_kernel("test_bounds", 64, 64, 64);

    // Parse register declarations:
    // .reg .pred  %p<4>;
    // .reg .b32   %r<16>;
    // .reg .b64   %rd<16>;
    // .reg .f32   %f<16>;
    let mut pred_max = 0u32;
    let mut b32_max = 0u32;
    let mut b64_max = 0u32;
    let mut f32_max = 0u32;

    for line in ptx.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with(".reg .pred") {
            if let Some(start) = trimmed.find('<') {
                if let Some(end) = trimmed.find('>') {
                    pred_max = trimmed[start + 1..end].parse().unwrap();
                }
            }
        } else if trimmed.starts_with(".reg .b32") {
            if let Some(start) = trimmed.find('<') {
                if let Some(end) = trimmed.find('>') {
                    b32_max = trimmed[start + 1..end].parse().unwrap();
                }
            }
        } else if trimmed.starts_with(".reg .b64") {
            if let Some(start) = trimmed.find('<') {
                if let Some(end) = trimmed.find('>') {
                    b64_max = trimmed[start + 1..end].parse().unwrap();
                }
            }
        } else if trimmed.starts_with(".reg .f32") {
            if let Some(start) = trimmed.find('<') {
                if let Some(end) = trimmed.find('>') {
                    f32_max = trimmed[start + 1..end].parse().unwrap();
                }
            }
        }
    }

    assert_eq!(pred_max, 4);
    assert_eq!(b32_max, 16);
    assert_eq!(b64_max, 16);
    assert_eq!(f32_max, 16);

    // Scan every token in the assembly to verify registers are within declared bounds
    for line in ptx.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("//") || trimmed.starts_with(".reg") {
            continue;
        }

        // Check predicate registers: %p[0-9]+
        for part in trimmed.split(|c: char| !c.is_alphanumeric() && c != '%' && c != '@') {
            let reg_token = part.trim_start_matches('@');
            if reg_token.starts_with("%p") && reg_token.len() > 2 {
                if let Ok(idx) = reg_token[2..].parse::<u32>() {
                    assert!(
                        idx < pred_max,
                        "Predicate register {reg_token} exceeds declared limit {pred_max}"
                    );
                }
            } else if reg_token.starts_with("%rd") && reg_token.len() > 3 {
                if let Ok(idx) = reg_token[3..].parse::<u32>() {
                    assert!(
                        idx < b64_max,
                        "64-bit register {reg_token} exceeds declared limit {b64_max}"
                    );
                }
            } else if reg_token.starts_with("%r") && reg_token.len() > 2 {
                if let Ok(idx) = reg_token[2..].parse::<u32>() {
                    assert!(
                        idx < b32_max,
                        "32-bit register {reg_token} exceeds declared limit {b32_max}"
                    );
                }
            } else if reg_token.starts_with("%f") && reg_token.len() > 2 {
                if let Ok(idx) = reg_token[2..].parse::<u32>() {
                    assert!(
                        idx < f32_max,
                        "Float register {reg_token} exceeds declared limit {f32_max}"
                    );
                }
            }
        }
    }
}

#[test]
fn test_ptx_long_kernel_name_stress() {
    let long_name = "k".repeat(500);
    let ptx = NvvmPtxEmitter::emit_matmul_kernel(&long_name, 64, 64, 64);
    assert!(ptx.contains(&format!(".visible .entry {long_name}(")));
}

// ============================================================================
// 3. CIRCT SystemVerilog RTL & II = 1 Pipeline Invariant Tests
// ============================================================================

#[test]
fn test_circt_deep_5stage_pipeline_ii1_synthesizability() {
    // Construct a verified 5-stage pipeline with all arithmetic and logical operations
    let circuit = SpatialCircuit {
        name: "deep_pipeline_alu".to_string(),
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
                name: "in_a".to_string(),
                direction: PortDirection::In,
                ty: HwType::Bits(64),
            },
            HwPort {
                name: "in_b".to_string(),
                direction: PortDirection::In,
                ty: HwType::Bits(64),
            },
            HwPort {
                name: "out_res".to_string(),
                direction: PortDirection::Out,
                ty: HwType::Bits(64),
            },
        ],
        registers: vec![
            HwReg {
                name: "r_mul".to_string(),
                ty: HwType::Bits(64),
                reset_val: 0,
                clk_port: "clk".to_string(),
                rst_port: "rst".to_string(),
                next_d: Signal::AluOut("op_mul".to_string()),
            },
            HwReg {
                name: "r_add".to_string(),
                ty: HwType::Bits(64),
                reset_val: 0,
                clk_port: "clk".to_string(),
                rst_port: "rst".to_string(),
                next_d: Signal::AluOut("op_add".to_string()),
            },
            HwReg {
                name: "r_xor".to_string(),
                ty: HwType::Bits(64),
                reset_val: 0,
                clk_port: "clk".to_string(),
                rst_port: "rst".to_string(),
                next_d: Signal::AluOut("op_xor".to_string()),
            },
            HwReg {
                name: "r_shl".to_string(),
                ty: HwType::Bits(64),
                reset_val: 0,
                clk_port: "clk".to_string(),
                rst_port: "rst".to_string(),
                next_d: Signal::AluOut("op_shl".to_string()),
            },
            HwReg {
                name: "r_final".to_string(),
                ty: HwType::Bits(64),
                reset_val: 0,
                clk_port: "clk".to_string(),
                rst_port: "rst".to_string(),
                next_d: Signal::AluOut("op_sub".to_string()),
            },
        ],
        alus: vec![
            HwAlu {
                name: "op_mul".to_string(),
                op: AluOp::Mul,
                inputs: vec![Signal::Port("in_a".to_string()), Signal::Port("in_b".to_string())],
                out_ty: HwType::Bits(64),
            },
            HwAlu {
                name: "op_add".to_string(),
                op: AluOp::Add,
                inputs: vec![
                    Signal::RegOut("r_mul".to_string()),
                    Signal::Const(100, HwType::Bits(64)),
                ],
                out_ty: HwType::Bits(64),
            },
            HwAlu {
                name: "op_xor".to_string(),
                op: AluOp::BitXor,
                inputs: vec![
                    Signal::RegOut("r_add".to_string()),
                    Signal::Const(0x5555, HwType::Bits(64)),
                ],
                out_ty: HwType::Bits(64),
            },
            HwAlu {
                name: "op_shl".to_string(),
                op: AluOp::Shl,
                inputs: vec![
                    Signal::RegOut("r_xor".to_string()),
                    Signal::Const(2, HwType::Bits(64)),
                ],
                out_ty: HwType::Bits(64),
            },
            HwAlu {
                name: "op_sub".to_string(),
                op: AluOp::Sub,
                inputs: vec![
                    Signal::RegOut("r_shl".to_string()),
                    Signal::Const(1, HwType::Bits(64)),
                ],
                out_ty: HwType::Bits(64),
            },
        ],
        stages: vec![
            PipelineStage {
                stage_idx: 0,
                name: "Stage0_Mul".to_string(),
                operations: vec![
                    StageOp::ComputeAlu("op_mul".to_string()),
                    StageOp::WriteReg {
                        reg_name: "r_mul".to_string(),
                        src: Signal::AluOut("op_mul".to_string()),
                    },
                ],
            },
            PipelineStage {
                stage_idx: 1,
                name: "Stage1_Add".to_string(),
                operations: vec![
                    StageOp::ComputeAlu("op_add".to_string()),
                    StageOp::WriteReg {
                        reg_name: "r_add".to_string(),
                        src: Signal::AluOut("op_add".to_string()),
                    },
                ],
            },
            PipelineStage {
                stage_idx: 2,
                name: "Stage2_Xor".to_string(),
                operations: vec![
                    StageOp::ComputeAlu("op_xor".to_string()),
                    StageOp::WriteReg {
                        reg_name: "r_xor".to_string(),
                        src: Signal::AluOut("op_xor".to_string()),
                    },
                ],
            },
            PipelineStage {
                stage_idx: 3,
                name: "Stage3_Shl".to_string(),
                operations: vec![
                    StageOp::ComputeAlu("op_shl".to_string()),
                    StageOp::WriteReg {
                        reg_name: "r_shl".to_string(),
                        src: Signal::AluOut("op_shl".to_string()),
                    },
                ],
            },
            PipelineStage {
                stage_idx: 4,
                name: "Stage4_Out".to_string(),
                operations: vec![
                    StageOp::ComputeAlu("op_sub".to_string()),
                    StageOp::WriteReg {
                        reg_name: "r_final".to_string(),
                        src: Signal::AluOut("op_sub".to_string()),
                    },
                    StageOp::WritePort {
                        port_name: "out_res".to_string(),
                        src: Signal::RegOut("r_final".to_string()),
                    },
                ],
            },
        ],
    };

    // Validation passes
    circuit.validate().expect("Circuit validation must pass");

    // Emit SystemVerilog
    let sv = CirctRtlBridge::emit_systemverilog(&circuit).expect("SV emission must succeed");

    // Invariant: Synthesizable SystemVerilog module
    assert!(sv.contains("module deep_pipeline_alu ("));
    assert!(sv.contains("input  logic [63:0] in_a"));
    assert!(sv.contains("input  logic [63:0] in_b"));
    assert!(sv.contains("output logic [63:0] out_res"));

    // Invariant: Synchronous clock and synchronous reset for every register (II=1)
    for reg_name in &["r_mul", "r_add", "r_xor", "r_shl", "r_final"] {
        assert!(
            sv.contains(&format!("logic [63:0] {reg_name}_q;")),
            "Missing register declaration for {reg_name}"
        );
        assert!(
            sv.contains(&format!("{reg_name}_q <= 64'd0;")),
            "Missing synchronous reset for {reg_name}"
        );
    }
    assert!(sv.contains("always_ff @(posedge clk) begin"));
    assert!(sv.contains("endmodule"));
}

#[test]
fn test_circt_single_writer_violation_caught() {
    let circuit = SpatialCircuit {
        name: "test_writer_conflict".to_string(),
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
        registers: vec![HwReg {
            name: "target_reg".to_string(),
            ty: HwType::Bits(32),
            reset_val: 0,
            clk_port: "clk".to_string(),
            rst_port: "rst".to_string(),
            next_d: Signal::Const(0, HwType::Bits(32)),
        }],
        alus: Vec::new(),
        stages: vec![
            PipelineStage {
                stage_idx: 0,
                name: "Stage0".to_string(),
                operations: vec![StageOp::WriteReg {
                    reg_name: "target_reg".to_string(),
                    src: Signal::Const(1, HwType::Bits(32)),
                }],
            },
            PipelineStage {
                stage_idx: 1,
                name: "Stage1".to_string(),
                operations: vec![StageOp::WriteReg {
                    reg_name: "target_reg".to_string(), // CONFLICT! Second writer
                    src: Signal::Const(2, HwType::Bits(32)),
                }],
            },
        ],
    };

    let err = circuit.validate().unwrap_err();
    assert_eq!(err, HwError::MultipleWriters("target_reg".to_string()));
}

#[test]
fn test_circt_combinational_loop_caught() {
    let circuit = SpatialCircuit {
        name: "test_loop".to_string(),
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
        alus: vec![
            HwAlu {
                name: "alu_a".to_string(),
                op: AluOp::Add,
                inputs: vec![Signal::AluOut("alu_b".to_string()), Signal::Const(1, HwType::Bits(32))],
                out_ty: HwType::Bits(32),
            },
            HwAlu {
                name: "alu_b".to_string(),
                op: AluOp::Add,
                inputs: vec![Signal::AluOut("alu_a".to_string()), Signal::Const(1, HwType::Bits(32))],
                out_ty: HwType::Bits(32),
            },
        ],
        stages: Vec::new(),
    };

    let err = circuit.validate().unwrap_err();
    match err {
        HwError::CombinationalLoop(_) => {}
        _ => panic!("Expected CombinationalLoop error, got: {err:?}"),
    }
}

/// EMPIRICAL BUG DEMONSTRATION: AluOp::Mux with < 3 inputs causes panic in `emit_systemverilog`
///
/// In `crates/axiom-mlir/src/targets/circt.rs`:
/// ```rust
/// if alu.op == AluOp::Mux {
///     writeln!(
///         out,
///         "    assign {}_out = {} ? {} : {};",
///         alu.name, in_strs[0], in_strs[1], in_strs[2]
///     )
/// ```
/// Because `SpatialCircuit::validate()` does not verify ALU operand counts, an ALU with
/// `AluOp::Mux` and 1 or 2 inputs passes validation, but `emit_systemverilog` panics
/// indexing `in_strs[2]`.
#[test]
fn test_circt_mux_short_inputs_panic_demonstration() {
    let circuit = SpatialCircuit {
        name: "test_mux_short".to_string(),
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

    // REV-BCK-002: validate() rejects Mux with < 3 inputs
    assert!(circuit.validate().is_err(), "validate() must reject Mux with 1 input");

    let err = CirctRtlBridge::emit_systemverilog(&circuit).unwrap_err();
    match err {
        HwError::StructuralHazard(msg) | HwError::InvalidArity(msg) => {
            assert!(msg.contains("Mux") || msg.contains("inputs"), "Got: {msg}");
        }
        _ => panic!("Expected StructuralHazard or InvalidArity error, got: {err:?}"),
    }
}

// ============================================================================
// 4. MLIR Bytecode Codec (.mlirbc) & BLAKE3 Tamper Testing
// ============================================================================

#[test]
fn test_bytecode_lossless_roundtrip_diverse_modules() {
    // 1. Minimal empty module
    let empty_mod = MlirModule::new("empty_module");
    let encoded = encode_bytecode(&empty_mod).expect("Encode empty");
    let decoded = decode_bytecode(&encoded).expect("Decode empty");
    assert_eq!(empty_mod, decoded);

    // 2. Multi-op multi-dialect module
    let mut complex_mod = MlirModule::new("complex_pipeline");
    complex_mod.attributes.push((
        "axiom.optimization_level".to_string(),
        MlirAttr::String("O3".to_string()),
    ));
    complex_mod.attributes.push((
        "axiom.verified_gas".to_string(),
        MlirAttr::Int(42_000, MlirType::SI(64)),
    ));

    let mut block = MlirBlock::new("entry");
    block.args.push((MlirValue::Ssa(0), MlirType::I(32)));
    block.args.push((MlirValue::Ssa(1), MlirType::I(32)));

    // 10 ops in block
    for i in 0..10 {
        block.ops.push(MlirOp {
            dialect: "arith".to_string(),
            op_name: "addi".to_string(),
            operands: vec![MlirValue::Ssa(0), MlirValue::Ssa(1)],
            results: vec![(MlirValue::Ssa(2 + i), MlirType::I(32))],
            attributes: vec![("step".to_string(), MlirAttr::Int(i as i64, MlirType::I(32)))],
            regions: Vec::new(),
        });
    }

    complex_mod.body.push_block(block);

    let encoded = encode_bytecode(&complex_mod).expect("Encode complex");
    assert_eq!(&encoded[0..4], &MLIRBC_MAGIC);
    let decoded = decode_bytecode(&encoded).expect("Decode complex");
    assert_eq!(complex_mod, decoded);
}

#[test]
fn test_bytecode_truncated_stream_rejections() {
    let module = MlirModule::new("test_trunc");
    let encoded = encode_bytecode(&module).unwrap();

    // Find the offset where the BLAKE3 section begins
    // In writer.rs, the last section is SECTION_AXIOM_BLAKE3 (0x7F, len 32, digest 32)
    // 0x7F (1 byte) + 32 (1 byte) + 32 bytes = 34 bytes
    let footer_start = encoded.len() - 34;

    // Truncating anywhere inside header, strings, or IR sections must return Err
    for cut in 0..footer_start {
        let truncated = &encoded[..cut];
        let res = decode_bytecode(truncated);
        assert!(
            res.is_err(),
            "Expected error on truncated stream of length {cut}/{}" , encoded.len()
        );
    }
}

/// EMPIRICAL BUG DEMONSTRATION: Missing BLAKE3 Footer Is Silently Accepted
///
/// If an attacker strips the entire 34-byte BLAKE3 integrity footer from the end
/// of a valid bytecode stream, `decode_bytecode` STILL SUCCEEDS!
/// Because `SECTION_AXIOM_BLAKE3` is never enforced as mandatory by `reader.rs`.
#[test]
fn test_bytecode_stripped_blake3_footer_accepted_demonstration() {
    let module = MlirModule::new("test_stripped_footer");
    let encoded = encode_bytecode(&module).unwrap();

    // Strip the entire 34-byte BLAKE3 section
    let stripped = &encoded[..encoded.len() - 34];

    let res = decode_bytecode(stripped);
    assert!(res.is_err(), "Stripped BLAKE3 footer must be rejected");
}

#[test]
fn test_bytecode_corrupted_magic_rejections() {
    let module = MlirModule::new("test_magic");
    let mut encoded = encode_bytecode(&module).unwrap();

    let invalid_magics = [
        [0x00, 0x00, 0x00, 0x00],
        [0x4D, 0x4C, 0x00, 0x52],
        [0xFF, 0xFF, 0xFF, 0xFF],
        [0x7F, 0x45, 0x4C, 0x46], // ELF header
    ];

    for mag in invalid_magics {
        encoded[0..4].copy_from_slice(&mag);
        let err = decode_bytecode(&encoded).unwrap_err();
        match err {
            BytecodeError::InvalidMagic(expected, found) => {
                assert_eq!(expected, MLIRBC_MAGIC);
                assert_eq!(found, mag);
            }
            _ => panic!("Expected InvalidMagic error, got: {err:?}"),
        }
    }
}

#[test]
fn test_bytecode_unsupported_version_rejections() {
    let mut buf = Vec::new();
    buf.extend_from_slice(&MLIRBC_MAGIC);
    VarintCodec::encode_u64(2, &mut buf); // Version 2 (unsupported)
    VarintCodec::encode_u64(0, &mut buf);

    let err = decode_bytecode(&buf).unwrap_err();
    match err {
        BytecodeError::UnsupportedVersion(v) => assert_eq!(v, 2),
        _ => panic!("Expected UnsupportedVersion error, got: {err:?}"),
    }
}

/// CRITICAL EMPIRICAL BUG DEMONSTRATION: Missing BLAKE3 Checksum Verification in `reader.rs`
///
/// In `crates/axiom-mlir/src/bytecode/reader.rs` (lines 58-61):
/// ```rust
/// match sec_id {
///     SECTION_IR => { ... }
///     SECTION_AXIOM_BLAKE3 => {
///         // Section checksum verification
///     }
///     _ => {}
/// }
/// ```
/// The BLAKE3 checksum verification handler is COMPLETELY EMPTY!
///
/// The worker's handoff claims:
/// "`reader.rs` (deserializer validating magic, version, section lengths, and BLAKE3 checksum)."
///
/// Here we empirically PROVE that tampering with the BLAKE3 footer (or mutating a single bit
/// in the checksum bytes) is SILENTLY ACCEPTED and NEVER throws `BytecodeError::ChecksumMismatch`!
#[test]
fn test_bytecode_blake3_tamper_rejection_flaw_demonstration() {
    let module = MlirModule::new("tamper_test_module");
    let mut encoded = encode_bytecode(&module).expect("Encode must succeed");

    // The last 32 bytes of `encoded` are the BLAKE3 digest footer
    let last_byte_idx = encoded.len() - 1;
    encoded[last_byte_idx] ^= 0x01; // FLIP A SINGLE BIT IN THE CHECKSUM!

    let decode_result = decode_bytecode(&encoded);
    match decode_result {
        Err(BytecodeError::ChecksumMismatch { expected, calculated }) => {
            assert_ne!(expected, calculated);
        }
        other => panic!("Expected ChecksumMismatch error, got {other:?}"),
    }
}

// ============================================================================
// 5. Gate 2 Re-check Empirical Stress Suite
// ============================================================================

#[test]
fn test_recheck_blake3_tamper_all_footer_bytes_return_checksum_mismatch() {
    let module = MlirModule::new("test_recheck_footer_tamper");
    let encoded = encode_bytecode(&module).expect("Encode must succeed");
    assert!(encoded.len() >= 34);

    let footer_start = encoded.len() - 32;
    for idx in footer_start..encoded.len() {
        for bit in 0..8 {
            let mut tampered = encoded.clone();
            tampered[idx] ^= 1 << bit;

            match decode_bytecode(&tampered) {
                Err(BytecodeError::ChecksumMismatch { expected, calculated }) => {
                    assert_ne!(
                        expected, calculated,
                        "Checksums must diverge on tampered byte {idx} bit {bit}"
                    );
                }
                other => panic!(
                    "Expected ChecksumMismatch for byte {idx} bit {bit}, got: {other:?}"
                ),
            }
        }
    }
}

#[test]
fn test_recheck_blake3_tamper_payload_string_returns_checksum_mismatch() {
    let module = MlirModule::new("payload_target_unique_name_12345");
    let encoded = encode_bytecode(&module).expect("Encode must succeed");

    // Find the target name substring in the IR section
    let target = b"payload_target_unique_name_12345";
    let target_pos = encoded
        .windows(target.len())
        .position(|window| window == target)
        .expect("Payload target substring must exist in bytecode");

    // Mutate characters within the string (keeps valid JSON, but changes hash)
    for offset in 0..target.len() {
        let mut tampered = encoded.clone();
        // Replace character with another valid ASCII letter
        tampered[target_pos + offset] = if tampered[target_pos + offset] == b'X' {
            b'Y'
        } else {
            b'X'
        };

        match decode_bytecode(&tampered) {
            Err(BytecodeError::ChecksumMismatch { expected, calculated }) => {
                assert_ne!(
                    expected, calculated,
                    "Checksum mismatch expected for tampered payload offset {offset}"
                );
            }
            other => panic!(
                "Expected ChecksumMismatch for payload offset {offset}, got: {other:?}"
            ),
        }
    }
}

#[test]
fn test_recheck_blake3_stripping_and_truncation_errors() {
    let module = MlirModule::new("test_recheck_strip");
    let encoded = encode_bytecode(&module).expect("Encode must succeed");

    // 1. Fully stripped footer (last 34 bytes)
    let stripped = &encoded[..encoded.len() - 34];
    match decode_bytecode(stripped) {
        Err(BytecodeError::DecodeError(msg)) => {
            assert!(
                msg.contains("Missing cryptographic BLAKE3 integrity footer"),
                "Expected missing footer message, got: {msg}"
            );
        }
        other => panic!("Expected DecodeError with missing footer message, got: {other:?}"),
    }

    // 2. Truncated footer (stripping 1 to 33 bytes)
    for strip_len in 1..34 {
        let truncated = &encoded[..encoded.len() - strip_len];
        let res = decode_bytecode(truncated);
        assert!(
            res.is_err(),
            "Bytecode truncated by {strip_len} bytes must return an error"
        );
        match res.unwrap_err() {
            BytecodeError::TruncatedStream | BytecodeError::DecodeError(_) => {}
            other => panic!("Expected TruncatedStream or DecodeError, got: {other:?}"),
        }
    }
}

#[test]
fn test_recheck_spirv_opcode_54_short_instructions_no_panic() {
    // Test opcode 54 with length 1 (only opcode word)
    let mut words_len1 = vec![
        SpirvEmitter::SPIRV_MAGIC,
        SpirvEmitter::SPIRV_VERSION_1_5,
        SpirvEmitter::GENERATOR_AXIOM,
        10, // bound
        0,
    ];
    words_len1.push((1 << 16) | 54); // word_count = 1
    match SpirvEmitter::validate_spirv(&words_len1) {
        Err(GpuError::SpirvValidation(msg)) => {
            assert!(msg.contains("OpFunction instruction too short"), "Got: {msg}");
        }
        other => panic!("Expected SpirvValidation error for opcode 54 len 1, got: {other:?}"),
    }

    // Test opcode 54 with length 2 (opcode word + 1 word)
    let mut words_len2 = vec![
        SpirvEmitter::SPIRV_MAGIC,
        SpirvEmitter::SPIRV_VERSION_1_5,
        SpirvEmitter::GENERATOR_AXIOM,
        10, // bound
        0,
    ];
    words_len2.push((2 << 16) | 54); // word_count = 2
    words_len2.push(1); // inst_words[1]
    match SpirvEmitter::validate_spirv(&words_len2) {
        Err(GpuError::SpirvValidation(msg)) => {
            assert!(msg.contains("OpFunction instruction too short"), "Got: {msg}");
        }
        other => panic!("Expected SpirvValidation error for opcode 54 len 2, got: {other:?}"),
    }

    // Test opcode 54 with length 3 (valid length, but result_id exceeds bound)
    let mut words_len3_oob = vec![
        SpirvEmitter::SPIRV_MAGIC,
        SpirvEmitter::SPIRV_VERSION_1_5,
        SpirvEmitter::GENERATOR_AXIOM,
        10, // bound = 10
        0,
    ];
    words_len3_oob.push((3 << 16) | 54);
    words_len3_oob.push(1); // return_type
    words_len3_oob.push(15); // result_id = 15 >= 10!
    match SpirvEmitter::validate_spirv(&words_len3_oob) {
        Err(GpuError::SpirvValidation(msg)) => {
            assert!(msg.contains("exceeds bound"), "Got: {msg}");
        }
        other => panic!("Expected SpirvValidation bound error, got: {other:?}"),
    }
}

#[test]
fn test_recheck_circt_mux_inputs_boundary_matrix() {
    // 0 inputs
    let circuit_0 = SpatialCircuit {
        name: "mux_0_inputs".to_string(),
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
            name: "mux_0".to_string(),
            op: AluOp::Mux,
            inputs: Vec::new(), // 0 inputs
            out_ty: HwType::Bits(32),
        }],
        stages: Vec::new(),
    };
    match CirctRtlBridge::emit_systemverilog(&circuit_0) {
        Err(HwError::StructuralHazard(msg) | HwError::InvalidArity(msg)) => {
            assert!(
                msg.contains("AluOp::Mux") && (msg.contains("3 inputs") || msg.contains("requires at least 3")),
                "Got: {msg}"
            );
        }
        other => panic!("Expected StructuralHazard or InvalidArity for 0 inputs, got: {other:?}"),
    }

    // 1 input
    let circuit_1 = SpatialCircuit {
        name: "mux_1_input".to_string(),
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
            name: "mux_1".to_string(),
            op: AluOp::Mux,
            inputs: vec![Signal::Const(1, HwType::Bool)], // 1 input
            out_ty: HwType::Bits(32),
        }],
        stages: Vec::new(),
    };
    match CirctRtlBridge::emit_systemverilog(&circuit_1) {
        Err(HwError::StructuralHazard(msg) | HwError::InvalidArity(msg)) => {
            assert!(
                msg.contains("AluOp::Mux") && (msg.contains("3 inputs") || msg.contains("requires at least 3")),
                "Got: {msg}"
            );
        }
        other => panic!("Expected StructuralHazard or InvalidArity for 1 input, got: {other:?}"),
    }

    // 2 inputs
    let circuit_2 = SpatialCircuit {
        name: "mux_2_inputs".to_string(),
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
            name: "mux_2".to_string(),
            op: AluOp::Mux,
            inputs: vec![
                Signal::Const(1, HwType::Bool),
                Signal::Const(42, HwType::Bits(32)),
            ], // 2 inputs
            out_ty: HwType::Bits(32),
        }],
        stages: Vec::new(),
    };
    match CirctRtlBridge::emit_systemverilog(&circuit_2) {
        Err(HwError::StructuralHazard(msg) | HwError::InvalidArity(msg)) => {
            assert!(
                msg.contains("AluOp::Mux") && (msg.contains("3 inputs") || msg.contains("requires at least 3")),
                "Got: {msg}"
            );
        }
        other => panic!("Expected StructuralHazard or InvalidArity for 2 inputs, got: {other:?}"),
    }

    // 3 inputs (valid!)
    let circuit_3 = SpatialCircuit {
        name: "mux_3_inputs".to_string(),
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
                name: "sel".to_string(),
                direction: PortDirection::In,
                ty: HwType::Bool,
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
        ],
        registers: Vec::new(),
        alus: vec![HwAlu {
            name: "valid_mux".to_string(),
            op: AluOp::Mux,
            inputs: vec![
                Signal::Port("sel".to_string()),
                Signal::Port("a".to_string()),
                Signal::Port("b".to_string()),
            ],
            out_ty: HwType::Bits(32),
        }],
        stages: Vec::new(),
    };
    let sv = CirctRtlBridge::emit_systemverilog(&circuit_3)
        .expect("Valid 3-input MUX must succeed");
    assert!(sv.contains("assign valid_mux_out = sel ? a : b;"));
}

