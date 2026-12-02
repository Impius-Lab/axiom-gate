#![forbid(unsafe_code)]

//! Track 3 Empirical Challenger Test Suite: Focus 2 & Focus 3
//! Adversarial stress-testing of:
//! 1. CIRCT dynamic port typing in `axiom-mlir`:
//!    - Multi-clock, multi-input, and multi-bit output circuits.
//!    - Absolute absence of literal ellipsis `...`.
//!    - Boundary cases: zero outputs, single output, wide output matrices.
//! 2. Deterministic LLVM callee emission in `axiom-mlir`:
//!    - Multi-callee permutation stress tests (reverse, random, multi-function distribution).
//!    - Bit-identical declaration blocks across all invocation permutations.
//!    - Defined function exclusion from `declare` headers.
//! 3. Bufferization SSA ID monotonic uniqueness (REV-BCK-009).

use axiom_dialects::hw_spatial::{
    AluOp, HwAlu, HwPort, HwReg, HwType, PipelineStage, PortDirection, Signal, SpatialCircuit,
    StageOp,
};
use axiom_mlir::ast::block::MlirBlock;
use axiom_mlir::ast::module::MlirModule;
use axiom_mlir::ast::ops::{MlirAttr, MlirOp};
use axiom_mlir::ast::region::MlirRegion;
use axiom_mlir::ast::types::MlirType;
use axiom_mlir::ast::values::MlirValue;
use axiom_mlir::passes::bufferize::bufferize_module;
use axiom_mlir::targets::circt::{emit_circt, CirctRtlBridge};
use axiom_mlir::targets::llvm::{emit_llvm, validate_ssa};
use axiom_mlir::TargetTriple;
use std::collections::HashSet;

// ============================================================================
// Focus 2: CIRCT Dynamic Port Typing Stress Tests
// ============================================================================

#[test]
fn test_adv_circt_dynamic_port_typing_complex_circuit() {
    // Multi-clock, multi-input, and multi-bit output coprocessor circuit
    let circuit = SpatialCircuit {
        name: "dsp_coprocessor".to_string(),
        ports: vec![
            // Clocks and Resets
            HwPort {
                name: "clk_core".to_string(),
                direction: PortDirection::In,
                ty: HwType::Clock,
            },
            HwPort {
                name: "clk_mem".to_string(),
                direction: PortDirection::In,
                ty: HwType::Clock,
            },
            HwPort {
                name: "rst_core".to_string(),
                direction: PortDirection::In,
                ty: HwType::Reset,
            },
            // Inputs of diverse bitwidths and signs
            HwPort {
                name: "in_a".to_string(),
                direction: PortDirection::In,
                ty: HwType::Bits(32),
            },
            HwPort {
                name: "in_b".to_string(),
                direction: PortDirection::In,
                ty: HwType::Bits(32),
            },
            HwPort {
                name: "in_signed_offset".to_string(),
                direction: PortDirection::In,
                ty: HwType::SignedBits(16),
            },
            HwPort {
                name: "mode_flag".to_string(),
                direction: PortDirection::In,
                ty: HwType::Bool,
            },
            // Outputs with multiple bitwidths, signs, and clock forwarding
            HwPort {
                name: "out_data".to_string(),
                direction: PortDirection::Out,
                ty: HwType::Bits(32),
            },
            HwPort {
                name: "out_signed_acc".to_string(),
                direction: PortDirection::Out,
                ty: HwType::SignedBits(48),
            },
            HwPort {
                name: "out_ready".to_string(),
                direction: PortDirection::Out,
                ty: HwType::Bool,
            },
            HwPort {
                name: "out_clk_forward".to_string(),
                direction: PortDirection::Out,
                ty: HwType::Clock,
            },
        ],
        registers: vec![
            HwReg {
                name: "r_mult".to_string(),
                ty: HwType::Bits(32),
                reset_val: 0,
                clk_port: "clk_core".to_string(),
                rst_port: "rst_core".to_string(),
                next_d: Signal::AluOut("alu_mult".to_string()),
            },
            HwReg {
                name: "r_acc".to_string(),
                ty: HwType::SignedBits(48),
                reset_val: 0,
                clk_port: "clk_core".to_string(),
                rst_port: "rst_core".to_string(),
                next_d: Signal::AluOut("alu_acc".to_string()),
            },
        ],
        alus: vec![
            HwAlu {
                name: "alu_mult".to_string(),
                op: AluOp::Mul,
                inputs: vec![
                    Signal::Port("in_a".to_string()),
                    Signal::Port("in_b".to_string()),
                ],
                out_ty: HwType::Bits(32),
            },
            HwAlu {
                name: "alu_acc".to_string(),
                op: AluOp::Add,
                inputs: vec![
                    Signal::RegOut("r_acc".to_string()),
                    Signal::Port("in_signed_offset".to_string()),
                ],
                out_ty: HwType::SignedBits(48),
            },
        ],
        stages: vec![
            PipelineStage {
                stage_idx: 0,
                name: "Stage1_Compute".to_string(),
                operations: vec![
                    StageOp::ComputeAlu("alu_mult".to_string()),
                    StageOp::WriteReg {
                        reg_name: "r_mult".to_string(),
                        src: Signal::AluOut("alu_mult".to_string()),
                    },
                ],
            },
            PipelineStage {
                stage_idx: 1,
                name: "Stage2_Accumulate_and_Output".to_string(),
                operations: vec![
                    StageOp::ComputeAlu("alu_acc".to_string()),
                    StageOp::WriteReg {
                        reg_name: "r_acc".to_string(),
                        src: Signal::AluOut("alu_acc".to_string()),
                    },
                    StageOp::WritePort {
                        port_name: "out_data".to_string(),
                        src: Signal::RegOut("r_mult".to_string()),
                    },
                    StageOp::WritePort {
                        port_name: "out_signed_acc".to_string(),
                        src: Signal::RegOut("r_acc".to_string()),
                    },
                    StageOp::WritePort {
                        port_name: "out_ready".to_string(),
                        src: Signal::Port("mode_flag".to_string()),
                    },
                    StageOp::WritePort {
                        port_name: "out_clk_forward".to_string(),
                        src: Signal::Port("clk_mem".to_string()),
                    },
                ],
            },
        ],
    };

    let mlir_text = CirctRtlBridge::emit_circt_mlir(&circuit).expect("CIRCT emission must succeed");

    // 1. Invariant: ABSOLUTELY NO LITERAL ELLIPSIS
    assert!(
        !mlir_text.contains("..."),
        "CIRCT MLIR emission must NEVER contain literal ellipsis '...':\n{mlir_text}"
    );
    assert!(
        !mlir_text.contains(": ..."),
        "CIRCT MLIR emission must NEVER contain ': ...':\n{mlir_text}"
    );

    // 2. Validate Module Port Signature
    assert!(mlir_text.contains("in %clk_core : !seq.clock"));
    assert!(mlir_text.contains("in %clk_mem : !seq.clock"));
    assert!(mlir_text.contains("in %rst_core : i1"));
    assert!(mlir_text.contains("in %in_a : i32"));
    assert!(mlir_text.contains("in %in_b : i32"));
    assert!(mlir_text.contains("in %in_signed_offset : si16"));
    assert!(mlir_text.contains("in %mode_flag : i1"));
    assert!(mlir_text.contains("out %out_data : i32"));
    assert!(mlir_text.contains("out %out_signed_acc : si48"));
    assert!(mlir_text.contains("out %out_ready : i1"));
    assert!(mlir_text.contains("out %out_clk_forward : !seq.clock"));

    // 3. Validate hw.output dynamic types
    let expected_output = "hw.output %out_data, %out_signed_acc, %out_ready, %out_clk_forward : i32, si48, i1, !seq.clock";
    assert!(
        mlir_text.contains(expected_output),
        "Expected output line '{expected_output}', found in:\n{mlir_text}"
    );

    // 4. Validate synthesizable SystemVerilog
    let sv_text = CirctRtlBridge::emit_systemverilog(&circuit).expect("SV emission must succeed");
    assert!(!sv_text.contains("..."));
    assert!(sv_text.contains("module dsp_coprocessor"));
    assert!(sv_text.contains("output logic [31:0] out_data"));
    assert!(sv_text.contains("output logic [47:0] out_signed_acc"));
    assert!(sv_text.contains("output logic       out_ready"));
    assert!(sv_text.contains("output logic       out_clk_forward"));
}

#[test]
fn test_adv_circt_dynamic_port_typing_boundary_matrix() {
    // Boundary Case A: Zero output ports
    let circuit_sink = SpatialCircuit {
        name: "circuit_sink".to_string(),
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
                name: "sink_in".to_string(),
                direction: PortDirection::In,
                ty: HwType::Bits(8),
            },
        ],
        registers: vec![],
        alus: vec![],
        stages: vec![],
    };
    let mlir_sink = CirctRtlBridge::emit_circt_mlir(&circuit_sink).unwrap();
    assert!(!mlir_sink.contains("..."));
    assert!(
        !mlir_sink.contains("hw.output"),
        "A circuit with zero output ports must NOT emit hw.output"
    );

    // Boundary Case B: Exactly one output port
    let circuit_single = SpatialCircuit {
        name: "circuit_single".to_string(),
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
                name: "mono_out".to_string(),
                direction: PortDirection::Out,
                ty: HwType::Bits(64),
            },
        ],
        registers: vec![],
        alus: vec![],
        stages: vec![],
    };
    let mlir_single = CirctRtlBridge::emit_circt_mlir(&circuit_single).unwrap();
    assert!(!mlir_single.contains("..."));
    assert!(
        mlir_single.contains("hw.output %mono_out : i64"),
        "Single output port must format without trailing commas"
    );

    // Boundary Case C: 6 diverse outputs
    let circuit_multi = SpatialCircuit {
        name: "circuit_multi".to_string(),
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
                name: "o1".to_string(),
                direction: PortDirection::Out,
                ty: HwType::Bits(1),
            },
            HwPort {
                name: "o2".to_string(),
                direction: PortDirection::Out,
                ty: HwType::Bits(8),
            },
            HwPort {
                name: "o3".to_string(),
                direction: PortDirection::Out,
                ty: HwType::SignedBits(8),
            },
            HwPort {
                name: "o4".to_string(),
                direction: PortDirection::Out,
                ty: HwType::SignedBits(32),
            },
            HwPort {
                name: "o5".to_string(),
                direction: PortDirection::Out,
                ty: HwType::Bool,
            },
            HwPort {
                name: "o6".to_string(),
                direction: PortDirection::Out,
                ty: HwType::Clock,
            },
        ],
        registers: vec![],
        alus: vec![],
        stages: vec![],
    };
    let mlir_multi = CirctRtlBridge::emit_circt_mlir(&circuit_multi).unwrap();
    assert!(!mlir_multi.contains("..."));
    assert!(
        mlir_multi.contains("hw.output %o1, %o2, %o3, %o4, %o5, %o6 : i1, i8, si8, si32, i1, !seq.clock"),
        "Multi-port output must accurately map all 6 types"
    );
}

#[test]
fn test_adv_circt_mlir_module_emit_circt_ellipsis_check() {
    let empty_mod = MlirModule::new("test_empty");
    let (bytes, text_opt) = emit_circt(&empty_mod).unwrap();
    assert!(!bytes.is_empty());
    let text = text_opt.unwrap();
    assert!(!text.contains("..."));
    assert!(text.contains("hw.output %c0 : i64"));

    // Module with func
    let mut func_mod = MlirModule::new("test_func");
    let mut block = MlirBlock::new("entry");
    block.ops.push(MlirOp {
        dialect: "arith".to_string(),
        op_name: "constant".to_string(),
        operands: vec![],
        results: vec![(MlirValue::Ssa(1), MlirType::SI(64))],
        attributes: vec![("value".to_string(), MlirAttr::Int(42, MlirType::SI(64)))],
        regions: vec![],
    });
    block.ops.push(MlirOp {
        dialect: "func".to_string(),
        op_name: "return".to_string(),
        operands: vec![MlirValue::Ssa(1)],
        results: vec![],
        attributes: vec![],
        regions: vec![],
    });
    let func_op = MlirOp::new("func", "func")
        .with_attributes(vec![("sym_name".to_string(), MlirAttr::String("compute".to_string()))])
        .with_regions(vec![MlirRegion::single_block(block)]);
    func_mod.push_op(func_op);

    let (_, func_text_opt) = emit_circt(&func_mod).unwrap();
    let func_text = func_text_opt.unwrap();
    assert!(!func_text.contains("..."));
    assert!(func_text.contains("hw.output %1 : i64"));
}

// ============================================================================
// Focus 3: Deterministic LLVM Callee Emission Stress Tests
// ============================================================================

fn extract_declare_lines(ll_ir: &str) -> Vec<String> {
    ll_ir
        .lines()
        .filter(|line| line.trim_start().starts_with("declare fastcc"))
        .map(|line| line.trim().to_string())
        .collect()
}

fn build_callee_module(name: &str, callee_order: &[&str]) -> MlirModule {
    let mut module = MlirModule::new(name);
    let mut block = MlirBlock::new("entry");

    // Constant 0 for return
    block.ops.push(MlirOp {
        dialect: "arith".to_string(),
        op_name: "constant".to_string(),
        operands: vec![],
        results: vec![(MlirValue::Ssa(0), MlirType::SI(64))],
        attributes: vec![("value".to_string(), MlirAttr::Int(0, MlirType::SI(64)))],
        regions: vec![],
    });

    for (next_ssa, &callee) in (1u32..).zip(callee_order.iter()) {
        block.ops.push(MlirOp {
            dialect: "func".to_string(),
            op_name: "call".to_string(),
            operands: vec![MlirValue::Ssa(0)],
            results: vec![(MlirValue::Ssa(next_ssa), MlirType::SI(64))],
            attributes: vec![("callee".to_string(), MlirAttr::Symbol(callee.to_string()))],
            regions: vec![],
        });
    }

    block.ops.push(MlirOp {
        dialect: "func".to_string(),
        op_name: "return".to_string(),
        operands: vec![MlirValue::Ssa(0)],
        results: vec![],
        attributes: vec![],
        regions: vec![],
    });

    let func_op = MlirOp::new("func", "func")
        .with_attributes(vec![
            ("sym_name".to_string(), MlirAttr::String("entrypoint".to_string())),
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
    module
}

#[test]
fn test_adv_llvm_deterministic_callee_declarations_permutations() {
    let callees = [
        "callee_zeta",
        "callee_alpha",
        "callee_omega",
        "callee_beta",
        "callee_sigma",
        "callee_gamma",
        "callee_mu",
        "callee_delta",
    ];

    // Permutation 1: Alphabetical
    let mut p1 = callees;
    p1.sort();

    // Permutation 2: Reverse Alphabetical
    let mut p2 = callees;
    p2.sort_by(|a, b| b.cmp(a));

    // Permutation 3: Pseudo-random shuffle A
    let p3 = [
        "callee_sigma",
        "callee_alpha",
        "callee_omega",
        "callee_delta",
        "callee_mu",
        "callee_beta",
        "callee_zeta",
        "callee_gamma",
    ];

    // Permutation 4: Pseudo-random shuffle B
    let p4 = [
        "callee_omega",
        "callee_zeta",
        "callee_mu",
        "callee_delta",
        "callee_gamma",
        "callee_beta",
        "callee_alpha",
        "callee_sigma",
    ];

    let permutations = [p1.as_slice(), p2.as_slice(), &p3, &p4];
    let targets = [TargetTriple::X86_64Native, TargetTriple::Aarch64Native];

    for &target in &targets {
        let mut baseline_declares: Option<Vec<String>> = None;

        for (idx, &perm) in permutations.iter().enumerate() {
            let module = build_callee_module(&format!("mod_perm_{idx}"), perm);
            let (_, ir_opt) = emit_llvm(&module, target).expect("LLVM emission must succeed");
            let ir = ir_opt.expect("IR text must be present");

            // Verify SSA dominance
            validate_ssa(&ir).expect("SSA dominance check must pass");

            let declares = extract_declare_lines(&ir);

            // Assert exactly 8 external functions declared
            assert_eq!(
                declares.len(),
                8,
                "Expected exactly 8 declared functions, found {}",
                declares.len()
            );

            // Assert declarations are sorted in strict alphabetical order
            let mut sorted_declares = declares.clone();
            sorted_declares.sort();
            assert_eq!(
                declares, sorted_declares,
                "LLVM declarations must be strictly sorted alphabetically regardless of invocation order"
            );

            if let Some(ref baseline) = baseline_declares {
                assert_eq!(
                    &declares, baseline,
                    "Permutation {idx} produced non-identical declaration block vs baseline!\nGot:\n{declares:#?}\nBaseline:\n{baseline:#?}"
                );
            } else {
                baseline_declares = Some(declares);
            }
        }
    }
}

#[test]
fn test_adv_llvm_defined_funcs_not_declared() {
    let mut module = MlirModule::new("mod_defined_filter");

    // Function 1: worker_alpha (defined)
    let mut block1 = MlirBlock::new("entry");
    block1.ops.push(MlirOp {
        dialect: "arith".to_string(),
        op_name: "constant".to_string(),
        operands: vec![],
        results: vec![(MlirValue::Ssa(0), MlirType::SI(64))],
        attributes: vec![("value".to_string(), MlirAttr::Int(10, MlirType::SI(64)))],
        regions: vec![],
    });
    block1.ops.push(MlirOp {
        dialect: "func".to_string(),
        op_name: "return".to_string(),
        operands: vec![MlirValue::Ssa(0)],
        results: vec![],
        attributes: vec![],
        regions: vec![],
    });
    module.push_op(
        MlirOp::new("func", "func")
            .with_attributes(vec![
                ("sym_name".to_string(), MlirAttr::String("worker_alpha".to_string())),
                (
                    "function_type".to_string(),
                    MlirAttr::Type(MlirType::Function {
                        inputs: vec![],
                        outputs: vec![MlirType::SI(64)],
                    }),
                ),
            ])
            .with_regions(vec![MlirRegion::single_block(block1)]),
    );

    // Function 2: main calls worker_alpha (defined) and external_beta (external)
    let mut block2 = MlirBlock::new("entry");
    block2.ops.push(MlirOp {
        dialect: "arith".to_string(),
        op_name: "constant".to_string(),
        operands: vec![],
        results: vec![(MlirValue::Ssa(1), MlirType::SI(64))],
        attributes: vec![("value".to_string(), MlirAttr::Int(0, MlirType::SI(64)))],
        regions: vec![],
    });
    block2.ops.push(MlirOp {
        dialect: "func".to_string(),
        op_name: "call".to_string(),
        operands: vec![MlirValue::Ssa(1)],
        results: vec![(MlirValue::Ssa(2), MlirType::SI(64))],
        attributes: vec![("callee".to_string(), MlirAttr::Symbol("worker_alpha".to_string()))],
        regions: vec![],
    });
    block2.ops.push(MlirOp {
        dialect: "func".to_string(),
        op_name: "call".to_string(),
        operands: vec![MlirValue::Ssa(1)],
        results: vec![(MlirValue::Ssa(3), MlirType::SI(64))],
        attributes: vec![("callee".to_string(), MlirAttr::Symbol("external_beta".to_string()))],
        regions: vec![],
    });
    block2.ops.push(MlirOp {
        dialect: "func".to_string(),
        op_name: "return".to_string(),
        operands: vec![MlirValue::Ssa(3)],
        results: vec![],
        attributes: vec![],
        regions: vec![],
    });
    module.push_op(
        MlirOp::new("func", "func")
            .with_attributes(vec![
                ("sym_name".to_string(), MlirAttr::String("main".to_string())),
                (
                    "function_type".to_string(),
                    MlirAttr::Type(MlirType::Function {
                        inputs: vec![],
                        outputs: vec![MlirType::SI(64)],
                    }),
                ),
            ])
            .with_regions(vec![MlirRegion::single_block(block2)]),
    );

    let (_, ir_opt) = emit_llvm(&module, TargetTriple::X86_64Native).unwrap();
    let ir = ir_opt.unwrap();
    let declares = extract_declare_lines(&ir);

    assert_eq!(declares.len(), 1, "Only external_beta must be declared");
    assert!(
        declares[0].contains("@external_beta(i64)"),
        "Declared function must be external_beta"
    );
    assert!(
        !ir.contains("declare fastcc i64 @worker_alpha"),
        "Defined function worker_alpha must NOT have a declare statement"
    );
}

#[test]
fn test_adv_llvm_callee_varying_arities_determinism() {
    let mut module = MlirModule::new("mod_varying_arities");
    let mut block = MlirBlock::new("entry");

    // Constant 0
    block.ops.push(MlirOp {
        dialect: "arith".to_string(),
        op_name: "constant".to_string(),
        operands: vec![],
        results: vec![(MlirValue::Ssa(0), MlirType::SI(64))],
        attributes: vec![("value".to_string(), MlirAttr::Int(0, MlirType::SI(64)))],
        regions: vec![],
    });

    // Call callees with 0, 1, 2, and 4 arguments in random order
    // "fn_quaternary" (4 args)
    block.ops.push(MlirOp {
        dialect: "func".to_string(),
        op_name: "call".to_string(),
        operands: vec![MlirValue::Ssa(0), MlirValue::Ssa(0), MlirValue::Ssa(0), MlirValue::Ssa(0)],
        results: vec![(MlirValue::Ssa(1), MlirType::SI(64))],
        attributes: vec![("callee".to_string(), MlirAttr::Symbol("fn_quaternary".to_string()))],
        regions: vec![],
    });
    // "fn_nullary" (0 args)
    block.ops.push(MlirOp {
        dialect: "func".to_string(),
        op_name: "call".to_string(),
        operands: vec![],
        results: vec![(MlirValue::Ssa(2), MlirType::SI(64))],
        attributes: vec![("callee".to_string(), MlirAttr::Symbol("fn_nullary".to_string()))],
        regions: vec![],
    });
    // "fn_binary" (2 args)
    block.ops.push(MlirOp {
        dialect: "func".to_string(),
        op_name: "call".to_string(),
        operands: vec![MlirValue::Ssa(0), MlirValue::Ssa(0)],
        results: vec![(MlirValue::Ssa(3), MlirType::SI(64))],
        attributes: vec![("callee".to_string(), MlirAttr::Symbol("fn_binary".to_string()))],
        regions: vec![],
    });
    // "fn_unary" (1 arg)
    block.ops.push(MlirOp {
        dialect: "func".to_string(),
        op_name: "call".to_string(),
        operands: vec![MlirValue::Ssa(0)],
        results: vec![(MlirValue::Ssa(4), MlirType::SI(64))],
        attributes: vec![("callee".to_string(), MlirAttr::Symbol("fn_unary".to_string()))],
        regions: vec![],
    });

    block.ops.push(MlirOp {
        dialect: "func".to_string(),
        op_name: "return".to_string(),
        operands: vec![MlirValue::Ssa(0)],
        results: vec![],
        attributes: vec![],
        regions: vec![],
    });

    module.push_op(
        MlirOp::new("func", "func")
            .with_attributes(vec![
                ("sym_name".to_string(), MlirAttr::String("main".to_string())),
                (
                    "function_type".to_string(),
                    MlirAttr::Type(MlirType::Function {
                        inputs: vec![],
                        outputs: vec![MlirType::SI(64)],
                    }),
                ),
            ])
            .with_regions(vec![MlirRegion::single_block(block)]),
    );

    let (_, ir_opt) = emit_llvm(&module, TargetTriple::X86_64Native).unwrap();
    let ir = ir_opt.unwrap();
    let declares = extract_declare_lines(&ir);

    assert_eq!(declares.len(), 4);
    assert_eq!(declares[0], "declare fastcc i64 @fn_binary(i64, i64)");
    assert_eq!(declares[1], "declare fastcc i64 @fn_nullary()");
    assert_eq!(declares[2], "declare fastcc i64 @fn_quaternary(i64, i64, i64, i64)");
    assert_eq!(declares[3], "declare fastcc i64 @fn_unary(i64)");
}

// ============================================================================
// REV-BCK-009: Bufferize SSA ID Monotonic Uniqueness & Collision Immunity
// ============================================================================

#[test]
fn test_adv_bufferize_ssa_id_collision_immunity() {
    let mut module = MlirModule::new("test_high_ssa_bufferize");
    let mut block = MlirBlock::new("entry");

    // Inject operations with existing high SSA IDs: %15000 and %25000
    block.ops.push(MlirOp {
        dialect: "arith".to_string(),
        op_name: "constant".to_string(),
        operands: vec![],
        results: vec![(MlirValue::Ssa(15000), MlirType::SI(64))],
        attributes: vec![("value".to_string(), MlirAttr::Int(10, MlirType::SI(64)))],
        regions: vec![],
    });
    block.ops.push(MlirOp {
        dialect: "arith".to_string(),
        op_name: "constant".to_string(),
        operands: vec![],
        results: vec![(MlirValue::Ssa(25000), MlirType::SI(64))],
        attributes: vec![("value".to_string(), MlirAttr::Int(20, MlirType::SI(64)))],
        regions: vec![],
    });

    // An axiom.reuse operation that will trigger bufferize constant injection
    block.ops.push(MlirOp {
        dialect: "axiom".to_string(),
        op_name: "reuse".to_string(),
        operands: vec![MlirValue::Ssa(15000), MlirValue::Ssa(25000)],
        results: vec![(MlirValue::Ssa(25001), MlirType::SI(64))],
        attributes: vec![],
        regions: vec![],
    });

    module.body.blocks = vec![block];

    let report = bufferize_module(&mut module).expect("Bufferization must succeed");
    assert_eq!(report.in_place_reuses, 1);
    assert_eq!(report.heap_allocations, 0);

    // Collect all SSA IDs in the bufferized module
    let mut ssa_ids = HashSet::new();
    let mut max_id = 0u32;
    for b in &module.body.blocks {
        for op in &b.ops {
            for (res_val, _) in &op.results {
                if let MlirValue::Ssa(id) = res_val {
                    assert!(
                        ssa_ids.insert(*id),
                        "Duplicate SSA ID %{id} detected in bufferized module! Must be strictly unique."
                    );
                    max_id = max_id.max(*id);
                }
            }
        }
    }

    // Newly generated constant IDs must be strictly > 25000
    // Original IDs were 15000, 25000, 25001. The base should be max(9000, 25001) + 1 = 25002
    assert!(
        max_id >= 25002,
        "Bufferizer must generate SSA IDs strictly above highest existing ID (25001), found max: {max_id}"
    );
}
