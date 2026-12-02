#![forbid(unsafe_code)]
#![allow(clippy::uninlined_format_args)]

//! Adversarial empirical stress tests for REV-BCK-002:
//! Calyx MUX wiring (.cond, .tru, .fal) and ALU input arity validation.

use axiom_dialects::hw_spatial::{
    AluOp, HwAlu, HwError, HwPort, HwType, PipelineStage, PortDirection, RtlSimulator, Signal,
    SpatialCircuit, StageOp,
};
use std::collections::HashMap;

fn create_base_circuit(name: &str) -> SpatialCircuit {
    SpatialCircuit {
        name: name.to_string(),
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
                name: "out".to_string(),
                direction: PortDirection::Out,
                ty: HwType::Bits(32),
            },
        ],
        registers: vec![],
        alus: vec![],
        stages: vec![],
    }
}

#[test]
fn test_adv_mux_arity_boundary_matrix() {
    // 0, 1, 2 inputs MUST fail validation with HwError::InvalidArity
    for num_inputs in 0..=2 {
        let mut circuit = create_base_circuit(&format!("test_mux_arity_{num_inputs}"));
        let inputs = (0..num_inputs)
            .map(|i| Signal::Const(i as i64, HwType::Bits(32)))
            .collect();
        circuit.alus.push(HwAlu {
            name: "test_mux".to_string(),
            op: AluOp::Mux,
            inputs,
            out_ty: HwType::Bits(32),
        });

        match circuit.validate() {
            Err(HwError::InvalidArity(msg)) => {
                assert!(
                    msg.contains("AluOp::Mux") && msg.contains("exactly 3"),
                    "Expected Mux arity error message for {} inputs, got: {}",
                    num_inputs,
                    msg
                );
            }
            Ok(_) => panic!("CRITICAL BUG: Mux with {} inputs passed validation!", num_inputs),
            Err(other) => panic!("Expected HwError::InvalidArity, got: {:?}", other),
        }
    }

    // 3 inputs MUST pass
    let mut circuit_3 = create_base_circuit("test_mux_arity_3");
    circuit_3.alus.push(HwAlu {
        name: "test_mux".to_string(),
        op: AluOp::Mux,
        inputs: vec![
            Signal::Const(1, HwType::Bool),
            Signal::Const(100, HwType::Bits(32)),
            Signal::Const(200, HwType::Bits(32)),
        ],
        out_ty: HwType::Bits(32),
    });
    assert!(circuit_3.validate().is_ok(), "Mux with 3 inputs must pass validation");

    // 4 inputs (superfluous) MUST fail exact 3-arity validation (SWM-046)
    let mut circuit_4 = create_base_circuit("test_mux_arity_4");
    circuit_4.alus.push(HwAlu {
        name: "test_mux".to_string(),
        op: AluOp::Mux,
        inputs: vec![
            Signal::Const(1, HwType::Bool),
            Signal::Const(100, HwType::Bits(32)),
            Signal::Const(200, HwType::Bits(32)),
            Signal::Const(300, HwType::Bits(32)),
        ],
        out_ty: HwType::Bits(32),
    });
    assert!(
        matches!(circuit_4.validate(), Err(HwError::InvalidArity(_))),
        "Mux with 4 inputs must fail exact 3-arity validation"
    );
}

#[test]
fn test_adv_all_binary_alus_arity_validation() {
    let binary_ops = [
        AluOp::Add,
        AluOp::Sub,
        AluOp::Mul,
        AluOp::BitXor,
        AluOp::BitAnd,
        AluOp::BitOr,
        AluOp::Shl,
        AluOp::Shr,
        AluOp::Eq,
        AluOp::Lt,
    ];

    for op in binary_ops {
        // 0 inputs -> Err
        let mut circuit_0 = create_base_circuit(&format!("test_op_{:?}_0", op));
        circuit_0.alus.push(HwAlu {
            name: "alu".to_string(),
            op,
            inputs: vec![],
            out_ty: HwType::Bits(32),
        });
        match circuit_0.validate() {
            Err(HwError::InvalidArity(msg)) => {
                assert!(msg.contains("exactly 2"), "Got: {msg}");
            }
            Ok(_) => panic!("Binary op {:?} with 0 inputs passed validation!", op),
            Err(other) => panic!("Expected InvalidArity, got: {:?}", other),
        }

        // 1 input -> Err
        let mut circuit_1 = create_base_circuit(&format!("test_op_{:?}_1", op));
        circuit_1.alus.push(HwAlu {
            name: "alu".to_string(),
            op,
            inputs: vec![Signal::Const(42, HwType::Bits(32))],
            out_ty: HwType::Bits(32),
        });
        match circuit_1.validate() {
            Err(HwError::InvalidArity(msg)) => {
                assert!(msg.contains("exactly 2"), "Got: {msg}");
            }
            Ok(_) => panic!("Binary op {:?} with 1 input passed validation!", op),
            Err(other) => panic!("Expected InvalidArity, got: {:?}", other),
        }

        // 2 inputs -> Ok
        let mut circuit_2 = create_base_circuit(&format!("test_op_{:?}_2", op));
        circuit_2.alus.push(HwAlu {
            name: "alu".to_string(),
            op,
            inputs: vec![
                Signal::Const(10, HwType::Bits(32)),
                Signal::Const(20, HwType::Bits(32)),
            ],
            out_ty: HwType::Bits(32),
        });
        assert!(circuit_2.validate().is_ok(), "Binary op {:?} with 2 inputs must validate", op);
    }
}

#[test]
fn test_adv_calyx_mux_wiring_exact_syntax() {
    let mut circuit = create_base_circuit("test_calyx_mux_wiring");
    circuit.ports.push(HwPort {
        name: "cond_bit".to_string(),
        direction: PortDirection::In,
        ty: HwType::Bool,
    });
    circuit.ports.push(HwPort {
        name: "val_a".to_string(),
        direction: PortDirection::In,
        ty: HwType::Bits(32),
    });
    circuit.ports.push(HwPort {
        name: "val_b".to_string(),
        direction: PortDirection::In,
        ty: HwType::Bits(32),
    });

    circuit.alus.push(HwAlu {
        name: "mux_select".to_string(),
        op: AluOp::Mux,
        inputs: vec![
            Signal::Port("cond_bit".to_string()),
            Signal::Port("val_a".to_string()),
            Signal::Port("val_b".to_string()),
        ],
        out_ty: HwType::Bits(32),
    });

    circuit.stages.push(PipelineStage {
        stage_idx: 0,
        name: "stage0".to_string(),
        operations: vec![
            StageOp::ComputeAlu("mux_select".to_string()),
            StageOp::WritePort {
                port_name: "out".to_string(),
                src: Signal::AluOut("mux_select".to_string()),
            },
        ],
    });

    let calyx = circuit.emit_calyx().expect("Calyx emission must succeed");

    // 1. Primitive instance in cells
    assert!(
        calyx.contains("mux_select = std_mux(32);"),
        "Cells must declare std_mux(32). Emitted Calyx:\n{}",
        calyx
    );

    // 2. Exact wire connections: .cond, .tru, .fal
    assert!(
        calyx.contains("mux_select.cond = cond_bit;"),
        "Wire mux_select.cond must connect to cond_bit. Emitted:\n{}",
        calyx
    );
    assert!(
        calyx.contains("mux_select.tru = val_a;"),
        "Wire mux_select.tru must connect to val_a. Emitted:\n{}",
        calyx
    );
    assert!(
        calyx.contains("mux_select.fal = val_b;"),
        "Wire mux_select.fal must connect to val_b. Emitted:\n{}",
        calyx
    );

    // 3. Negative check: MUST NOT contain .left or .right for mux_select
    assert!(
        !calyx.contains("mux_select.left"),
        "Calyx output MUST NOT contain mux_select.left"
    );
    assert!(
        !calyx.contains("mux_select.right"),
        "Calyx output MUST NOT contain mux_select.right"
    );
}

#[test]
fn test_adv_chained_muxes_and_rtl_simulation() {
    // Circuit:
    // mux1: if c1 then 100 else 200
    // mux2: if c2 then mux1_out else 300
    let mut circuit = create_base_circuit("chained_muxes");
    circuit.ports.push(HwPort {
        name: "c1".to_string(),
        direction: PortDirection::In,
        ty: HwType::Bool,
    });
    circuit.ports.push(HwPort {
        name: "c2".to_string(),
        direction: PortDirection::In,
        ty: HwType::Bool,
    });

    circuit.alus.push(HwAlu {
        name: "mux1".to_string(),
        op: AluOp::Mux,
        inputs: vec![
            Signal::Port("c1".to_string()),
            Signal::Const(100, HwType::Bits(32)),
            Signal::Const(200, HwType::Bits(32)),
        ],
        out_ty: HwType::Bits(32),
    });

    circuit.alus.push(HwAlu {
        name: "mux2".to_string(),
        op: AluOp::Mux,
        inputs: vec![
            Signal::Port("c2".to_string()),
            Signal::AluOut("mux1".to_string()),
            Signal::Const(300, HwType::Bits(32)),
        ],
        out_ty: HwType::Bits(32),
    });

    circuit.stages.push(PipelineStage {
        stage_idx: 0,
        name: "stage_eval".to_string(),
        operations: vec![
            StageOp::ComputeAlu("mux1".to_string()),
            StageOp::ComputeAlu("mux2".to_string()),
            StageOp::WritePort {
                port_name: "out".to_string(),
                src: Signal::AluOut("mux2".to_string()),
            },
        ],
    });

    // Verify Calyx emission
    let calyx = circuit.emit_calyx().expect("Emit Calyx");
    assert!(calyx.contains("mux1.cond = c1;"));
    assert!(calyx.contains("mux1.tru = 32'd100;"));
    assert!(calyx.contains("mux1.fal = 32'd200;"));
    assert!(calyx.contains("mux2.cond = c2;"));
    assert!(calyx.contains("mux2.tru = mux1.out;"));
    assert!(calyx.contains("mux2.fal = 32'd300;"));

    // Verify RTL Simulator execution
    let mut sim = RtlSimulator::new(circuit).expect("Simulator creation");

    // Case 1: c2 = 0 -> mux2 selects 300
    let mut inputs = HashMap::new();
    inputs.insert("c1".to_string(), 1);
    inputs.insert("c2".to_string(), 0);
    inputs.insert("rst".to_string(), 0);
    let out = sim.step(&inputs).expect("Step 1");
    assert_eq!(out.get("out"), Some(&300));

    // Case 2: c2 = 1, c1 = 1 -> mux2 selects mux1, mux1 selects 100
    inputs.insert("c2".to_string(), 1);
    inputs.insert("c1".to_string(), 1);
    let out = sim.step(&inputs).expect("Step 2");
    assert_eq!(out.get("out"), Some(&100));

    // Case 3: c2 = 1, c1 = 0 -> mux2 selects mux1, mux1 selects 200
    inputs.insert("c2".to_string(), 1);
    inputs.insert("c1".to_string(), 0);
    let out = sim.step(&inputs).expect("Step 3");
    assert_eq!(out.get("out"), Some(&200));
}

#[test]
fn test_adv_rtl_simulator_rejects_invalid_arity_circuit() {
    let mut circuit = create_base_circuit("bad_circuit");
    circuit.alus.push(HwAlu {
        name: "bad_mux".to_string(),
        op: AluOp::Mux,
        inputs: vec![Signal::Const(1, HwType::Bool)],
        out_ty: HwType::Bits(32),
    });

    let res = RtlSimulator::new(circuit);
    assert!(
        matches!(res, Err(HwError::InvalidArity(_))),
        "RtlSimulator::new must reject circuit with invalid arity MUX"
    );
}
