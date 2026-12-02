#![forbid(unsafe_code)]

//! Adversarial Empirical Stress Test Suite for One-Shot Bufferization SSA ID Monotonicity (REV-BCK-009).
//!
//! Validates:
//! 1. Monotonic SSA allocation across multiple blocks and multi-level nested regions.
//! 2. Zero SSA ID collisions between pre-existing SSA values (> 10,000, up to 100,000+) and newly generated constants.
//! 3. Strictly increasing SSA ID allocation order without resets across block/region boundaries.
//! 4. Accurate handling of SSA IDs located in block arguments, operands, results, and nested regions.
//! 5. Base ID calculation across boundary conditions (max_id < 9000, == 9000, > 9000).

use std::collections::HashSet;
use axiom_mlir::ast::block::MlirBlock;
use axiom_mlir::ast::module::MlirModule;
use axiom_mlir::ast::ops::{MlirAttr, MlirOp};
use axiom_mlir::ast::region::MlirRegion;
use axiom_mlir::ast::types::MlirType;
use axiom_mlir::ast::values::MlirValue;
use axiom_mlir::passes::bufferize::bufferize_module;

fn collect_all_ssa_ids_in_block(block: &MlirBlock, out: &mut Vec<u32>) {
    for (arg_val, _) in &block.args {
        if let MlirValue::Ssa(id) = arg_val {
            out.push(*id);
        }
    }
    for op in &block.ops {
        for operand in &op.operands {
            if let MlirValue::Ssa(id) = operand {
                out.push(*id);
            }
        }
        for (res_val, _) in &op.results {
            if let MlirValue::Ssa(id) = res_val {
                out.push(*id);
            }
        }
        for region in &op.regions {
            for b in &region.blocks {
                collect_all_ssa_ids_in_block(b, out);
            }
        }
    }
}

fn collect_all_ssa_ids(module: &MlirModule) -> Vec<u32> {
    let mut out = Vec::new();
    for block in &module.body.blocks {
        collect_all_ssa_ids_in_block(block, &mut out);
    }
    out
}

#[test]
fn test_bufferize_ssa_monotonicity_high_ids_multiblock_multiregion() {
    let mut module = MlirModule::new("stress_high_ssa_ids");
    let mut pre_existing_ids = HashSet::new();

    // Block 0: High SSA IDs [10_000 .. 10_010], contains axiom.var_mut
    let mut block0 = MlirBlock::new("block0");
    block0.args.push((MlirValue::Ssa(10_000), MlirType::SI(64)));
    pre_existing_ids.insert(10_000);

    // %slot0 = axiom.var_mut %arg (10_000) : !axiom.mut<i64>
    block0.push_op(MlirOp {
        dialect: "axiom".to_string(),
        op_name: "var_mut".to_string(),
        operands: vec![MlirValue::Ssa(10_000)],
        results: vec![(MlirValue::Ssa(10_005), MlirType::AxiomMut(Box::new(MlirType::SI(64))))],
        attributes: Vec::new(),
        regions: Vec::new(),
    });
    pre_existing_ids.insert(10_005);
    module.body.push_block(block0);

    // Block 1: Higher SSA IDs [25_000 .. 25_050], contains axiom.assign_mut
    let mut block1 = MlirBlock::new("block1");
    // %c25001 = arith.constant 42
    block1.push_op(MlirOp {
        dialect: "arith".to_string(),
        op_name: "constant".to_string(),
        operands: Vec::new(),
        results: vec![(MlirValue::Ssa(25_001), MlirType::SI(64))],
        attributes: vec![("value".to_string(), MlirAttr::Int(42, MlirType::SI(64)))],
        regions: Vec::new(),
    });
    pre_existing_ids.insert(25_001);

    // axiom.assign_mut %slot0 (10_005), %c25001 (25_001)
    block1.push_op(MlirOp {
        dialect: "axiom".to_string(),
        op_name: "assign_mut".to_string(),
        operands: vec![MlirValue::Ssa(10_005), MlirValue::Ssa(25_001)],
        results: Vec::new(),
        attributes: Vec::new(),
        regions: Vec::new(),
    });
    module.body.push_block(block1);

    // Block 2: Contains nested regions with high SSA IDs [50_000 .. 80_000]
    let mut block2 = MlirBlock::new("block2");
    
    // Create nested region 0
    let mut nested_region0 = MlirRegion::new();
    let mut n0_block0 = MlirBlock::new("n0_block0");
    n0_block0.args.push((MlirValue::Ssa(50_000), MlirType::AxiomTok));
    pre_existing_ids.insert(50_000);

    // In n0_block0, an axiom.reuse with 3 fields: fields %50001, %50002, %50003
    for f in 50_001..=50_003 {
        n0_block0.push_op(MlirOp {
            dialect: "arith".to_string(),
            op_name: "constant".to_string(),
            operands: Vec::new(),
            results: vec![(MlirValue::Ssa(f), MlirType::SI(64))],
            attributes: vec![("value".to_string(), MlirAttr::Int(f as i64, MlirType::SI(64)))],
            regions: Vec::new(),
        });
        pre_existing_ids.insert(f);
    }

    // axiom.reuse %tok (50000), %f1, %f2, %f3 -> %res (50010)
    n0_block0.push_op(MlirOp {
        dialect: "axiom".to_string(),
        op_name: "reuse".to_string(),
        operands: vec![
            MlirValue::Ssa(50_000),
            MlirValue::Ssa(50_001),
            MlirValue::Ssa(50_002),
            MlirValue::Ssa(50_003),
        ],
        results: vec![(MlirValue::Ssa(50_010), MlirType::Custom("!axiom.ptr".to_string()))],
        attributes: vec![("ctor".to_string(), MlirAttr::String("Tuple3".to_string()))],
        regions: Vec::new(),
    });
    pre_existing_ids.insert(50_010);
    nested_region0.push_block(n0_block0);

    // Create nested region 1 with a DEEPLY nested sub-region having max SSA ID = 88_888
    let mut nested_region1 = MlirRegion::new();
    let mut n1_block0 = MlirBlock::new("n1_block0");

    let mut deep_region = MlirRegion::new();
    let mut deep_block = MlirBlock::new("deep_block");
    deep_block.args.push((MlirValue::Ssa(88_880), MlirType::SI(64)));
    pre_existing_ids.insert(88_880);

    // deep var_mut with SSA result 88_888
    deep_block.push_op(MlirOp {
        dialect: "axiom".to_string(),
        op_name: "var_mut".to_string(),
        operands: vec![MlirValue::Ssa(88_880)],
        results: vec![(MlirValue::Ssa(88_888), MlirType::AxiomMut(Box::new(MlirType::SI(64))))],
        attributes: Vec::new(),
        regions: Vec::new(),
    });
    pre_existing_ids.insert(88_888);

    deep_region.push_block(deep_block);

    let deep_gamma = MlirOp::new("scf", "execute_region")
        .with_results(vec![(MlirValue::Ssa(70_000), MlirType::SI(64))])
        .with_regions(vec![deep_region]);
    pre_existing_ids.insert(70_000);
    n1_block0.push_op(deep_gamma);
    nested_region1.push_block(n1_block0);

    let outer_gamma = MlirOp::new("axiom", "gamma")
        .with_operands(vec![MlirValue::Ssa(25_001)])
        .with_results(vec![(MlirValue::Ssa(60_000), MlirType::SI(64))])
        .with_regions(vec![nested_region0, nested_region1]);
    pre_existing_ids.insert(60_000);
    block2.push_op(outer_gamma);
    module.body.push_block(block2);

    // Block 3: Highest pre-existing ID is 99_999
    let mut block3 = MlirBlock::new("block3");
    block3.push_op(MlirOp {
        dialect: "arith".to_string(),
        op_name: "constant".to_string(),
        operands: Vec::new(),
        results: vec![(MlirValue::Ssa(99_999), MlirType::SI(64))],
        attributes: vec![("value".to_string(), MlirAttr::Int(99_999, MlirType::SI(64)))],
        regions: Vec::new(),
    });
    pre_existing_ids.insert(99_999);

    // In block 3, another assign_mut to slot0
    block3.push_op(MlirOp {
        dialect: "axiom".to_string(),
        op_name: "assign_mut".to_string(),
        operands: vec![MlirValue::Ssa(10_005), MlirValue::Ssa(99_999)],
        results: Vec::new(),
        attributes: Vec::new(),
        regions: Vec::new(),
    });
    module.body.push_block(block3);

    let max_pre_existing = *pre_existing_ids.iter().max().unwrap();
    assert_eq!(max_pre_existing, 99_999, "Pre-existing max SSA ID must be 99,999");

    // Execute One-Shot Bufferization
    let report = bufferize_module(&mut module).expect("Bufferization of stress module must succeed");

    // Verify reports:
    // var_mut in block0 (+1 stack mut)
    // assign_mut in block1 (+1 stack mut)
    // reuse in nested_region0 with 3 fields (+1 in-place reuse)
    // var_mut in deep_block (+1 stack mut)
    // assign_mut in block3 (+1 stack mut)
    // Total stack mutations = 4, Total in-place reuses = 1
    assert_eq!(report.stack_mutations, 4, "Expected exactly 4 stack mutations");
    assert_eq!(report.in_place_reuses, 1, "Expected exactly 1 in-place reuse");
    assert_eq!(report.heap_allocations, 0, "Zero heap allocations required");

    // Collect all SSA IDs post-bufferization
    let all_post_ids = collect_all_ssa_ids(&module);

    // Identify all newly generated SSA IDs
    let newly_generated: Vec<u32> = all_post_ids
        .iter()
        .copied()
        .filter(|id| !pre_existing_ids.contains(id))
        .collect();

    // Invariant 1: At least one new SSA ID was generated
    assert!(!newly_generated.is_empty(), "Bufferization must have synthesized constant SSA IDs");

    // Invariant 2: Strictly monotonic allocation - each newly generated ID must be strictly greater than max_pre_existing
    for &new_id in &newly_generated {
        assert!(
            new_id > max_pre_existing,
            "Collision or underflow detected: newly generated SSA ID {new_id} is <= max pre-existing ID {max_pre_existing}"
        );
    }

    // Invariant 3: Zero collisions across the entire module
    // We check that unique SSA IDs defined in operations are not duplicated.
    // Let's collect all defined SSA IDs (results and constant ops).
    let mut defined_ids = Vec::new();
    for block in &module.body.blocks {
        collect_defined_ids_in_block(block, &mut defined_ids);
    }
    let mut defined_set = HashSet::new();
    for &id in &defined_ids {
        assert!(
            defined_set.insert(id),
            "Fatal SSA ID Collision: ID {id} was defined more than once in the bufferized module!"
        );
    }

    // Invariant 4: New SSA IDs must be strictly monotonically increasing in the order of their appearance
    // The expected generated IDs should start at max_pre_existing + 1 = 100_000
    // and increment by 1 for every synthesized constant!
    let mut unique_generated_ordered = Vec::new();
    for &id in &defined_ids {
        if !pre_existing_ids.contains(&id) {
            unique_generated_ordered.push(id);
        }
    }

    assert_eq!(
        unique_generated_ordered.first().copied(),
        Some(100_000),
        "First generated SSA ID must be max_pre_existing + 1 = 100,000"
    );

    for window in unique_generated_ordered.windows(2) {
        assert_eq!(
            window[1],
            window[0] + 1,
            "SSA ID sequence must be strictly monotonically increasing without gaps: {} -> {}",
            window[0],
            window[1]
        );
    }
}

fn collect_defined_ids_in_block(block: &MlirBlock, out: &mut Vec<u32>) {
    for (arg_val, _) in &block.args {
        if let MlirValue::Ssa(id) = arg_val {
            out.push(*id);
        }
    }
    for op in &block.ops {
        for (res_val, _) in &op.results {
            if let MlirValue::Ssa(id) = res_val {
                out.push(*id);
            }
        }
        for region in &op.regions {
            for b in &region.blocks {
                collect_defined_ids_in_block(b, out);
            }
        }
    }
}

#[test]
fn test_bufferize_ssa_base_id_threshold_boundaries() {
    // Boundary 1: max SSA ID < 9000 (e.g. 500) -> next_const_id should start at 9001
    {
        let mut module = MlirModule::new("boundary_low");
        let mut block = MlirBlock::new("entry");
        block.push_op(MlirOp {
            dialect: "axiom".to_string(),
            op_name: "var_mut".to_string(),
            operands: vec![MlirValue::Ssa(500)],
            results: vec![(MlirValue::Ssa(501), MlirType::AxiomMut(Box::new(MlirType::SI(64))))],
            attributes: Vec::new(),
            regions: Vec::new(),
        });
        module.body.push_block(block);
        bufferize_module(&mut module).expect("Bufferize must succeed");

        let mut defined = Vec::new();
        collect_defined_ids_in_block(&module.body.blocks[0], &mut defined);
        let synthesized: Vec<u32> = defined.into_iter().filter(|&id| id != 501).collect();
        assert_eq!(synthesized, vec![9001], "For max_id < 9000, base ID must default to 9001");
    }

    // Boundary 2: max SSA ID exactly 9000 -> next_const_id should start at 9001
    {
        let mut module = MlirModule::new("boundary_exact_9000");
        let mut block = MlirBlock::new("entry");
        block.push_op(MlirOp {
            dialect: "axiom".to_string(),
            op_name: "var_mut".to_string(),
            operands: vec![MlirValue::Ssa(9000)],
            results: vec![(MlirValue::Ssa(9000), MlirType::AxiomMut(Box::new(MlirType::SI(64))))],
            attributes: Vec::new(),
            regions: Vec::new(),
        });
        module.body.push_block(block);
        bufferize_module(&mut module).expect("Bufferize must succeed");

        let mut defined = Vec::new();
        collect_defined_ids_in_block(&module.body.blocks[0], &mut defined);
        let synthesized: Vec<u32> = defined.into_iter().filter(|&id| id != 9000).collect();
        assert_eq!(synthesized, vec![9001], "For max_id == 9000, base ID must be 9001");
    }

    // Boundary 3: max SSA ID == 9005 -> next_const_id should start at 9006
    {
        let mut module = MlirModule::new("boundary_above_9000");
        let mut block = MlirBlock::new("entry");
        block.push_op(MlirOp {
            dialect: "axiom".to_string(),
            op_name: "var_mut".to_string(),
            operands: vec![MlirValue::Ssa(9005)],
            results: vec![(MlirValue::Ssa(9005), MlirType::AxiomMut(Box::new(MlirType::SI(64))))],
            attributes: Vec::new(),
            regions: Vec::new(),
        });
        module.body.push_block(block);
        bufferize_module(&mut module).expect("Bufferize must succeed");

        let mut defined = Vec::new();
        collect_defined_ids_in_block(&module.body.blocks[0], &mut defined);
        let synthesized: Vec<u32> = defined.into_iter().filter(|&id| id != 9005).collect();
        assert_eq!(synthesized, vec![9006], "For max_id == 9005, base ID must be 9006");
    }
}

#[test]
fn test_bufferize_empty_module() {
    let mut module = MlirModule::new("empty");
    let report = bufferize_module(&mut module).expect("Bufferize empty module must succeed");
    assert_eq!(report.stack_mutations, 0);
    assert_eq!(report.in_place_reuses, 0);
    assert_eq!(report.heap_allocations, 0);
}

#[test]
fn test_bufferize_ssa_high_volume_5000_operations() {
    let mut module = MlirModule::new("high_volume_5000");
    let mut block = MlirBlock::new("entry");

    // Pre-populate with initial value %50000
    block.args.push((MlirValue::Ssa(50_000), MlirType::SI(64)));

    // Create 5,000 var_mut and assign_mut pairs
    for i in 1..=2500 {
        let slot_id = 50_000 + i;
        block.push_op(MlirOp {
            dialect: "axiom".to_string(),
            op_name: "var_mut".to_string(),
            operands: vec![MlirValue::Ssa(50_000)],
            results: vec![(MlirValue::Ssa(slot_id), MlirType::AxiomMut(Box::new(MlirType::SI(64))))],
            attributes: Vec::new(),
            regions: Vec::new(),
        });
        block.push_op(MlirOp {
            dialect: "axiom".to_string(),
            op_name: "assign_mut".to_string(),
            operands: vec![MlirValue::Ssa(slot_id), MlirValue::Ssa(50_000)],
            results: Vec::new(),
            attributes: Vec::new(),
            regions: Vec::new(),
        });
    }

    module.body.push_block(block);

    let report = bufferize_module(&mut module).expect("High-volume bufferize must succeed");
    assert_eq!(report.stack_mutations, 5000);
    assert_eq!(report.heap_allocations, 0);

    let max_pre_existing = 50_000 + 2500; // 52,500
    let mut defined = Vec::new();
    collect_defined_ids_in_block(&module.body.blocks[0], &mut defined);

    let synthesized: Vec<u32> = defined
        .into_iter()
        .filter(|&id| id > max_pre_existing)
        .collect();

    // Exactly 5,000 constants should have been synthesized
    assert_eq!(synthesized.len(), 5000, "Must synthesize exactly 5,000 constants");

    // Strictly monotonic and sequential
    for (idx, &id) in synthesized.iter().enumerate() {
        assert_eq!(
            id,
            max_pre_existing + 1 + (idx as u32),
            "Synthesized ID at index {idx} must be sequential"
        );
    }
}

