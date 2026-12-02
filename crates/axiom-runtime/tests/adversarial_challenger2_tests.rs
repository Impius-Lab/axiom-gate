#![forbid(unsafe_code)]

//! Milestone P2-M3b Challenger 2 Adversarial Stress Test Suite
//! Comprehensive empirical testing for FbipHeap, LinearRegion, and WireInterpreter.

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_runtime::eval::{EvalError, Frame, RuntimeValue, WireInterpreter};
use axiom_runtime::heap::{CellSlot, FbipHeap, HeapAddr, HeapError};
use axiom_runtime::region::{LinearRegion, OomError, StaleHandleError};

/// Helper: builds full binary tree of given depth (N = 2^depth - 1 nodes).
fn build_full_tree(heap: &mut FbipHeap, depth: usize, id_counter: &mut i64) -> HeapAddr {
    let val = *id_counter;
    *id_counter += 1;

    if depth == 1 {
        heap.alloc_ctor(
            "Tree",
            vec![
                RuntimeValue::I64(val),
                RuntimeValue::U64(0),
                RuntimeValue::U64(0),
            ],
        )
    } else {
        let left = build_full_tree(heap, depth - 1, id_counter);
        let right = build_full_tree(heap, depth - 1, id_counter);
        heap.alloc_ctor(
            "Tree",
            vec![
                RuntimeValue::I64(val),
                RuntimeValue::HeapPtr(left),
                RuntimeValue::HeapPtr(right),
            ],
        )
    }
}

/// Helper: counts nodes in tree.
fn count_tree_nodes(heap: &FbipHeap, root: HeapAddr) -> usize {
    if root.0 == 0 {
        return 0;
    }
    match heap.get_cell(root) {
        Some(CellSlot::Occupied { fields, .. }) => {
            let left_addr = match fields[1] {
                RuntimeValue::HeapPtr(a) => a,
                RuntimeValue::U64(n) => HeapAddr(n as usize),
                _ => HeapAddr(0),
            };
            let right_addr = match fields[2] {
                RuntimeValue::HeapPtr(a) => a,
                RuntimeValue::U64(n) => HeapAddr(n as usize),
                _ => HeapAddr(0),
            };
            1 + count_tree_nodes(heap, left_addr) + count_tree_nodes(heap, right_addr)
        }
        _ => 0,
    }
}

/// Helper: builds a singly-linked list.
fn build_list(heap: &mut FbipHeap, values: &[i64]) -> HeapAddr {
    let mut current = HeapAddr(0);
    for &val in values.iter().rev() {
        current = heap.alloc_ctor(
            "Cons",
            vec![RuntimeValue::I64(val), RuntimeValue::HeapPtr(current)],
        );
    }
    current
}

/// Helper: collects values from singly-linked list.
fn collect_list(heap: &FbipHeap, mut head: HeapAddr) -> Vec<i64> {
    let mut result = Vec::new();
    while head.0 != 0 {
        match heap.get_cell(head) {
            Some(CellSlot::Occupied { fields, .. }) => {
                result.push(fields[0].as_i64().unwrap());
                head = match fields[1] {
                    RuntimeValue::HeapPtr(a) => a,
                    RuntimeValue::U64(n) => HeapAddr(n as usize),
                    _ => HeapAddr(0),
                };
            }
            _ => break,
        }
    }
    result
}

fn create_tree_module() -> WireModule {
    WireModule {
        hash: [0u8; 32],
        decls: vec![
            WireDecl::TypeDef {
                name: "Tree".into(),
                fields: vec![
                    ("val".into(), "i64".into()),
                    ("left".into(), "u64".into()),
                    ("right".into(), "u64".into()),
                ],
            },
            WireDecl::Func(WireFunc::new(
                "fuse_tree",
                vec!["t".into(), "delta".into()],
                "Tree",
                vec!["pure".into()],
                WireExpr::Gamma(
                    Box::new(WireExpr::Eq(
                        Box::new(WireExpr::Var(1)),
                        Box::new(WireExpr::ConstU64(0)),
                    )),
                    Box::new(WireExpr::ConstU64(0)),
                    Box::new(WireExpr::Let(
                        Box::new(WireExpr::Let(
                            Box::new(WireExpr::FieldAccess(
                                Box::new(WireExpr::Var(1)),
                                "left".into(),
                            )),
                            Box::new(WireExpr::Block(vec![WireExpr::Dup(0), WireExpr::Var(0)])),
                        )),
                        Box::new(WireExpr::Let(
                            Box::new(WireExpr::Let(
                                Box::new(WireExpr::FieldAccess(
                                    Box::new(WireExpr::Var(2)),
                                    "right".into(),
                                )),
                                Box::new(WireExpr::Block(vec![WireExpr::Dup(0), WireExpr::Var(0)])),
                            )),
                            Box::new(WireExpr::Let(
                                Box::new(WireExpr::Add(
                                    Box::new(WireExpr::FieldAccess(
                                        Box::new(WireExpr::Var(3)),
                                        "val".into(),
                                    )),
                                    Box::new(WireExpr::Var(2)),
                                )),
                                Box::new(WireExpr::Let(
                                    Box::new(WireExpr::DropReuse(4)),
                                    Box::new(WireExpr::Let(
                                        Box::new(WireExpr::Gamma(
                                            Box::new(WireExpr::Eq(
                                                Box::new(WireExpr::Var(3)),
                                                Box::new(WireExpr::ConstU64(0)),
                                            )),
                                            Box::new(WireExpr::ConstU64(0)),
                                            Box::new(WireExpr::Call(
                                                "fuse_tree".into(),
                                                vec![WireExpr::Var(3), WireExpr::Var(4)],
                                            )),
                                        )),
                                        Box::new(WireExpr::Let(
                                            Box::new(WireExpr::Gamma(
                                                Box::new(WireExpr::Eq(
                                                    Box::new(WireExpr::Var(3)),
                                                    Box::new(WireExpr::ConstU64(0)),
                                                )),
                                                Box::new(WireExpr::ConstU64(0)),
                                                Box::new(WireExpr::Call(
                                                    "fuse_tree".into(),
                                                    vec![WireExpr::Var(3), WireExpr::Var(5)],
                                                )),
                                            )),
                                            Box::new(WireExpr::Reuse(
                                                2,
                                                "Tree".into(),
                                                vec![
                                                    WireExpr::Var(3),
                                                    WireExpr::Var(1),
                                                    WireExpr::Var(0),
                                                ],
                                            )),
                                        )),
                                    )),
                                )),
                            )),
                        )),
                    )),
                ),
            )),
        ],
    }
}

// ---------------------------------------------------------------------------
// 1. Stress Test: Binary Tree Fusion at Scale (2,047 Nodes, Depth 11)
// ---------------------------------------------------------------------------

#[test]
fn test_challenge_tree_fusion_depth_11_2047_nodes() {
    let module = create_tree_module();
    let mut interpreter = WireInterpreter::new(&module);

    let mut counter = 1i64;
    let node_count = (1 << 11) - 1; // 2,047 nodes
    let root = build_full_tree(&mut interpreter.heap, 11, &mut counter);
    assert_eq!(count_tree_nodes(&interpreter.heap, root), node_count);
    assert_eq!(interpreter.heap.telemetry().heap_allocations, node_count);

    let (res_val, delta_tel) = interpreter
        .eval_func_with_telemetry(
            "fuse_tree",
            vec![RuntimeValue::HeapPtr(root), RuntimeValue::I64(50)],
        )
        .expect("fuse_tree on 2,047 nodes failed");

    // Strictly 0 heap allocations during traversal
    assert_eq!(
        delta_tel.heap_allocations, 0,
        "Tree fusion must perform 0 new heap allocations on 2,047 nodes"
    );
    // Exactly 2,047 in-place reuses
    assert_eq!(
        delta_tel.in_place_reuses, node_count,
        "Tree fusion must perform exactly 2,047 in-place reuses"
    );
    // Root pointer identity
    let res_addr = res_val.as_heap_ptr().unwrap();
    assert_eq!(res_addr, root, "Root address must be preserved in-place");

    // Root value check: initial 1 + 50 = 51
    if let Some(CellSlot::Occupied { fields, .. }) = interpreter.heap.get_cell(res_addr) {
        assert_eq!(fields[0], RuntimeValue::I64(51));
    } else {
        panic!("Root cell not occupied");
    }

    // Clean drop
    interpreter.heap.drop(root);
    assert_eq!(interpreter.heap.telemetry().current_live_cells, 0);
    assert!(interpreter.heap.assert_no_leaks().is_ok());
}

// ---------------------------------------------------------------------------
// 2. Challenge: Mixed-RC Subtree Fusion (Perceus COW & Reuse Boundary)
// ---------------------------------------------------------------------------

#[test]
fn test_challenge_mixed_rc_tree_cow_and_reuse() {
    let module = create_tree_module();
    let mut interpreter = WireInterpreter::new(&module);

    // Build a 7-node tree (depth 3)
    let mut counter = 1i64;
    let root = build_full_tree(&mut interpreter.heap, 3, &mut counter);

    // Get the left child of root
    let left_child = match interpreter.heap.get_cell(root).unwrap() {
        CellSlot::Occupied { fields, .. } => fields[1].as_heap_ptr().unwrap(),
        _ => unreachable!(),
    };
    let right_child = match interpreter.heap.get_cell(root).unwrap() {
        CellSlot::Occupied { fields, .. } => fields[2].as_heap_ptr().unwrap(),
        _ => unreachable!(),
    };

    // Share ONLY the left subtree via dup: RC(left) becomes 2
    interpreter.heap.dup(left_child);
    assert_eq!(interpreter.heap.get_rc(root), 1);
    assert_eq!(interpreter.heap.get_rc(left_child), 2);
    assert_eq!(interpreter.heap.get_rc(right_child), 1);

    // Run fusion
    let (res_val, delta_tel) = interpreter
        .eval_func_with_telemetry(
            "fuse_tree",
            vec![RuntimeValue::HeapPtr(root), RuntimeValue::I64(5)],
        )
        .expect("Mixed-RC fusion failed");

    let res_addr = res_val.as_heap_ptr().unwrap();

    // Since root was unique (RC == 1), root itself is reused in place!
    assert_eq!(
        res_addr, root,
        "Root was unique and must be reused in-place!"
    );

    // The left subtree was shared (RC == 2), so it MUST trigger COW fallback allocations
    assert!(
        delta_tel.heap_allocations >= 1,
        "Shared left subtree must trigger COW allocation"
    );

    // Inspect new children of root
    let (new_left, new_right) = match interpreter.heap.get_cell(res_addr).unwrap() {
        CellSlot::Occupied { fields, .. } => (
            fields[1].as_heap_ptr().unwrap(),
            fields[2].as_heap_ptr().unwrap(),
        ),
        _ => unreachable!(),
    };

    // Left child was shared: COW produced a new address
    assert_ne!(
        new_left, left_child,
        "COW must allocate a fresh address for shared left child"
    );

    // Right child was unique: reused in-place
    assert_eq!(
        new_right, right_child,
        "Unique right child must be reused in-place"
    );

    // Original left child is preserved with RC decremented back to 1
    assert_eq!(interpreter.heap.get_rc(left_child), 1);

    // Clean up all
    interpreter.heap.drop(res_addr);
    interpreter.heap.drop(left_child);
    assert_eq!(interpreter.heap.telemetry().current_live_cells, 0);
    assert!(interpreter.heap.assert_no_leaks().is_ok());
}

// ---------------------------------------------------------------------------
// 3. Challenge: Quicksort on Adversarial Distributions (Zero Leaks)
// ---------------------------------------------------------------------------

fn partition_and_quicksort_fbip(heap: &mut FbipHeap, head: HeapAddr) -> HeapAddr {
    if head.0 == 0 {
        return HeapAddr::NULL;
    }

    // Single element check
    let (pivot, next_tail) = match heap.get_cell(head) {
        Some(CellSlot::Occupied { fields, .. }) => {
            let h = fields[0].as_i64().unwrap();
            let t = match fields[1] {
                RuntimeValue::HeapPtr(a) => a,
                RuntimeValue::U64(n) => HeapAddr(n as usize),
                _ => HeapAddr(0),
            };
            (h, t)
        }
        _ => return HeapAddr::NULL,
    };

    if next_tail.0 == 0 {
        return head; // Single element already sorted
    }

    // Perceus projection dup + drop_reuse on `head` before partitioning `next_tail`
    heap.dup(next_tail);
    let head_token = heap.drop_reuse(head);

    // Partition remaining elements around pivot
    let mut curr = next_tail;
    let mut less = HeapAddr::NULL;
    let mut greater = HeapAddr::NULL;

    while curr.0 != 0 {
        let (val, tail) = match heap.get_cell(curr) {
            Some(CellSlot::Occupied { fields, .. }) => {
                let v = fields[0].as_i64().unwrap();
                let t = match fields[1] {
                    RuntimeValue::HeapPtr(a) => a,
                    RuntimeValue::U64(n) => HeapAddr(n as usize),
                    _ => HeapAddr(0),
                };
                (v, t)
            }
            _ => break,
        };

        if !tail.is_null() {
            heap.dup(tail);
        }
        // FBIP drop_reuse and recycle cons cell
        let token = heap.drop_reuse(curr);
        if val < pivot {
            less = heap.reuse(
                token,
                "Cons",
                vec![RuntimeValue::I64(val), RuntimeValue::HeapPtr(less)],
            );
        } else {
            greater = heap.reuse(
                token,
                "Cons",
                vec![RuntimeValue::I64(val), RuntimeValue::HeapPtr(greater)],
            );
        }
        curr = tail;
    }

    // Recursively sort partitions
    let sorted_less = partition_and_quicksort_fbip(heap, less);
    let sorted_greater = partition_and_quicksort_fbip(heap, greater);

    // Reuse head (the pivot cons cell) to point to sorted_greater
    let pivot_cell = heap.reuse(
        head_token,
        "Cons",
        vec![
            RuntimeValue::I64(pivot),
            RuntimeValue::HeapPtr(sorted_greater),
        ],
    );

    // Append sorted_less to pivot_cell
    if sorted_less.0 == 0 {
        pivot_cell
    } else {
        // Find end of sorted_less and link pivot_cell
        let mut tail_ptr = sorted_less;
        while let Some(CellSlot::Occupied { fields, .. }) = heap.get_cell(tail_ptr) {
            let next = match fields[1] {
                RuntimeValue::HeapPtr(a) => a,
                RuntimeValue::U64(n) => HeapAddr(n as usize),
                _ => HeapAddr(0),
            };
            if next.0 == 0 {
                let _ = heap.get_field_mut(tail_ptr, 1).map(|f| {
                    *f = RuntimeValue::HeapPtr(pivot_cell);
                });
                break;
            }
            tail_ptr = next;
        }
        sorted_less
    }
}

#[test]
fn test_challenge_quicksort_adversarial_distributions() {
    let mut heap = FbipHeap::new();

    let datasets = vec![
        // Reverse sorted
        vec![50, 40, 30, 20, 10, 0, -10],
        // All identical elements
        vec![42, 42, 42, 42, 42],
        // Alternating
        vec![1, 100, 2, 99, 3, 98, 4, 97],
        // Single element
        vec![7],
        // Already sorted
        vec![1, 2, 3, 4, 5, 6, 7, 8, 9, 10],
    ];

    for dataset in datasets {
        let _initial_allocs = heap.telemetry().heap_allocations;
        let list = build_list(&mut heap, &dataset);
        let sorted = partition_and_quicksort_fbip(&mut heap, list);

        let result = collect_list(&heap, sorted);
        let mut expected = dataset.clone();
        expected.sort();
        assert_eq!(result, expected, "Dataset failed sorting: {dataset:?}");

        // Drop the sorted list
        heap.drop(sorted);
        assert_eq!(
            heap.telemetry().current_live_cells,
            0,
            "Quicksort leaked cells on dataset: {dataset:?}"
        );
        assert!(heap.assert_no_leaks().is_ok());
    }
}

// ---------------------------------------------------------------------------
// 4. Challenge: Error Robustness & Slot State Machine
// ---------------------------------------------------------------------------

#[test]
fn test_challenge_error_robustness_state_machine() {
    let mut heap = FbipHeap::new();

    // 1. Invalid address checks
    assert_eq!(
        heap.try_dup(HeapAddr(9999)),
        Err(HeapError::InvalidAddress(9999))
    );
    assert_eq!(
        heap.try_drop_reuse(HeapAddr(9999)),
        Err(HeapError::InvalidAddress(9999))
    );
    assert_eq!(
        heap.try_get_rc(HeapAddr(9999)),
        Err(HeapError::InvalidAddress(9999))
    );
    assert_eq!(
        heap.try_reuse(
            Some(axiom_runtime::heap::ReuseToken(HeapAddr(9999))),
            "A",
            vec![]
        ),
        Err(HeapError::InvalidAddress(9999))
    );

    // 2. Double reuse detection
    let cell = heap.alloc_ctor("Node", vec![RuntimeValue::I64(1), RuntimeValue::I64(2)]);
    let token = heap.try_drop_reuse(cell).unwrap().unwrap();

    let reused = heap
        .try_reuse(
            Some(token),
            "Node",
            vec![RuntimeValue::I64(10), RuntimeValue::I64(20)],
        )
        .expect("First reuse must succeed");
    assert_eq!(reused, cell);

    // Second reuse on same token must error with DoubleReuse
    let double_err = heap.try_reuse(
        Some(token),
        "Node",
        vec![RuntimeValue::I64(30), RuntimeValue::I64(40)],
    );
    assert_eq!(double_err, Err(HeapError::DoubleReuse(cell)));

    // 3. Layout mismatch
    let cell2 = heap.alloc_ctor("Node", vec![RuntimeValue::I64(1), RuntimeValue::I64(2)]);
    let token2 = heap.try_drop_reuse(cell2).unwrap().unwrap();

    // Try reusing with 1 field instead of 2
    let mismatch_err = heap.try_reuse(Some(token2), "Node", vec![RuntimeValue::I64(100)]);
    assert_eq!(
        mismatch_err,
        Err(HeapError::LayoutMismatch {
            addr: cell2,
            ctor: "Node".into(),
            expected: 2,
            actual: 1
        })
    );

    // 4. Use-after-free trapping
    heap.drop(cell); // Drop the reused cell
    assert_eq!(heap.try_dup(cell), Err(HeapError::UseAfterFree(cell)));
    assert_eq!(
        heap.try_drop_reuse(cell),
        Err(HeapError::UseAfterFree(cell))
    );
    assert_eq!(heap.try_get_rc(cell), Err(HeapError::UseAfterFree(cell)));
    assert_eq!(
        heap.get_occupied(cell),
        Err(HeapError::UseAfterFree(cell))
    );

    // 5. Field out of bounds
    let cell3 = heap.alloc_ctor("Pair", vec![RuntimeValue::I64(1), RuntimeValue::I64(2)]);
    assert_eq!(
        heap.get_field(cell3, 5),
        Err(HeapError::FieldOutOfBounds {
            addr: cell3,
            ctor: "Pair".into(),
            field_idx: 5,
            field_count: 2
        })
    );
    assert_eq!(
        heap.get_field_mut(cell3, 5),
        Err(HeapError::FieldOutOfBounds {
            addr: cell3,
            ctor: "Pair".into(),
            field_idx: 5,
            field_count: 2
        })
    );

    // Clean up
    heap.reclaim_abandoned_reserved();
    heap.drop(cell3);
    assert_eq!(heap.telemetry().current_live_cells, 0);
    assert!(heap.assert_no_leaks().is_ok());
}

// ---------------------------------------------------------------------------
// 5. Challenge: Free List LIFO Recycling and Slot Integrity
// ---------------------------------------------------------------------------

#[test]
fn test_challenge_free_list_lifo_recycling_and_integrity() {
    let mut heap = FbipHeap::new();

    // Allocate 30 cells with distinct integer values
    let mut addrs = Vec::new();
    for i in 0..30 {
        addrs.push(heap.alloc_ctor("Cell", vec![RuntimeValue::I64(i)]));
    }
    assert_eq!(heap.telemetry().current_live_cells, 30);

    // Drop all even-indexed cells (indices 0, 2, 4, ..., 28) = 15 cells
    for i in (0..30).step_by(2) {
        heap.drop(addrs[i]);
    }
    assert_eq!(heap.telemetry().current_live_cells, 15);

    // Allocate 15 new cells: should recycle the freed slots in LIFO order
    let mut recycled_addrs = Vec::new();
    for i in 0..15 {
        recycled_addrs.push(heap.alloc_ctor("Recycled", vec![RuntimeValue::I64(1000 + i)]));
    }
    assert_eq!(heap.telemetry().current_live_cells, 30);

    // Verify all recycled addresses came from the freed even indices
    for addr in &recycled_addrs {
        assert!(
            addrs.iter().step_by(2).any(|&orig| orig == *addr),
            "Recycled addr {addr:?} must be one of the freed slots"
        );
    }

    // Verify the untouched odd-indexed cells are 100% intact and uncorrupted
    for i in (1..30).step_by(2) {
        let (ctor, fields) = heap.get_occupied(addrs[i]).unwrap();
        assert_eq!(ctor, "Cell");
        assert_eq!(fields[0], RuntimeValue::I64(i as i64));
    }

    // Drop everything and assert no leaks
    for i in (1..30).step_by(2) {
        heap.drop(addrs[i]);
    }
    for addr in recycled_addrs {
        heap.drop(addr);
    }
    assert_eq!(heap.telemetry().current_live_cells, 0);
    assert!(heap.assert_no_leaks().is_ok());
}

// ---------------------------------------------------------------------------
// 6. Challenge: Abandoned Reserved Slots Sweep
// ---------------------------------------------------------------------------

#[test]
fn test_challenge_abandoned_reserved_slots_reclamation() {
    let mut heap = FbipHeap::new();

    let a = heap.alloc_ctor("A", vec![RuntimeValue::I64(1)]);
    let b = heap.alloc_ctor("B", vec![RuntimeValue::I64(2)]);
    let c = heap.alloc_ctor("C", vec![RuntimeValue::I64(3)]);

    // Reserve a and b for reuse
    let _ = heap.drop_reuse(a);
    let _ = heap.drop_reuse(b);

    // Without reuse, assert_no_leaks detects them as leaks
    assert!(heap.assert_no_leaks().is_err());

    // Reclaim abandoned
    let reclaimed = heap.reclaim_abandoned_reserved();
    assert_eq!(reclaimed, 2);

    // Now drop c
    heap.drop(c);
    assert_eq!(heap.telemetry().current_live_cells, 0);
    assert!(heap.assert_no_leaks().is_ok());
}

// ---------------------------------------------------------------------------
// 7. Challenge: Deep Inductive Structures (100,000-Node Iterative Drop)
// ---------------------------------------------------------------------------

#[test]
fn test_challenge_deep_inductive_structures_100k_nodes() {
    let mut heap = FbipHeap::new();
    let n = 100_000;

    let mut head = HeapAddr::NULL;
    for i in 0..n {
        head = heap.alloc_ctor(
            "Cons",
            vec![RuntimeValue::I64(i), RuntimeValue::HeapPtr(head)],
        );
    }
    assert_eq!(heap.telemetry().current_live_cells, n as usize);

    // Dropping a 100,000-element list must not stack-overflow the native call stack
    heap.drop(head);

    assert_eq!(heap.telemetry().current_live_cells, 0);
    assert!(heap.assert_no_leaks().is_ok());
}

// ---------------------------------------------------------------------------
// 8. Challenge: LinearRegion Adversarial Boundaries
// ---------------------------------------------------------------------------

#[test]
fn test_challenge_linear_region_adversarial_boundaries() {
    let mut region = LinearRegion::new(1024);

    // 1. Zero-byte allocation
    let zero_slice = region.alloc(0, 8).expect("Zero-byte alloc succeeds");
    assert_eq!(zero_slice.len(), 0);

    // 2. Invalid alignment (0, 3, 5)
    assert_eq!(
        region.alloc(16, 0),
        Err(OomError::InvalidAlignment { align: 0 })
    );
    assert_eq!(
        region.alloc(16, 3),
        Err(OomError::InvalidAlignment { align: 3 })
    );
    assert_eq!(
        region.alloc(16, 5),
        Err(OomError::InvalidAlignment { align: 5 })
    );

    // 3. Out of memory
    assert_eq!(
        region.alloc(2000, 8),
        Err(OomError::OutOfMemory {
            size: 2000,
            align: 8,
            available: 1024,
            bump: 0,
            capacity: 1024
        })
    );

    // 4. Stale handle detection across multiple generation increments
    let mark1 = region.mark();
    let slice1 = region.alloc(64, 8).unwrap();
    region.rollback(mark1).unwrap();

    let mark2 = region.mark();
    let slice2 = region.alloc(64, 8).unwrap();
    region.rollback(mark2).unwrap();

    // Slice 1 has generation 0, current is 2
    assert_eq!(
        region.get(&slice1),
        Err(StaleHandleError::StaleGeneration {
            handle_generation: 0,
            current_generation: 2
        })
    );
    // Slice 2 has generation 1, current is 2
    assert_eq!(
        region.get(&slice2),
        Err(StaleHandleError::StaleGeneration {
            handle_generation: 1,
            current_generation: 2
        })
    );
}

// ---------------------------------------------------------------------------
// 9. Challenge: WireInterpreter Guardrails & Error Trapping
// ---------------------------------------------------------------------------

#[test]
fn test_challenge_wire_interpreter_guardrails() {
    let module = WireModule {
        hash: [0u8; 32],
        decls: vec![
            WireDecl::Func(WireFunc::new(
                "recurse",
                vec!["n".into()],
                "i64",
                vec![],
                WireExpr::Call(
                    "recurse".into(),
                    vec![WireExpr::Add(
                        Box::new(WireExpr::Var(0)),
                        Box::new(WireExpr::ConstI64(1)),
                    )],
                ),
            )),
        ],
    };
    let module_ref: &'static WireModule = Box::leak(Box::new(module));

    let mut interpreter = WireInterpreter::new(module_ref);
    let mut frame = Frame::new();

    // 1. Division by zero
    let div_zero = WireExpr::Binary(
        "/".into(),
        Box::new(WireExpr::ConstI64(10)),
        Box::new(WireExpr::ConstI64(0)),
    );
    assert_eq!(
        interpreter.eval_expr(&div_zero, &mut frame),
        Err(EvalError::DivisionByZero)
    );

    // 2. Modulo by zero
    let rem_zero = WireExpr::Binary(
        "%".into(),
        Box::new(WireExpr::ConstI64(10)),
        Box::new(WireExpr::ConstI64(0)),
    );
    assert_eq!(
        interpreter.eval_expr(&rem_zero, &mut frame),
        Err(EvalError::DivisionByZero)
    );

    // 3. Unbound variable
    let unbound = WireExpr::Var(50);
    assert_eq!(
        interpreter.eval_expr(&unbound, &mut frame),
        Err(EvalError::UnboundVariable {
            index: 50,
            depth: 0
        })
    );

    // 4. Undefined function
    assert_eq!(
        interpreter.eval_func("no_such_fn", vec![]),
        Err(EvalError::UndefinedFunction("no_such_fn".into()))
    );

    // 5. Arity mismatch
    assert_eq!(
        interpreter.eval_func("recurse", vec![]),
        Err(EvalError::ArityMismatch {
            func: "recurse".into(),
            expected: 1,
            found: 0
        })
    );

    // 6. Stack overflow guardrail:
    // With DEFAULT_MAX_STACK_DEPTH = 10,000, 10,000 debug frames require ~32MB native stack.
    let handle = std::thread::Builder::new()
        .name("stack_overflow_tester".into())
        .stack_size(32 * 1024 * 1024)
        .spawn(move || {
            let res = interpreter.eval_func("recurse", vec![RuntimeValue::I64(0)]);
            assert_eq!(
                res,
                Err(EvalError::StackOverflow { limit: 10_000 }),
                "Expected StackOverflow at 10,000 frames, got: {res:?}"
            );
        })
        .unwrap();
    handle.join().expect("Thread should not panic");

    // 7. Loop limit exceeded
    let mut frame2 = Frame::new();
    let mut interpreter2 = WireInterpreter::new(module_ref);
    let inf_loop = WireExpr::DialectOp {
        dialect: "core".into(),
        op: "theta".into(),
        args: vec![
            WireExpr::ConstI64(0),    // init
            WireExpr::ConstBool(true), // cond: always true!
            WireExpr::Add(             // step: i + 1
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::ConstI64(1)),
            ),
        ],
        attrs: vec![],
    };
    let res_loop = interpreter2.eval_expr(&inf_loop, &mut frame2);
    assert!(
        matches!(res_loop, Err(EvalError::LoopLimitExceeded { .. })),
        "Expected LoopLimitExceeded, got: {res_loop:?}"
    );
}
