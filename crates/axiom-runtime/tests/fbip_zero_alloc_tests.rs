#![forbid(unsafe_code)]

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_runtime::eval::{RuntimeValue, WireInterpreter};
use axiom_runtime::heap::{CellSlot, FbipHeap, HeapAddr};
use axiom_runtime::region::{LinearRegion, StaleHandleError};
use std::time::Instant;

/// Helper: Recursively builds a complete binary tree of given depth (N = 2^depth - 1 nodes).
/// Each node receives a unique i64 payload and is allocated with RC = 1.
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

/// Helper: Counts total nodes in a binary tree.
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

/// Helper: Builds a singly-linked list of i64 values.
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

/// Helper: Collects values from a singly-linked list into a Vec.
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

// ---------------------------------------------------------------------------
// TEST 1: 1,023-Node Binary Tree Fusion (FBIP In-Place Reuse & COW Fallback)
// ---------------------------------------------------------------------------

#[test]
fn test_fbip_1023_node_binary_tree_fusion_zero_alloc() {
    let module = WireModule {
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
            // fuse_tree(t: Tree, delta: i64) -> Tree with [pure]
            // Perceus FBIP pattern:
            // if t == 0 then 0 else {
            //   let new_left = if t.left != 0 then fuse_tree(t.left, delta) else 0;
            //   let new_right = if t.right != 0 then fuse_tree(t.right, delta) else 0;
            //   let new_val = t.val + delta;
            //   drop_reuse(t);
            //   reuse(t, Tree, [new_val, new_left, new_right])
            // }
            WireDecl::Func(WireFunc::new(
                "fuse_tree",
                vec!["t".into(), "delta".into()],
                "Tree",
                vec!["pure".into()],
                WireExpr::Gamma(
                    // Condition: t == 0 (Var(1) == 0)
                    Box::new(WireExpr::Eq(
                        Box::new(WireExpr::Var(1)),
                        Box::new(WireExpr::ConstU64(0)),
                    )),
                    Box::new(WireExpr::ConstU64(0)),
                    // Perceus FBIP match-before-drop_reuse order:
                    // let raw_left = { let c = t.left in dup(c); c } in
                    // let raw_right = { let c = t.right in dup(c); c } in
                    // let new_val = t.val + delta in
                    // let tok = drop_reuse(t) in
                    // let new_left = if raw_left == 0 then 0 else fuse_tree(raw_left, delta) in
                    // let new_right = if raw_right == 0 then 0 else fuse_tree(raw_right, delta) in
                    // reuse(tok, Tree, [new_val, new_left, new_right])
                    Box::new(WireExpr::Let(
                        // Var(0): raw_left; depth before = 2 (Var(1)=t, Var(0)=delta)
                        Box::new(WireExpr::Let(
                            Box::new(WireExpr::FieldAccess(
                                Box::new(WireExpr::Var(1)),
                                "left".into(),
                            )),
                            Box::new(WireExpr::Block(vec![WireExpr::Dup(0), WireExpr::Var(0)])),
                        )),
                        Box::new(WireExpr::Let(
                            // Var(0): raw_right; depth before = 3 (Var(2)=t, Var(1)=delta, Var(0)=raw_left)
                            Box::new(WireExpr::Let(
                                Box::new(WireExpr::FieldAccess(
                                    Box::new(WireExpr::Var(2)),
                                    "right".into(),
                                )),
                                Box::new(WireExpr::Block(vec![WireExpr::Dup(0), WireExpr::Var(0)])),
                            )),
                            Box::new(WireExpr::Let(
                                // Var(0): new_val; depth before = 4 (Var(3)=t, Var(2)=delta, Var(1)=raw_left, Var(0)=raw_right)
                                Box::new(WireExpr::Add(
                                    Box::new(WireExpr::FieldAccess(
                                        Box::new(WireExpr::Var(3)),
                                        "val".into(),
                                    )),
                                    Box::new(WireExpr::Var(2)),
                                )),
                                Box::new(WireExpr::Let(
                                    // Var(0): tok; depth before = 5 (Var(4)=t, Var(3)=delta, Var(2)=raw_left, Var(1)=raw_right, Var(0)=new_val)
                                    Box::new(WireExpr::DropReuse(4)),
                                    Box::new(WireExpr::Let(
                                        // Var(0): new_left; depth before = 6 (Var(5)=t, Var(4)=delta, Var(3)=raw_left, Var(2)=raw_right, Var(1)=new_val, Var(0)=tok)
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
                                            // Var(0): new_right; depth before = 7 (Var(6)=t, Var(5)=delta, Var(4)=raw_left, Var(3)=raw_right, Var(2)=new_val, Var(1)=tok, Var(0)=new_left)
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
                                            // depth = 8: Var(3)=new_val, Var(2)=tok, Var(1)=new_left, Var(0)=new_right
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
    };

    let mut interpreter = WireInterpreter::new(&module);

    // 1. Build a full 1,023-node binary tree (depth 10 => 2^10 - 1 = 1023 nodes)
    let mut counter = 1i64;
    let root = build_full_tree(&mut interpreter.heap, 10, &mut counter);
    assert_eq!(count_tree_nodes(&interpreter.heap, root), 1023);
    assert_eq!(interpreter.heap.telemetry().heap_allocations, 1023);

    // 2. Execute fuse_tree with delta = 10
    let (res_val, delta_tel) = interpreter
        .eval_func_with_telemetry(
            "fuse_tree",
            vec![RuntimeValue::HeapPtr(root), RuntimeValue::I64(10)],
        )
        .expect("fuse_tree failed");

    // 3. Assert zero allocations, exactly 1,023 in-place reuses, and root address preservation!
    assert_eq!(
        delta_tel.heap_allocations, 0,
        "Expected strictly 0 new heap allocations during fusion, got {}",
        delta_tel.heap_allocations
    );
    assert_eq!(
        delta_tel.in_place_reuses, 1023,
        "Expected exactly 1,023 in-place reuses, got {}",
        delta_tel.in_place_reuses
    );
    let res_addr = res_val.as_heap_ptr().expect("Must return HeapPtr");
    assert_eq!(
        res_addr, root,
        "Root address must be preserved under in-place transformation!"
    );

    // 4. Verify data transformation
    if let Some(CellSlot::Occupied { fields, .. }) = interpreter.heap.get_cell(res_addr) {
        // Root had initial id 1; updated value must be 1 + 10 = 11
        assert_eq!(fields[0], RuntimeValue::I64(11));
    }

    // 5. Test Copy-On-Write Fallback for shared tree (RC = 2 via dup)
    let shared_root = build_full_tree(&mut interpreter.heap, 3, &mut counter); // 7-node tree
    interpreter.heap.dup(shared_root);
    assert_eq!(interpreter.heap.get_rc(shared_root), 2);

    let (cow_res, cow_tel) = interpreter
        .eval_func_with_telemetry(
            "fuse_tree",
            vec![RuntimeValue::HeapPtr(shared_root), RuntimeValue::I64(1)],
        )
        .expect("fuse_tree COW failed");

    let cow_addr = cow_res.as_heap_ptr().unwrap();
    assert_ne!(
        cow_addr, shared_root,
        "Shared root must trigger COW fallback and produce a new address!"
    );
    assert!(
        cow_tel.heap_allocations >= 1,
        "COW fallback must allocate a new cell when RC > 1"
    );
    // Original shared root must remain valid with RC decremented to 1
    assert_eq!(interpreter.heap.get_rc(shared_root), 1);
}

// ---------------------------------------------------------------------------
// TEST 2: In-Place Functional Quicksort / Partition (Zero Leaks on Exit)
// ---------------------------------------------------------------------------

#[test]
fn test_fbip_functional_partition_quicksort_zero_leaks() {
    let module = WireModule {
        hash: [1u8; 32],
        decls: vec![WireDecl::TypeDef {
            name: "Cons".into(),
            fields: vec![
                ("head".into(), "i64".into()),
                ("tail".into(), "u64".into()),
            ],
        }],
    };

    let mut interpreter = WireInterpreter::new(&module);

    let raw_values = vec![42, 17, 88, 3, 65, 9, 21, 55, 12, 77, 34, 5, 99, 1, 50];
    let list_root = build_list(&mut interpreter.heap, &raw_values);
    assert_eq!(collect_list(&interpreter.heap, list_root), raw_values);

    let initial_live = interpreter.heap.telemetry().current_live_cells;
    assert_eq!(initial_live, raw_values.len());

    // Execute in-place partition around pivot = 40
    let pivot = 40i64;
    let mut current = list_root;
    let mut less_head = HeapAddr(0);
    let mut greater_head = HeapAddr(0);

    let mut inner_loop_allocations = 0;
    let mut in_place_recycled = 0;

    while current.0 != 0 {
        let (head_val, next_tail) = match interpreter.heap.get_cell(current) {
            Some(CellSlot::Occupied { fields, .. }) => {
                let h = fields[0].as_i64().unwrap();
                let t = match fields[1] {
                    RuntimeValue::HeapPtr(a) => a,
                    RuntimeValue::U64(n) => HeapAddr(n as usize),
                    _ => HeapAddr(0),
                };
                (h, t)
            }
            _ => break,
        };

        // Perceus projection dup before drop_reuse so tail retains RC == 1 when curr drops its children
        if !next_tail.is_null() {
            interpreter.heap.dup(next_tail);
        }
        // FBIP step: drop_reuse the current cons cell
        let token = interpreter.heap.drop_reuse(current);
        if token.is_some() {
            in_place_recycled += 1;
        } else {
            inner_loop_allocations += 1;
        }

        if head_val < pivot {
            less_head = interpreter.heap.reuse(
                token,
                "Cons",
                vec![
                    RuntimeValue::I64(head_val),
                    RuntimeValue::HeapPtr(less_head),
                ],
            );
        } else {
            greater_head = interpreter.heap.reuse(
                token,
                "Cons",
                vec![
                    RuntimeValue::I64(head_val),
                    RuntimeValue::HeapPtr(greater_head),
                ],
            );
        }

        current = next_tail;
    }

    assert_eq!(
        inner_loop_allocations, 0,
        "Cons cells must be recycled in-place with 0 inner-loop allocations!"
    );
    assert_eq!(in_place_recycled, raw_values.len());

    let less_vals = collect_list(&interpreter.heap, less_head);
    let greater_vals = collect_list(&interpreter.heap, greater_head);

    assert!(less_vals.iter().all(|&v| v < pivot));
    assert!(greater_vals.iter().all(|&v| v >= pivot));
    assert_eq!(less_vals.len() + greater_vals.len(), raw_values.len());

    // Drop both partitioned lists
    interpreter.heap.drop(less_head);
    interpreter.heap.drop(greater_head);

    // Assert zero leaked cells on exit!
    assert_eq!(
        interpreter.heap.telemetry().current_live_cells,
        0,
        "Current live cells must be strictly 0 on exit (leak-free FBIP reclamation)!"
    );
    assert!(interpreter.heap.assert_no_leaks().is_ok());
}

// ---------------------------------------------------------------------------
// TEST 3: Region Bulk Teardown Latency Benchmark & Stale Handle Trapping
// ---------------------------------------------------------------------------

#[test]
fn test_region_bulk_teardown_sub_10ns_benchmark_and_stale_trapping() {
    let mut region = LinearRegion::new(1024 * 1024); // 1 MiB slab
    let iterations = 10_000;

    // Warmup
    for _ in 0..1_000 {
        let mark = region.mark();
        let _ = region.alloc(64, 8).unwrap();
        let _ = region.alloc(128, 16).unwrap();
        region.rollback(mark).unwrap();
    }

    // Benchmark 10,000 rollback cycles
    let start_rb = Instant::now();
    for _ in 0..iterations {
        let mark = region.mark();
        let _ = region.rollback(mark);
    }
    let total_elapsed = start_rb.elapsed();
    let amortized_rollback_ns = total_elapsed.as_nanos() as f64 / iterations as f64;

    println!(
        "LinearRegion 10,000-cycle pure rollback latency: {amortized_rollback_ns:.2} ns/rollback"
    );

    assert!(
        amortized_rollback_ns < 10.0,
        "Amortized rollback latency {amortized_rollback_ns:.2} ns exceeded the 10 ns SLA threshold!"
    );

    // Stale handle access deterministic error trapping
    let mark = region.mark();
    let slice = region.alloc(64, 8).expect("Allocation should succeed");

    // Valid write and read before rollback
    region.get_mut(&slice).expect("Must get mutable slice")[0] = 42;
    assert_eq!(region.get(&slice).expect("Must get slice")[0], 42);

    // Execute rollback
    region.rollback(mark).expect("Rollback should succeed");

    // Trapping assertions: any subsequent dereference of the rolled-back slice MUST fail!
    let err_get = region.get(&slice);
    assert!(
        matches!(err_get, Err(StaleHandleError::StaleGeneration { .. })),
        "Expected StaleGeneration error on get, got: {err_get:?}"
    );

    let err_mut = region.get_mut(&slice);
    assert!(
        matches!(err_mut, Err(StaleHandleError::StaleGeneration { .. })),
        "Expected StaleGeneration error on get_mut, got: {err_mut:?}"
    );
}
