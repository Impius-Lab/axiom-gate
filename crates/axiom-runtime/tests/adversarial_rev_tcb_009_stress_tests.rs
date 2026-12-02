#![forbid(unsafe_code)]
#![allow(clippy::uninlined_format_args)]

use axiom_runtime::region::{
    ArenaSlice, LinearRegion, OomError, RegionError, RegionMark, StaleHandleError,
};

// -----------------------------------------------------------------------------
// Test 1: Multi-level Nested Marks (Levels 0..5), Interleaved Allocations,
// Inner Rollbacks leaving Outer Slices Accessible, Reallocations in Inner Scopes
// Isolated, and Subsequent Outer Mark Rollbacks Succeeding.
// -----------------------------------------------------------------------------
#[test]
fn test_multi_level_nested_marks_0_to_5_interleaved_allocations_and_isolation() {
    let mut region = LinearRegion::new(65536);

    // Level 0
    let m0 = region.mark();
    let s0 = region
        .alloc_bytes(b"Level 0 Root Payload: ABCDEFGHIJKLMNOPQRSTUVWXYZ", 8)
        .expect("Alloc L0");
    let bump_after_l0 = region.used_bytes();

    // Level 1
    let m1 = region.mark();
    let s1 = region
        .alloc_bytes(b"Level 1 Scope Data: 1234567890", 8)
        .expect("Alloc L1");
    let bump_after_l1 = region.used_bytes();

    // Level 2
    let m2 = region.mark();
    let s2 = region
        .alloc_bytes(b"Level 2 Scope Data: !@#$%^&*()", 8)
        .expect("Alloc L2");
    let bump_after_l2 = region.used_bytes();

    // Level 3
    let m3 = region.mark();
    let s3 = region
        .alloc_bytes(b"Level 3 Scope Data: [nested array 3]", 8)
        .expect("Alloc L3");
    let bump_after_l3 = region.used_bytes();

    // Level 4
    let m4 = region.mark();
    let s4 = region
        .alloc_bytes(b"Level 4 Scope Data: {key: value 4}", 8)
        .expect("Alloc L4");
    let bump_after_l4 = region.used_bytes();

    // Level 5
    let m5 = region.mark();
    let s5 = region
        .alloc_bytes(b"Level 5 Deepest Temporary Scratch: 0xFF", 8)
        .expect("Alloc L5");

    // Verify all 6 levels active and readable simultaneously
    assert_eq!(region.get(&s0).unwrap(), b"Level 0 Root Payload: ABCDEFGHIJKLMNOPQRSTUVWXYZ");
    assert_eq!(region.get(&s1).unwrap(), b"Level 1 Scope Data: 1234567890");
    assert_eq!(region.get(&s2).unwrap(), b"Level 2 Scope Data: !@#$%^&*()");
    assert_eq!(region.get(&s3).unwrap(), b"Level 3 Scope Data: [nested array 3]");
    assert_eq!(region.get(&s4).unwrap(), b"Level 4 Scope Data: {key: value 4}");
    assert_eq!(region.get(&s5).unwrap(), b"Level 5 Deepest Temporary Scratch: 0xFF");

    // 1. Rollback Level 5
    region.rollback(m5).expect("Rollback L5 must succeed");
    assert_eq!(region.used_bytes(), bump_after_l4);

    // s5 must be stale
    assert!(region.get(&s5).is_err(), "s5 must be trapped as stale handle");

    // Outer slices s0..s4 MUST survive and remain bit-identical
    assert_eq!(region.get(&s0).unwrap(), b"Level 0 Root Payload: ABCDEFGHIJKLMNOPQRSTUVWXYZ");
    assert_eq!(region.get(&s1).unwrap(), b"Level 1 Scope Data: 1234567890");
    assert_eq!(region.get(&s2).unwrap(), b"Level 2 Scope Data: !@#$%^&*()");
    assert_eq!(region.get(&s3).unwrap(), b"Level 3 Scope Data: [nested array 3]");
    assert_eq!(region.get(&s4).unwrap(), b"Level 4 Scope Data: {key: value 4}");

    // 2. While in Level 4, reallocate memory (memory previously held by L5)
    let s4_realloc1 = region
        .alloc_bytes(b"Level 4 Reallocation Over Old L5", 8)
        .expect("Alloc s4_realloc1");
    let s4_realloc2 = region
        .alloc_bytes(b"Level 4 Second Reallocation", 8)
        .expect("Alloc s4_realloc2");

    // Write isolation verification: writing new data does NOT corrupt surviving s0..s4
    assert_eq!(region.get(&s0).unwrap(), b"Level 0 Root Payload: ABCDEFGHIJKLMNOPQRSTUVWXYZ");
    assert_eq!(region.get(&s1).unwrap(), b"Level 1 Scope Data: 1234567890");
    assert_eq!(region.get(&s2).unwrap(), b"Level 2 Scope Data: !@#$%^&*()");
    assert_eq!(region.get(&s3).unwrap(), b"Level 3 Scope Data: [nested array 3]");
    assert_eq!(region.get(&s4).unwrap(), b"Level 4 Scope Data: {key: value 4}");
    assert_eq!(region.get(&s4_realloc1).unwrap(), b"Level 4 Reallocation Over Old L5");
    assert_eq!(region.get(&s4_realloc2).unwrap(), b"Level 4 Second Reallocation");

    // 3. Rollback Level 4
    region.rollback(m4).expect("Rollback L4 must succeed");
    assert_eq!(region.used_bytes(), bump_after_l3);

    // s4, s4_realloc1, s4_realloc2 must be stale
    assert!(region.get(&s4).is_err());
    assert!(region.get(&s4_realloc1).is_err());
    assert!(region.get(&s4_realloc2).is_err());

    // Surviving outer slices s0..s3 MUST survive
    assert_eq!(region.get(&s0).unwrap(), b"Level 0 Root Payload: ABCDEFGHIJKLMNOPQRSTUVWXYZ");
    assert_eq!(region.get(&s1).unwrap(), b"Level 1 Scope Data: 1234567890");
    assert_eq!(region.get(&s2).unwrap(), b"Level 2 Scope Data: !@#$%^&*()");
    assert_eq!(region.get(&s3).unwrap(), b"Level 3 Scope Data: [nested array 3]");

    // 4. While in Level 3, allocate and take an inner mark then rollback inner mark
    let s3_realloc = region
        .alloc_bytes(b"Level 3 Additional Allocation", 8)
        .expect("Alloc s3_realloc");
    let m3_inner = region.mark();
    let s3_inner = region
        .alloc_bytes(b"Level 3 Transient Sub-Scope", 8)
        .expect("Alloc s3_inner");
    assert_eq!(region.get(&s3_inner).unwrap(), b"Level 3 Transient Sub-Scope");

    region.rollback(m3_inner).expect("Rollback m3_inner must succeed");
    assert!(region.get(&s3_inner).is_err());
    assert_eq!(region.get(&s3_realloc).unwrap(), b"Level 3 Additional Allocation");
    assert_eq!(region.get(&s3).unwrap(), b"Level 3 Scope Data: [nested array 3]");
    assert_eq!(region.get(&s2).unwrap(), b"Level 2 Scope Data: !@#$%^&*()");
    assert_eq!(region.get(&s1).unwrap(), b"Level 1 Scope Data: 1234567890");
    assert_eq!(region.get(&s0).unwrap(), b"Level 0 Root Payload: ABCDEFGHIJKLMNOPQRSTUVWXYZ");

    // 5. Subsequent outer mark rollbacks succeeding in reverse order
    region.rollback(m3).expect("Rollback L3 must succeed");
    assert_eq!(region.used_bytes(), bump_after_l2);
    assert!(region.get(&s3).is_err());
    assert!(region.get(&s3_realloc).is_err());
    assert_eq!(region.get(&s2).unwrap(), b"Level 2 Scope Data: !@#$%^&*()");
    assert_eq!(region.get(&s1).unwrap(), b"Level 1 Scope Data: 1234567890");
    assert_eq!(region.get(&s0).unwrap(), b"Level 0 Root Payload: ABCDEFGHIJKLMNOPQRSTUVWXYZ");

    region.rollback(m2).expect("Rollback L2 must succeed");
    assert_eq!(region.used_bytes(), bump_after_l1);
    assert!(region.get(&s2).is_err());
    assert_eq!(region.get(&s1).unwrap(), b"Level 1 Scope Data: 1234567890");
    assert_eq!(region.get(&s0).unwrap(), b"Level 0 Root Payload: ABCDEFGHIJKLMNOPQRSTUVWXYZ");

    region.rollback(m1).expect("Rollback L1 must succeed");
    assert_eq!(region.used_bytes(), bump_after_l0);
    assert!(region.get(&s1).is_err());
    assert_eq!(region.get(&s0).unwrap(), b"Level 0 Root Payload: ABCDEFGHIJKLMNOPQRSTUVWXYZ");

    region.rollback(m0).expect("Rollback L0 must succeed");
    assert_eq!(region.used_bytes(), 0);
    assert!(region.get(&s0).is_err());
}

// -----------------------------------------------------------------------------
// Test 2: Forged Marks and Boundary Attacks
// -----------------------------------------------------------------------------
#[test]
fn test_forged_marks_and_boundary_conditions() {
    let mut region = LinearRegion::new(1024);

    let m_valid = region.mark();
    let _s = region.alloc_bytes(b"data", 8).unwrap();
    let current_bump = region.used_bytes();
    let current_gen = m_valid.generation();

    // 1. Forged mark with generation > region.generation() (future generation)
    let forged_future_gen = RegionMark {
        offset: 0,
        generation: current_gen + 10,
        mark_id: 0,
    };
    match region.rollback(forged_future_gen) {
        Err(RegionError::StaleMark {
            mark_generation,
            current_generation,
        }) => {
            assert_eq!(mark_generation, current_gen + 10);
            assert_eq!(current_generation, current_gen);
        }
        other => panic!("Expected StaleMark for future generation, got {:?}", other),
    }

    // 2. Forged mark with offset > current_bump
    let forged_oversized_offset = RegionMark {
        offset: current_bump + 100,
        generation: current_gen,
        mark_id: 0,
    };
    match region.rollback(forged_oversized_offset) {
        Err(RegionError::InvalidRollbackOffset {
            offset,
            current_bump: b,
        }) => {
            assert_eq!(offset, current_bump + 100);
            assert_eq!(b, current_bump);
        }
        other => panic!("Expected InvalidRollbackOffset, got {:?}", other),
    }

    // 3. Forged mark with offset > capacity
    let forged_out_of_bounds = RegionMark {
        offset: 2048,
        generation: current_gen,
        mark_id: 0,
    };
    match region.rollback(forged_out_of_bounds) {
        Err(RegionError::InvalidRollbackOffset { .. }) | Err(RegionError::OutOfBounds { .. }) => {}
        other => panic!("Expected InvalidRollbackOffset/OutOfBounds, got {:?}", other),
    }

    // 4. Double rollback of same mark
    region.rollback(m_valid).expect("First rollback must succeed");
    match region.rollback(m_valid) {
        Err(RegionError::StaleMark { .. }) => {}
        other => panic!("Expected StaleMark on double rollback, got {:?}", other),
    }

    // 5. Out-of-order rollback: outer rollback then inner mark rollback
    let m_outer = region.mark();
    let _ = region.alloc_bytes(b"outer", 8).unwrap();
    let m_inner = region.mark();
    let _ = region.alloc_bytes(b"inner", 8).unwrap();

    // Outer rollback resets bump to m_outer.offset
    region.rollback(m_outer).expect("Outer rollback succeeds");

    // Attempting to rollback m_inner now: its offset exceeds current bump
    match region.rollback(m_inner) {
        Err(RegionError::InvalidRollbackOffset { .. }) | Err(RegionError::StaleMark { .. }) => {}
        other => panic!("Inner rollback after outer rollback must fail, got {:?}", other),
    }
}

// -----------------------------------------------------------------------------
// Test 3: Forged and Boundary ArenaSlice Handles
// -----------------------------------------------------------------------------
#[test]
fn test_forged_and_boundary_arena_slices() {
    let mut region = LinearRegion::new(1024);
    let s_valid = region.alloc_bytes(b"valid slice content", 8).unwrap();

    // 1. Forged slice with generation > current region generation
    let forged_gen = ArenaSlice {
        offset: s_valid.offset(),
        len: s_valid.len(),
        align: 8,
        generation: s_valid.generation() + 5,
    };
    assert_eq!(
        region.get(&forged_gen).unwrap_err(),
        StaleHandleError::StaleGeneration {
            handle_generation: s_valid.generation() + 5,
            current_generation: s_valid.generation(),
        }
    );

    // 2. Forged slice with offset + len > bump
    let forged_exceeds_bump = ArenaSlice {
        offset: s_valid.offset(),
        len: 1000,
        align: 8,
        generation: s_valid.generation(),
    };
    match region.get(&forged_exceeds_bump).unwrap_err() {
        StaleHandleError::ExceedsAllocatedBump { offset, end, bump } => {
            assert_eq!(offset, s_valid.offset());
            assert_eq!(end, s_valid.offset() + 1000);
            assert_eq!(bump, region.used_bytes());
        }
        other => panic!("Expected ExceedsAllocatedBump, got {:?}", other),
    }

    // 3. Forged slice with offset + len > capacity
    let forged_oob = ArenaSlice {
        offset: 1020,
        len: 100,
        align: 8,
        generation: s_valid.generation(),
    };
    match region.get(&forged_oob).unwrap_err() {
        StaleHandleError::ExceedsAllocatedBump { .. } | StaleHandleError::OutOfBounds { .. } => {}
        other => panic!("Expected ExceedsAllocatedBump/OutOfBounds, got {:?}", other),
    }

    // 4. Arithmetic overflow in slice handle (offset = usize::MAX, len = 10)
    let forged_overflow = ArenaSlice {
        offset: usize::MAX - 5,
        len: 10,
        align: 8,
        generation: s_valid.generation(),
    };
    match region.get(&forged_overflow).unwrap_err() {
        StaleHandleError::ArithmeticOverflow { offset, len } => {
            assert_eq!(offset, usize::MAX - 5);
            assert_eq!(len, 10);
        }
        other => panic!("Expected ArithmeticOverflow, got {:?}", other),
    }
}

// -----------------------------------------------------------------------------
// Test 4: Exact Capacity and Alignment Boundaries
// -----------------------------------------------------------------------------
#[test]
fn test_exact_capacity_and_alignment_boundaries() {
    let mut region = LinearRegion::new(128);
    let m0 = region.mark();

    // Allocate 64 bytes
    let s1 = region.alloc(64, 8).expect("Alloc 64");
    assert_eq!(s1.offset(), 0);
    assert_eq!(s1.len(), 64);

    let m = region.mark();

    // Allocate exactly 64 more bytes -> exact capacity 128
    let s2 = region.alloc(64, 8).expect("Alloc 64 to capacity");
    assert_eq!(s2.offset(), 64);
    assert_eq!(s2.len(), 64);
    assert_eq!(region.used_bytes(), 128);

    // 1 more byte must fail with OutOfMemory
    match region.alloc(1, 1) {
        Err(OomError::OutOfMemory {
            size,
            available,
            bump,
            capacity,
            ..
        }) => {
            assert_eq!(size, 1);
            assert_eq!(available, 0);
            assert_eq!(bump, 128);
            assert_eq!(capacity, 128);
        }
        other => panic!("Expected OutOfMemory, got {:?}", other),
    }

    // Rollback to mark (64)
    region.rollback(m).expect("Rollback to 64");
    assert_eq!(region.used_bytes(), 64);
    assert!(region.get(&s2).is_err());
    assert!(region.get(&s1).is_ok());

    // Large alignment padding near capacity: request 32 bytes with align 128
    // Next aligned offset for 128 is 128, 128 + 32 = 160 > 128 -> OOM
    match region.alloc(32, 128) {
        Err(OomError::OutOfMemory { .. }) => {}
        other => panic!("Expected OutOfMemory on alignment padding, got {:?}", other),
    }
    // Bump pointer must remain uncorrupted at 64
    assert_eq!(region.used_bytes(), 64);

    // Rollback to 0
    region.rollback(m0).expect("Rollback to 0");
    assert_eq!(region.used_bytes(), 0);
    assert!(region.get(&s1).is_err());
}

// -----------------------------------------------------------------------------
// Test 5: 1,000 Fuzz Cycles of Nested Marks, Allocations, and Rollbacks
// Tests memory invariants, zero corruption, and deterministic cleanup.
// -----------------------------------------------------------------------------
#[test]
fn test_1000_fuzz_cycles_nested_marks_and_slices() {
    let mut region = LinearRegion::new(128 * 1024);

    let mut mark_stack: Vec<(RegionMark, Vec<(ArenaSlice, u8)>)> = Vec::new();
    let mut prng_state: u64 = 0xDEADBEEFCAFEBABE;

    let mut next_rand = || {
        prng_state = prng_state.wrapping_mul(6364136223846793005).wrapping_add(1);
        prng_state
    };

    for _cycle in 0..1_000 {
        let action = next_rand() % 4;
        match action {
            0 if mark_stack.len() < 8 => {
                // Push mark
                let m = region.mark();
                mark_stack.push((m, Vec::new()));
            }
            1 if !mark_stack.is_empty() => {
                // Allocate in current scope
                let size = ((next_rand() % 128) + 1) as usize;
                let pattern = (next_rand() & 0xFF) as u8;
                let data = vec![pattern; size];
                if let Ok(slice) = region.alloc_bytes(&data, 8) {
                    mark_stack.last_mut().unwrap().1.push((slice, pattern));
                }
            }
            2 if !mark_stack.is_empty() => {
                // Rollback innermost scope
                let (m, popped_slices) = mark_stack.pop().unwrap();
                region.rollback(m).expect("Rollback innermost");

                // Verify all popped slices are now stale
                for (s, _) in popped_slices {
                    assert!(region.get(&s).is_err(), "Popped slice must be stale");
                }

                // Verify all remaining slices in outer scopes are still intact
                for (_, slices) in &mark_stack {
                    for (s, pat) in slices {
                        let bytes = region.get(s).expect("Outer slice must survive");
                        assert!(
                            bytes.iter().all(|b| *b == *pat),
                            "Surviving slice content corrupted"
                        );
                    }
                }
            }
            _ => {
                // Spot-check random surviving slice
                if !mark_stack.is_empty() {
                    let scope_idx = (next_rand() as usize) % mark_stack.len();
                    let slices = &mark_stack[scope_idx].1;
                    if !slices.is_empty() {
                        let slice_idx = (next_rand() as usize) % slices.len();
                        let (s, pat) = &slices[slice_idx];
                        let bytes = region.get(s).expect("Slice must be readable");
                        assert!(bytes.iter().all(|b| *b == *pat));
                    }
                }
            }
        }
    }

    // Unwind all remaining scopes down to root
    while let Some((m, popped_slices)) = mark_stack.pop() {
        region.rollback(m).expect("Unwind scope");
        for (s, _) in popped_slices {
            assert!(region.get(&s).is_err());
        }
    }
}
