#![forbid(unsafe_code)]

use axiom_runtime::region::{
    ArenaSlice, LinearRegion, OomError, RegionError, RegionMark, StaleHandleError,
};
use std::time::Instant;

// ===========================================================================
// CHALLENGE 1: Exhaustive Power-of-Two Alignment & Non-Power-of-Two Rejection
// ===========================================================================

#[test]
fn test_adversarial_power_of_two_alignments_1_to_1024() {
    let mut region = LinearRegion::new(1024 * 1024); // 1 MiB
    let alignments = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024];

    // Adversarial offset displacements to force bump onto unaligned offsets
    let displacements = [0, 1, 2, 3, 5, 7, 11, 13, 17, 31, 63, 127, 255, 511, 1023];

    for &disp in &displacements {
        let m = region.mark();
        if disp > 0 {
            let _ = region.alloc(disp, 1).expect("Displacement alloc failed");
        }
        let bump_before = region.used_bytes();

        for &align in &alignments {
            let size = 64;
            let slice = region
                .alloc(size, align)
                .unwrap_or_else(|e| panic!("Alloc failed for align {align} at disp {disp}: {e:?}"));

            // Verification 1: Offset must be strictly aligned to power-of-two boundary
            assert_eq!(
                slice.offset() % align,
                0,
                "Offset {} is not aligned to {}",
                slice.offset(),
                align
            );

            // Verification 2: Offset must not regress or overlap previous bump
            assert!(
                slice.offset() >= bump_before,
                "Offset {} was below bump_before {}",
                slice.offset(),
                bump_before
            );

            // Verification 3: Data write and read integrity at aligned offset
            let write_buf = vec![(align & 0xFF) as u8; size];
            region
                .get_mut(&slice)
                .expect("Failed to borrow mut slice")
                .copy_from_slice(&write_buf);

            let read_back = region.get(&slice).expect("Failed to borrow slice");
            assert_eq!(read_back, &write_buf[..]);
        }

        region.rollback(m).expect("Rollback failed");
    }
}

#[test]
fn test_adversarial_non_power_of_two_alignment_rejection() {
    let mut region = LinearRegion::new(64 * 1024);
    let invalid_alignments = [
        0, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 24, 30, 31, 33, 48, 63, 65, 100,
        127, 129, 255, 257, 500, 511, 513, 1000, 1023, 1025,
    ];

    for &align in &invalid_alignments {
        let err = region.alloc(16, align).unwrap_err();
        assert_eq!(
            err,
            OomError::InvalidAlignment { align },
            "Expected InvalidAlignment for align {align}, got {err:?}"
        );
    }
}

// ===========================================================================
// CHALLENGE 2: Stale Slice Trapping Under Single & Nested Rollbacks
// ===========================================================================

#[test]
fn test_adversarial_stale_slice_trapping_single_rollback() {
    let mut region = LinearRegion::new(4096);

    let s0 = region.alloc(32, 8).unwrap();
    let mark = region.mark();
    let s1 = region.alloc(64, 8).unwrap();

    // Verify valid before rollback
    assert!(region.get(&s0).is_ok());
    assert!(region.get(&s1).is_ok());

    region.rollback(mark).expect("Rollback should succeed");

    // s1 (rolled back) must fail under generation checking
    let err_s1 = region.get(&s1).unwrap_err();
    assert_eq!(
        err_s1,
        StaleHandleError::StaleGeneration {
            handle_generation: 0,
            current_generation: 1
        }
    );

    // s0 (allocated prior to mark) SURVIVES and remains valid (REV-TCB-009)
    let s0_data = region.get(&s0).expect("Outer slice s0 must survive inner scope rollback");
    assert_eq!(s0_data.len(), 32);

    // Mutable access to rolled-back s1 must also be deterministically trapped
    let err_s1_mut = region.get_mut(&s1).unwrap_err();
    assert_eq!(
        err_s1_mut,
        StaleHandleError::StaleGeneration {
            handle_generation: 0,
            current_generation: 1
        }
    );
}

#[test]
fn test_adversarial_stale_slice_trapping_nested_rollbacks() {
    let mut region = LinearRegion::new(8192);

    // Level 0
    let m0 = region.mark();
    let s_lvl0 = region.alloc(16, 8).unwrap();

    // Level 1
    let m1 = region.mark();
    let s_lvl1 = region.alloc(32, 8).unwrap();

    // Level 2
    let m2 = region.mark();
    let s_lvl2 = region.alloc(64, 8).unwrap();

    assert_eq!(region.generation(), 0);
    assert_eq!(s_lvl0.generation(), 0);
    assert_eq!(s_lvl1.generation(), 0);
    assert_eq!(s_lvl2.generation(), 0);

    // Rollback to Level 2
    region.rollback(m2).expect("Rollback to m2 failed");
    assert_eq!(region.generation(), 1);

    // s_lvl2 dereference must trap
    assert_eq!(
        region.get(&s_lvl2).unwrap_err(),
        StaleHandleError::StaleGeneration {
            handle_generation: 0,
            current_generation: 1
        }
    );

    // Surviving outer slices s_lvl0 and s_lvl1 remain valid! (REV-TCB-009)
    assert!(region.get(&s_lvl0).is_ok());
    assert!(region.get(&s_lvl1).is_ok());

    // Outer mark m1 survives and rolls back cleanly! (REV-TCB-009)
    region.rollback(m1).expect("Rollback to m1 should succeed under monotonic scoping");
    assert_eq!(region.generation(), 2);

    // Now s_lvl1 is rolled back and must trap
    assert_eq!(
        region.get(&s_lvl1).unwrap_err(),
        StaleHandleError::StaleGeneration {
            handle_generation: 0,
            current_generation: 2
        }
    );

    // s_lvl0 still survives!
    assert!(region.get(&s_lvl0).is_ok());

    // In generation 2, allocate new slice and take new mark
    let s_g2 = region.alloc(128, 8).unwrap();
    assert_eq!(s_g2.generation(), 2);
    let m_g2 = region.mark();
    let s_g2_inner = region.alloc(64, 8).unwrap();

    // Rollback to m_g2 -> generation becomes 3
    region.rollback(m_g2).expect("Rollback in gen 2 failed");
    assert_eq!(region.generation(), 3);

    // s_g2_inner was rolled back and must trap
    assert_eq!(
        region.get(&s_g2_inner).unwrap_err(),
        StaleHandleError::StaleGeneration {
            handle_generation: 2,
            current_generation: 3
        }
    );
    // s_g2 survived m_g2 rollback
    assert!(region.get(&s_g2).is_ok());
    assert!(region.get(&s_lvl0).is_ok());

    // Finally, rollback m0 (Level 0 mark)
    region.rollback(m0).expect("Rollback to m0 should succeed");
    assert_eq!(region.used_bytes(), 0);

    // Now all historical slices are trapped
    assert!(region.get(&s_lvl0).is_err());
    assert!(region.get(&s_g2).is_err());

    // Attempting to rollback m0 a second time must be trapped
    let err = region.rollback(m0).unwrap_err();
    assert_eq!(
        err,
        RegionError::StaleMark {
            mark_generation: 0,
            current_generation: 4
        }
    );
}

// ===========================================================================
// CHALLENGE 3: Memory Safety Under Reallocation Aliasing Attack
// ===========================================================================

#[test]
fn test_adversarial_reallocation_aliasing_write_isolation() {
    let mut region = LinearRegion::new(512);

    let mark = region.mark();
    let victim = region.alloc(32, 8).unwrap();
    region.get_mut(&victim).unwrap().copy_from_slice(&[0xAA; 32]);

    // Rollback to 0
    region.rollback(mark).unwrap();

    // Reallocate attacker slice at identical offset (0) in generation 1
    let attacker = region.alloc(32, 8).unwrap();
    assert_eq!(attacker.offset(), victim.offset());
    assert_eq!(attacker.generation(), 1);
    assert_eq!(victim.generation(), 0);

    region.get_mut(&attacker).unwrap().copy_from_slice(&[0xBB; 32]);

    // 1. Victim cannot read attacker's data
    let read_err = region.get(&victim).unwrap_err();
    assert_eq!(
        read_err,
        StaleHandleError::StaleGeneration {
            handle_generation: 0,
            current_generation: 1
        }
    );

    // 2. Victim cannot write and corrupt attacker's data
    let write_err = region.get_mut(&victim).unwrap_err();
    assert_eq!(
        write_err,
        StaleHandleError::StaleGeneration {
            handle_generation: 0,
            current_generation: 1
        }
    );

    // 3. Attacker data remains completely uncorrupted
    assert_eq!(
        region.get(&attacker).unwrap(),
        &[0xBB; 32]
    );
}

// ===========================================================================
// CHALLENGE 4: Capacity Overflow, Boundary Conditions & OOM Without Panic
// ===========================================================================

#[test]
fn test_adversarial_zero_capacity_region_invariants() {
    let mut region = LinearRegion::new(0);
    assert_eq!(region.capacity(), 0);
    assert_eq!(region.used_bytes(), 0);
    assert_eq!(region.available_bytes(), 0);

    // Allocating 0 bytes at align 1 succeeds
    let s0 = region.alloc(0, 1).expect("0-byte alloc should succeed");
    assert_eq!(s0.len(), 0);
    assert!(s0.is_empty());
    assert_eq!(region.get(&s0).unwrap(), &[] as &[u8]);

    // Allocating 1 byte fails gracefully with OOM
    let err = region.alloc(1, 1).unwrap_err();
    assert_eq!(
        err,
        OomError::OutOfMemory {
            size: 1,
            align: 1,
            available: 0,
            bump: 0,
            capacity: 0,
        }
    );
}

#[test]
fn test_adversarial_exact_capacity_boundary() {
    let mut region = LinearRegion::new(128);

    // Allocate exact capacity
    let s = region.alloc(128, 1).expect("Exact capacity alloc failed");
    assert_eq!(s.offset(), 0);
    assert_eq!(s.len(), 128);
    assert_eq!(region.used_bytes(), 128);
    assert_eq!(region.available_bytes(), 0);

    // Another 0-byte alloc at current bump succeeds
    let s_zero = region.alloc(0, 1).expect("0-byte alloc at boundary failed");
    assert_eq!(s_zero.offset(), 128);
    assert_eq!(s_zero.len(), 0);

    // Allocating even 1 byte fails with OutOfMemory
    let err = region.alloc(1, 1).unwrap_err();
    assert_eq!(
        err,
        OomError::OutOfMemory {
            size: 1,
            align: 1,
            available: 0,
            bump: 128,
            capacity: 128,
        }
    );
}

#[test]
fn test_adversarial_alignment_padding_oom_exhaustion() {
    let mut region = LinearRegion::new(100);

    // Allocate 90 bytes at align 1 (bump = 90)
    let _ = region.alloc(90, 1).unwrap();
    assert_eq!(region.used_bytes(), 90);

    // Try to allocate 16 bytes with align 16
    // 90 aligned to 16 is 96.
    // 96 + 16 = 112 > 100 capacity.
    let err = region.alloc(16, 16).unwrap_err();
    assert_eq!(
        err,
        OomError::OutOfMemory {
            size: 16,
            align: 16,
            available: 4, // 100 - 96 = 4 bytes available after alignment
            bump: 90,
            capacity: 100,
        }
    );
}

#[test]
fn test_adversarial_arithmetic_overflow_rejections() {
    let mut region = LinearRegion::new(1024);

    // When bump = 0, size = usize::MAX: 0 + usize::MAX does not overflow usize,
    // but exceeds capacity -> OutOfMemory
    let err0 = region.alloc(usize::MAX, 1).unwrap_err();
    assert_eq!(
        err0,
        OomError::OutOfMemory {
            size: usize::MAX,
            align: 1,
            available: 1024,
            bump: 0,
            capacity: 1024,
        }
    );

    // Bump to offset 1
    let _ = region.alloc(1, 1).unwrap();
    assert_eq!(region.used_bytes(), 1);

    // Now bump = 1, size = usize::MAX: 1.checked_add(usize::MAX) overflows -> ArithmeticOverflow
    let err1 = region.alloc(usize::MAX, 1).unwrap_err();
    assert_eq!(
        err1,
        OomError::ArithmeticOverflow {
            bump: 1,
            size: usize::MAX,
            align: 1,
        }
    );

    // Extreme size that would wrap bump
    let err2 = region.alloc(usize::MAX - 5, 8).unwrap_err();
    assert_eq!(
        err2,
        OomError::ArithmeticOverflow {
            bump: 1,
            size: usize::MAX - 5,
            align: 8,
        }
    );
}

// ===========================================================================
// CHALLENGE 5: Forged & Malformed Handle Attack Vectors
// ===========================================================================

#[test]
fn test_adversarial_forged_slice_handles() {
    let mut region = LinearRegion::new(256);
    let _ = region.alloc(64, 8).unwrap();
    let current_gen = region.generation();

    // 1. Forged handle pointing past bump (within capacity)
    let forged_past_bump = ArenaSlice {
        offset: 32,
        len: 64, // end = 96 > bump (64)
        align: 8,
        generation: current_gen,
    };
    assert_eq!(
        region.get(&forged_past_bump).unwrap_err(),
        StaleHandleError::ExceedsAllocatedBump {
            offset: 32,
            end: 96,
            bump: 64,
        }
    );

    // 2. Forged handle pointing past capacity
    let forged_past_cap = ArenaSlice {
        offset: 200,
        len: 100, // end = 300 > 256
        align: 8,
        generation: current_gen,
    };
    assert_eq!(
        region.get(&forged_past_cap).unwrap_err(),
        StaleHandleError::ExceedsAllocatedBump {
            offset: 200,
            end: 300,
            bump: 64,
        }
    );

    // 3. Forged handle causing arithmetic overflow on end
    let forged_overflow = ArenaSlice {
        offset: usize::MAX - 10,
        len: 20,
        align: 1,
        generation: current_gen,
    };
    assert_eq!(
        region.get(&forged_overflow).unwrap_err(),
        StaleHandleError::ArithmeticOverflow {
            offset: usize::MAX - 10,
            len: 20,
        }
    );

    // 4. Forged mark with offset > bump
    let forged_mark = RegionMark {
        offset: 100, // bump is 64
        generation: current_gen,
        mark_id: 0,
    };
    assert_eq!(
        region.rollback(forged_mark).unwrap_err(),
        RegionError::InvalidRollbackOffset {
            offset: 100,
            current_bump: 64,
        }
    );

    // 5. Forged mark with stale generation
    let stale_mark = RegionMark {
        offset: 10,
        generation: current_gen + 99,
        mark_id: 0,
    };
    assert_eq!(
        region.rollback(stale_mark).unwrap_err(),
        RegionError::StaleMark {
            mark_generation: current_gen + 99,
            current_generation: current_gen,
        }
    );
}

// ===========================================================================
// CHALLENGE 6: String Conversions & Non-UTF-8 Behavior
// ===========================================================================

#[test]
fn test_adversarial_get_str_semantics() {
    let mut region = LinearRegion::new(512);

    // 1. Valid UTF-8 string
    let s_valid = region
        .alloc_bytes(b"AXIOM_LINEAR_REGION_2026", 1)
        .expect("Valid UTF8 alloc failed");
    assert_eq!(
        region.get_str(&s_valid).unwrap(),
        "AXIOM_LINEAR_REGION_2026"
    );

    // 2. Empty string
    let s_empty = region.alloc(0, 1).unwrap();
    assert_eq!(region.get_str(&s_empty).unwrap(), "");

    // 3. Invalid UTF-8 bytes: should fail gracefully
    let s_invalid = region
        .alloc_bytes(&[0xFF, 0xFE, 0xFD], 1)
        .expect("Invalid UTF8 alloc bytes failed");
    let err = region.get_str(&s_invalid).unwrap_err();
    // Verify it traps without panicking
    assert!(
        matches!(err, StaleHandleError::InvalidUtf8(_)),
        "Expected InvalidUtf8 mapping for invalid utf8, got {err:?}"
    );
}

// ===========================================================================
// CHALLENGE 7: Sub-10ns Pure Rollback Benchmark Across 10,000 Cycles
// ===========================================================================

#[test]
fn test_adversarial_sub_10ns_rollback_latency_benchmark() {
    let mut region = LinearRegion::new(1024 * 1024);
    let iterations = 10_000;

    // Warmup
    for _ in 0..1_000 {
        let m = region.mark();
        let _ = region.alloc(64, 8).unwrap();
        region.rollback(m).unwrap();
    }

    // Benchmark pure rollback latency: mark() + rollback(mark)
    let start = Instant::now();
    for _ in 0..iterations {
        let m = region.mark();
        let _ = region.rollback(m);
    }
    let elapsed = start.elapsed();
    let amortized_rollback_ns = elapsed.as_nanos() as f64 / iterations as f64;

    println!(
        "Adversarial Benchmark: 10,000 pure rollbacks: {amortized_rollback_ns:.3} ns/rollback"
    );

    assert!(
        amortized_rollback_ns < 10.0,
        "Amortized rollback latency {amortized_rollback_ns:.3} ns exceeded the 10 ns threshold!"
    );
}

// ===========================================================================
// CHALLENGE 8: Cross-Region Handle Confusion (Adversarial Observation)
// ===========================================================================

#[test]
fn test_adversarial_cross_region_handle_confusion() {
    let mut region_a = LinearRegion::new(1024);
    let mut region_b = LinearRegion::new(1024);

    let slice_a = region_a.alloc(64, 8).unwrap();
    region_a.get_mut(&slice_a).unwrap().copy_from_slice(&[0x11; 64]);

    let slice_b = region_b.alloc(64, 8).unwrap();
    region_b.get_mut(&slice_b).unwrap().copy_from_slice(&[0x22; 64]);

    // Both regions are generation 0, both slices offset 0, len 64.
    // Cross-dereference: ArenaSlice does not contain a region_id tag.
    // Memory safety invariant: Even with handle confusion, safe bounds checking
    // guarantees memory safety (no out-of-bounds indexing, 0 unsafe code).
    let b_view_of_a = region_b.get(&slice_a).unwrap();
    assert_eq!(b_view_of_a, &[0x22; 64]); // Reads region_b's data, not region_a's!

    // If region_b resets, its generation increments to 1:
    region_b.reset();

    // Now region_b is generation 1; slice_a is generation 0:
    let err = region_b.get(&slice_a).unwrap_err();
    assert_eq!(
        err,
        StaleHandleError::StaleGeneration {
            handle_generation: 0,
            current_generation: 1
        }
    );
}

// ===========================================================================
// CHALLENGE 9: 100,000 Rollback Cycles & Watermark Tracking
// ===========================================================================

#[test]
fn test_adversarial_100k_rollback_cycles_and_watermarks() {
    let mut region = LinearRegion::new(64 * 1024);
    let iterations = 100_000;

    for i in 0..iterations {
        let m = region.mark();
        let _ = region.alloc(128, 16).unwrap();
        region.rollback(m).unwrap();
        assert_eq!(region.used_bytes(), 0);
        assert_eq!(region.generation(), (i + 1) as u32);
    }

    assert_eq!(region.generation(), 100_000);
    assert_eq!(region.peak_bytes(), 128);

    // Reset watermark
    region.reset_peak();
    assert_eq!(region.peak_bytes(), 0);

    // Reset region
    region.reset();
    assert_eq!(region.generation(), 100_001);
    assert_eq!(region.used_bytes(), 0);
}

#[test]
fn test_rev_tcb_010_get_str_invalid_utf8_semantics() {
    let mut region = LinearRegion::new(512);

    // 1. Valid UTF-8 string succeeds
    let valid_bytes = b"Hello, AXIOM zero-GC runtime!";
    let s_valid = region.alloc_bytes(valid_bytes, 1).unwrap();
    let text = region.get_str(&s_valid).unwrap();
    assert_eq!(text, "Hello, AXIOM zero-GC runtime!");

    // 2. Invalid UTF-8 sequence returns StaleHandleError::InvalidUtf8 with exact metadata
    let invalid_bytes = [b'A', b'X', 0xFF, 0xFE, b'Z'];
    let s_invalid = region.alloc_bytes(&invalid_bytes, 1).unwrap();
    let err = region.get_str(&s_invalid).unwrap_err();
    match err {
        StaleHandleError::InvalidUtf8(utf8_err) => {
            assert_eq!(utf8_err.valid_up_to(), 2);
            assert_eq!(utf8_err.error_len(), Some(1));
        }
        other => panic!("Expected StaleHandleError::InvalidUtf8, got {other:?}"),
    }
}

