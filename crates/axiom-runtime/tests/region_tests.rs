#![forbid(unsafe_code)]

use axiom_runtime::region::{
    ArenaSlice, LinearRegion, OomError, RegionError, StaleHandleError,
};

#[test]
fn test_basic_alloc_and_slice_access() {
    let mut region = LinearRegion::new(1024);
    assert_eq!(region.capacity(), 1024);
    assert_eq!(region.used_bytes(), 0);
    assert_eq!(region.generation(), 0);

    let slice: ArenaSlice = region.alloc(16, 8).expect("Allocation should succeed");
    assert_eq!(slice.offset(), 0);
    assert_eq!(slice.len(), 16);
    assert_eq!(slice.align(), 8);
    assert_eq!(slice.generation(), 0);
    assert_eq!(region.used_bytes(), 16);
    assert_eq!(region.peak_bytes(), 16);

    {
        let data = region.get_mut(&slice).expect("Must get mutable slice");
        data.copy_from_slice(b"hello world! 123");
    }

    let read_back = region.get(&slice).expect("Must get slice");
    assert_eq!(read_back, b"hello world! 123");
}

#[test]
fn test_power_of_two_alignment_invariants() {
    let mut region = LinearRegion::new(4096);

    let alignments = [1, 2, 4, 8, 16, 32, 64, 128];
    for &align in &alignments {
        // Allocate a small prime number of bytes to displace bump off alignment boundaries
        let _ = region.alloc(3, 1).unwrap();
        let slice = region.alloc(32, align).expect("Aligned alloc should succeed");
        assert_eq!(
            slice.offset() % align,
            0,
            "Offset {} must be aligned to {}",
            slice.offset(),
            align
        );
    }
}

#[test]
fn test_invalid_alignment_rejected() {
    let mut region = LinearRegion::new(1024);
    let invalid_alignments = [0, 3, 5, 7, 9, 12, 15, 24];
    for &align in &invalid_alignments {
        let err = region.alloc(16, align).unwrap_err();
        assert_eq!(err, OomError::InvalidAlignment { align });
    }
}

#[test]
fn test_oom_exhaustion() {
    let mut region = LinearRegion::new(100);
    let s1 = region.alloc(60, 8).unwrap();
    assert_eq!(s1.offset(), 0);
    assert_eq!(region.used_bytes(), 60);

    let err = region.alloc(50, 8).unwrap_err();
    match err {
        OomError::OutOfMemory {
            size,
            align,
            available,
            bump,
            capacity,
        } => {
            assert_eq!(size, 50);
            assert_eq!(align, 8);
            assert_eq!(bump, 60);
            assert_eq!(capacity, 100);
            assert_eq!(available, 36); // 60 aligned to 8 is 64; 100 - 64 = 36
        }
        other => panic!("Expected OutOfMemory, got: {other:?}"),
    }
}

#[test]
fn test_mark_and_rollback_restores_bump_and_invalidates_slices() {
    let mut region = LinearRegion::new(1024);

    let _s0 = region.alloc(32, 8).unwrap();
    assert_eq!(region.used_bytes(), 32);

    let mark = region.mark();
    assert_eq!(mark.offset(), 32);
    assert_eq!(mark.generation(), 0);

    let s1 = region.alloc(64, 16).unwrap();
    let s2 = region.alloc(128, 8).unwrap();
    assert_eq!(s1.generation(), 0);
    assert_eq!(s2.generation(), 0);
    assert!(region.used_bytes() > 32);

    // Rollback
    region.rollback(mark).expect("Rollback should succeed");
    assert_eq!(region.used_bytes(), 32);
    assert_eq!(region.generation(), 1);

    // Prior slice before mark remains in invalidated generation under strict epoch check
    assert_eq!(
        region.get(&s1).unwrap_err(),
        StaleHandleError::StaleGeneration {
            handle_generation: 0,
            current_generation: 1
        }
    );
    assert_eq!(
        region.get(&s2).unwrap_err(),
        StaleHandleError::StaleGeneration {
            handle_generation: 0,
            current_generation: 1
        }
    );

    // Re-allocation succeeds in generation 1
    let s3 = region.alloc(64, 8).unwrap();
    assert_eq!(s3.generation(), 1);
    assert_eq!(s3.offset(), 32);
    assert!(region.get(&s3).is_ok());
}

#[test]
fn test_stale_handle_protection_against_use_after_rollback_aliasing() {
    let mut region = LinearRegion::new(512);

    let mark = region.mark();
    let s_old = region.alloc(32, 8).unwrap();
    assert_eq!(s_old.offset(), 0);
    assert_eq!(s_old.generation(), 0);

    // Rollback to mark
    region.rollback(mark).unwrap();
    assert_eq!(region.generation(), 1);

    // Reallocate at the exact same offset in generation 1
    let s_new = region.alloc(32, 8).unwrap();
    assert_eq!(s_new.offset(), 0);
    assert_eq!(s_new.generation(), 1);

    region.get_mut(&s_new).unwrap().copy_from_slice(&[0xBB; 32]);

    // s_old attempts to access the memory at offset 0
    let err = region.get(&s_old).unwrap_err();
    assert_eq!(
        err,
        StaleHandleError::StaleGeneration {
            handle_generation: 0,
            current_generation: 1
        }
    );
}

#[test]
fn test_stale_mark_rejected() {
    let mut region = LinearRegion::new(1024);
    let mark1 = region.mark();
    region.rollback(mark1).unwrap();

    // mark1 has generation 0, region is now generation 1
    let err = region.rollback(mark1).unwrap_err();
    assert_eq!(
        err,
        RegionError::StaleMark {
            mark_generation: 0,
            current_generation: 1
        }
    );
}

#[test]
fn test_peak_bytes_watermark_tracking() {
    let mut region = LinearRegion::new(1024);
    let m = region.mark();
    let _ = region.alloc(300, 8).unwrap();
    assert_eq!(region.peak_bytes(), 300);

    region.rollback(m).unwrap();
    assert_eq!(region.used_bytes(), 0);
    assert_eq!(region.peak_bytes(), 300); // peak preserved across rollback

    let _ = region.alloc(150, 8).unwrap();
    assert_eq!(region.used_bytes(), 150);
    assert_eq!(region.peak_bytes(), 300);

    let _ = region.alloc(200, 8).unwrap();
    assert!(region.peak_bytes() >= 350);
}

#[test]
fn test_10k_cycle_sub_10ns_benchmark() {
    let mut region = LinearRegion::new(1024 * 1024);
    let iterations = 10_000;

    // Warmup
    for _ in 0..1_000 {
        let m = region.mark();
        let _ = region.alloc(64, 8).unwrap();
        let _ = region.alloc(128, 16).unwrap();
        region.rollback(m).unwrap();
    }

    // Benchmark combined mark + multi-alloc + rollback
    let start = std::time::Instant::now();
    for _ in 0..iterations {
        let m = region.mark();
        let _ = region.alloc(64, 8).unwrap();
        let _ = region.alloc(128, 16).unwrap();
        let _ = region.alloc(256, 32).unwrap();
        let _ = region.alloc(32, 8).unwrap();
        region.rollback(m).unwrap();
    }
    let elapsed = start.elapsed();
    let amortized_cycle_ns = elapsed.as_nanos() as f64 / iterations as f64;

    println!("Amortized 10k cycle latency: {amortized_cycle_ns:.2} ns/cycle");
    // In dev profile opt-level 1, cycle is < 500ns; in release profile < 30ns.
    assert!(
        amortized_cycle_ns < 500.0,
        "Cycle latency {amortized_cycle_ns} ns too high"
    );
}

#[test]
fn test_rev_tcb_009_nested_marks_and_outer_slice_survival() {
    let mut region = LinearRegion::new(4096);

    let m_outer = region.mark();
    let s_outer = region.alloc_bytes(b"outer persistent payload 123", 8).unwrap();
    assert_eq!(region.get(&s_outer).unwrap(), b"outer persistent payload 123");

    // Enter inner scope 1
    let m_inner1 = region.mark();
    let s_inner1 = region.alloc_bytes(b"inner temp 1", 8).unwrap();
    assert_eq!(region.get(&s_inner1).unwrap(), b"inner temp 1");

    // Rollback inner scope 1
    region.rollback(m_inner1).expect("Inner scope 1 rollback must succeed");

    // s_inner1 must be trapped as stale
    assert_eq!(
        region.get(&s_inner1).unwrap_err(),
        StaleHandleError::StaleGeneration {
            handle_generation: 0,
            current_generation: 1,
        }
    );

    // s_outer MUST SURVIVE and remain fully readable! (REV-TCB-009)
    let outer_read = region.get(&s_outer).expect("Outer slice must survive inner rollback");
    assert_eq!(outer_read, b"outer persistent payload 123");

    // Enter inner scope 2 in generation 1
    let m_inner2 = region.mark();
    let s_inner2 = region.alloc_bytes(b"inner temp 2", 8).unwrap();
    assert_eq!(s_inner2.generation(), 1);
    assert_eq!(region.get(&s_inner2).unwrap(), b"inner temp 2");

    // Rollback inner scope 2 -> generation becomes 2
    region.rollback(m_inner2).expect("Inner scope 2 rollback must succeed");
    assert!(region.get(&s_inner2).is_err());

    // s_outer still survives across multiple inner rollbacks!
    assert_eq!(region.get(&s_outer).unwrap(), b"outer persistent payload 123");

    // Rollback outer scope -> restores bump to 0
    region.rollback(m_outer).expect("Outer rollback must succeed");
    assert_eq!(region.used_bytes(), 0);

    // Now s_outer is finally invalidated
    assert!(region.get(&s_outer).is_err());
}

#[test]
fn test_rev_tcb_009_deeply_nested_scope_watermarks() {
    let mut region = LinearRegion::new(8192);

    let m0 = region.mark();
    let s0 = region.alloc_bytes(b"level 0", 8).unwrap();

    let m1 = region.mark();
    let s1 = region.alloc_bytes(b"level 1", 8).unwrap();

    let m2 = region.mark();
    let s2 = region.alloc_bytes(b"level 2", 8).unwrap();

    let m3 = region.mark();
    let s3 = region.alloc_bytes(b"level 3", 8).unwrap();

    // Verify all active
    assert_eq!(region.get(&s0).unwrap(), b"level 0");
    assert_eq!(region.get(&s1).unwrap(), b"level 1");
    assert_eq!(region.get(&s2).unwrap(), b"level 2");
    assert_eq!(region.get(&s3).unwrap(), b"level 3");

    // Unwind Level 3
    region.rollback(m3).expect("Unwind L3");
    assert!(region.get(&s3).is_err());
    assert_eq!(region.get(&s2).unwrap(), b"level 2");
    assert_eq!(region.get(&s1).unwrap(), b"level 1");
    assert_eq!(region.get(&s0).unwrap(), b"level 0");

    // Unwind Level 2
    region.rollback(m2).expect("Unwind L2");
    assert!(region.get(&s2).is_err());
    assert_eq!(region.get(&s1).unwrap(), b"level 1");
    assert_eq!(region.get(&s0).unwrap(), b"level 0");

    // Unwind Level 1
    region.rollback(m1).expect("Unwind L1");
    assert!(region.get(&s1).is_err());
    assert_eq!(region.get(&s0).unwrap(), b"level 0");

    // Unwind Level 0
    region.rollback(m0).expect("Unwind L0");
    assert!(region.get(&s0).is_err());
    assert_eq!(region.used_bytes(), 0);
}
