#![forbid(unsafe_code)]

//! Adversarial empirical stress testing battery for `crates/axiom-ffi`.
//!
//! Stress dimensions:
//! 1. Trap Containment: Out-of-bounds load/store at limits (0xFFFF_FFFF, 0x8000_0000, data_size + 1, etc.)
//! 2. Arithmetic Traps: Division by zero (i32.div_s, i32.div_u, i64.div_s, i64.div_u, rem), 2's complement overflow
//! 3. Explicit Unreachable: Deeply nested and helper-invoked unreachable opcodes
//! 4. Call Stack Exhaustion: Deep recursion under diverse fuel budgets
//! 5. Fuel Metering: Diverse limits (100, 1000, 50000) and strict deterministic fuel consumption across repeated runs
//! 6. Memory Growth Limits: Guest memory.grow and host guest_alloc exceeding 64 pages (4 MiB) cap

use axiom_ffi::{FfiError, WitHost};
use wasmi::Val;

// ============================================================================
// 1. Trap Containment Stress Battery: Out-of-Bounds Load/Store
// ============================================================================

const OOB_STRESS_WAT: &str = r#"
(module
  ;; 1 page = 64 KiB = 65,536 bytes
  (memory (export "memory") 1)

  (func (export "load32") (param $offset i32) (result i32)
    (i32.load (local.get $offset))
  )

  (func (export "store32") (param $offset i32) (param $val i32)
    (i32.store (local.get $offset) (local.get $val))
  )

  (func (export "load64") (param $offset i32) (result i64)
    (i64.load (local.get $offset))
  )

  (func (export "store64") (param $offset i32) (param $val i64)
    (i64.store (local.get $offset) (local.get $val))
  )

  (func (export "load8_u") (param $offset i32) (result i32)
    (i32.load8_u (local.get $offset))
  )

  (func (export "store8") (param $offset i32) (param $val i32)
    (i32.store8 (local.get $offset) (local.get $val))
  )
)
"#;

#[test]
fn test_adversarial_oob_address_limits() {
    let mut host = WitHost::from_wat(OOB_STRESS_WAT).expect("Compilation must succeed");
    let inst = host.instance_mut().expect("Instance must exist");

    // Valid reads to confirm baseline functionality
    // Offset 0 (4 bytes): valid
    assert!(inst.invoke("load32", &[Val::I32(0)], None).is_ok());
    // Offset 65,532 (4 bytes: [65532..65536)): exact last 4-byte boundary
    assert!(inst.invoke("load32", &[Val::I32(65532)], None).is_ok());
    // Offset 65,528 (8 bytes: [65528..65536)): exact last 8-byte boundary
    assert!(inst.invoke("load64", &[Val::I32(65528)], None).is_ok());
    // Offset 65,535 (1 byte: [65535..65536)): exact last 1-byte boundary
    assert!(inst.invoke("load8_u", &[Val::I32(65535)], None).is_ok());

    // Adversarial OOB targets:
    // 1. 0xFFFF_FFFF (-1 as i32)
    // 2. 0x8000_0000 (-2147483648 as i32)
    // 3. 65,536 (data_size: exactly 1 byte past memory end)
    // 4. 65,537 (data_size + 1)
    // 5. 65,533 (4-byte load spans [65533..65537], 1 byte OOB)
    // 6. 65,534 (4-byte load spans [65534..65538], 2 bytes OOB)
    // 7. 65,535 (4-byte load spans [65535..65539], 3 bytes OOB)
    // 8. 65,529 (8-byte load spans [65529..65537], 1 byte OOB)
    // 9. 0xFFFF_FFFE (spans past 32-bit wrap)
    // 10. 0x7FFF_FFFF (i32::MAX = 2 GiB - 1)

    let bad_32_offsets: &[i32] = &[
        -1,                    // 0xFFFF_FFFF
        i32::MIN,              // 0x8000_0000
        65536,                 // data_size
        65537,                 // data_size + 1
        65533,                 // 1 byte past end for 4-byte access
        65534,                 // 2 bytes past end
        65535,                 // 3 bytes past end
        -2,                    // 0xFFFF_FFFE
        i32::MAX,              // 0x7FFF_FFFF
        100_000,
        1_000_000,
    ];

    for &offset in bad_32_offsets {
        // Test load32
        let load_res = inst.invoke("load32", &[Val::I32(offset)], None);
        match load_res {
            Err(FfiError::GuestTrap { trap_code }) => {
                assert!(
                    trap_code.contains("out of bounds") || trap_code.contains("MemoryOutOfBounds"),
                    "Offset {offset:#x} expected MemoryOutOfBounds, got: {trap_code}"
                );
            }
            Err(other) => panic!("Offset {offset:#x} expected GuestTrap, got {other:?}"),
            Ok(_) => panic!("Offset {offset:#x} succeeded unexpectedly on load32"),
        }

        // Test store32
        let store_res = inst.invoke("store32", &[Val::I32(offset), Val::I32(123)], None);
        match store_res {
            Err(FfiError::GuestTrap { trap_code }) => {
                assert!(
                    trap_code.contains("out of bounds") || trap_code.contains("MemoryOutOfBounds"),
                    "Offset {offset:#x} expected MemoryOutOfBounds, got: {trap_code}"
                );
            }
            Err(other) => panic!("Offset {offset:#x} expected GuestTrap, got {other:?}"),
            Ok(_) => panic!("Offset {offset:#x} succeeded unexpectedly on store32"),
        }
    }

    // 8-byte load/store OOB checks
    let bad_64_offsets: &[i32] = &[
        -1,
        i32::MIN,
        65536,
        65537,
        65529, // [65529..65537]: 1 byte past end
        65530,
        65531,
    ];

    for &offset in bad_64_offsets {
        let load_res = inst.invoke("load64", &[Val::I32(offset)], None);
        assert!(
            matches!(load_res, Err(FfiError::GuestTrap { .. })),
            "Offset {offset:#x} expected GuestTrap on load64"
        );

        let store_res = inst.invoke("store64", &[Val::I32(offset), Val::I64(12345)], None);
        assert!(
            matches!(store_res, Err(FfiError::GuestTrap { .. })),
            "Offset {offset:#x} expected GuestTrap on store64"
        );
    }

    // 1-byte load/store OOB checks
    let bad_8_offsets: &[i32] = &[
        -1,
        i32::MIN,
        65536, // [65536..65537]: 1 byte past end
        65537,
    ];

    for &offset in bad_8_offsets {
        let load_res = inst.invoke("load8_u", &[Val::I32(offset)], None);
        assert!(
            matches!(load_res, Err(FfiError::GuestTrap { .. })),
            "Offset {offset:#x} expected GuestTrap on load8_u"
        );

        let store_res = inst.invoke("store8", &[Val::I32(offset), Val::I32(0xFF)], None);
        assert!(
            matches!(store_res, Err(FfiError::GuestTrap { .. })),
            "Offset {offset:#x} expected GuestTrap on store8"
        );
    }
}

// ============================================================================
// 2. Arithmetic Traps Battery: Division by Zero and Integer Overflow
// ============================================================================

const ARITH_TRAPS_WAT: &str = r#"
(module
  (func (export "i32_div_s") (param $a i32) (param $b i32) (result i32)
    (i32.div_s (local.get $a) (local.get $b))
  )

  (func (export "i32_div_u") (param $a i32) (param $b i32) (result i32)
    (i32.div_u (local.get $a) (local.get $b))
  )

  (func (export "i64_div_s") (param $a i64) (param $b i64) (result i64)
    (i64.div_s (local.get $a) (local.get $b))
  )

  (func (export "i64_div_u") (param $a i64) (param $b i64) (result i64)
    (i64.div_u (local.get $a) (local.get $b))
  )

  (func (export "i32_rem_s") (param $a i32) (param $b i32) (result i32)
    (i32.rem_s (local.get $a) (local.get $b))
  )

  (func (export "i32_rem_u") (param $a i32) (param $b i32) (result i32)
    (i32.rem_u (local.get $a) (local.get $b))
  )

  (func (export "i64_rem_s") (param $a i64) (param $b i64) (result i64)
    (i64.rem_s (local.get $a) (local.get $b))
  )

  (func (export "i64_rem_u") (param $a i64) (param $b i64) (result i64)
    (i64.rem_u (local.get $a) (local.get $b))
  )

  ;; i32::MIN / -1 overflows in 32-bit two's complement and traps in WebAssembly
  (func (export "i32_overflow") (result i32)
    (i32.div_s (i32.const -2147483648) (i32.const -1))
  )

  ;; i64::MIN / -1 overflows in 64-bit two's complement and traps in WebAssembly
  (func (export "i64_overflow") (result i64)
    (i64.div_s (i64.const -9223372036854775808) (i64.const -1))
  )
)
"#;

#[test]
fn test_adversarial_arithmetic_traps() {
    let mut host = WitHost::from_wat(ARITH_TRAPS_WAT).expect("Compilation must succeed");
    let inst = host.instance_mut().expect("Instance must exist");

    // Valid division baseline
    let (val_ok, _) = inst.invoke("i32_div_s", &[Val::I32(42), Val::I32(2)], None).unwrap();
    assert_eq!(val_ok[0].i32(), Some(21));

    // 1. i32.div_s / 0
    let res = inst.invoke("i32_div_s", &[Val::I32(100), Val::I32(0)], None);
    assert!(matches!(res, Err(FfiError::GuestTrap { trap_code }) if trap_code.contains("division by zero") || trap_code.contains("IntegerDivisionByZero")));

    // 2. i32.div_u / 0
    let res = inst.invoke("i32_div_u", &[Val::I32(100), Val::I32(0)], None);
    assert!(matches!(res, Err(FfiError::GuestTrap { trap_code }) if trap_code.contains("division by zero") || trap_code.contains("IntegerDivisionByZero")));

    // 3. i64.div_s / 0
    let res = inst.invoke("i64_div_s", &[Val::I64(100), Val::I64(0)], None);
    assert!(matches!(res, Err(FfiError::GuestTrap { trap_code }) if trap_code.contains("division by zero") || trap_code.contains("IntegerDivisionByZero")));

    // 4. i64.div_u / 0
    let res = inst.invoke("i64_div_u", &[Val::I64(100), Val::I64(0)], None);
    assert!(matches!(res, Err(FfiError::GuestTrap { trap_code }) if trap_code.contains("division by zero") || trap_code.contains("IntegerDivisionByZero")));

    // 5. i32.rem_s / 0
    let res = inst.invoke("i32_rem_s", &[Val::I32(100), Val::I32(0)], None);
    assert!(matches!(res, Err(FfiError::GuestTrap { trap_code }) if trap_code.contains("division by zero") || trap_code.contains("IntegerDivisionByZero")));

    // 6. i32.rem_u / 0
    let res = inst.invoke("i32_rem_u", &[Val::I32(100), Val::I32(0)], None);
    assert!(matches!(res, Err(FfiError::GuestTrap { trap_code }) if trap_code.contains("division by zero") || trap_code.contains("IntegerDivisionByZero")));

    // 7. i64.rem_s / 0
    let res = inst.invoke("i64_rem_s", &[Val::I64(100), Val::I64(0)], None);
    assert!(matches!(res, Err(FfiError::GuestTrap { trap_code }) if trap_code.contains("division by zero") || trap_code.contains("IntegerDivisionByZero")));

    // 8. i64.rem_u / 0
    let res = inst.invoke("i64_rem_u", &[Val::I64(100), Val::I64(0)], None);
    assert!(matches!(res, Err(FfiError::GuestTrap { trap_code }) if trap_code.contains("division by zero") || trap_code.contains("IntegerDivisionByZero")));

    // 9. i32::MIN / -1 overflow trap
    let res = inst.invoke("i32_overflow", &[], None);
    assert!(matches!(res, Err(FfiError::GuestTrap { trap_code }) if trap_code.contains("overflow") || trap_code.contains("IntegerOverflow")));

    // 10. i64::MIN / -1 overflow trap
    let res = inst.invoke("i64_overflow", &[], None);
    assert!(matches!(res, Err(FfiError::GuestTrap { trap_code }) if trap_code.contains("overflow") || trap_code.contains("IntegerOverflow")));
}

// ============================================================================
// 3. Explicit Unreachable Opcode Execution
// ============================================================================

const UNREACHABLE_WAT: &str = r#"
(module
  (func (export "direct_unreachable")
    (unreachable)
  )

  (func $helper_unreachable
    (unreachable)
  )

  (func (export "nested_unreachable") (param $cond i32)
    (block $b1
      (block $b2
        (loop $l1
          (if (local.get $cond)
            (then
              (call $helper_unreachable)
            )
          )
          (br $b1)
        )
      )
    )
  )
)
"#;

#[test]
fn test_adversarial_unreachable_control_flow() {
    let mut host = WitHost::from_wat(UNREACHABLE_WAT).expect("Compilation must succeed");
    let inst = host.instance_mut().expect("Instance must exist");

    // 1. Direct unreachable
    let res = inst.invoke("direct_unreachable", &[], None);
    assert!(matches!(res, Err(FfiError::GuestTrap { trap_code }) if trap_code.contains("unreachable") || trap_code.contains("UnreachableCodeReached")));

    // 2. Nested unreachable when cond = 1
    let res = inst.invoke("nested_unreachable", &[Val::I32(1)], None);
    assert!(matches!(res, Err(FfiError::GuestTrap { trap_code }) if trap_code.contains("unreachable") || trap_code.contains("UnreachableCodeReached")));

    // 3. When cond = 0, terminates normally without hitting unreachable
    let res = inst.invoke("nested_unreachable", &[Val::I32(0)], None);
    assert!(res.is_ok());
}

// ============================================================================
// 4. Deep Recursive Call Stack Overflow
// ============================================================================

const RECURSION_WAT: &str = r#"
(module
  ;; Direct infinite recursion
  (func $direct_rec (export "infinite_self_call")
    (call $direct_rec)
  )

  ;; Mutual infinite recursion
  (func $mutual_a (export "mutual_recursion")
    (call $mutual_b)
  )
  (func $mutual_b
    (call $mutual_a)
  )

  ;; Recursive function with stack frames storing values
  (func $rec_with_frame (export "deep_recursion_with_args") (param $x i32) (result i32)
    (i32.add
      (local.get $x)
      (call $rec_with_frame (i32.add (local.get $x) (i32.const 1)))
    )
  )
)
"#;

#[test]
fn test_adversarial_recursion_stack_overflow() {
    let mut host = WitHost::from_wat(RECURSION_WAT).expect("Compilation must succeed");
    let inst = host.instance_mut().expect("Instance must exist");

    // Scenario A: Deep recursion under bounded fuel (e.g. 10,000 units)
    // Direct infinite recursion hits call stack limit and traps as GuestTrap("StackOverflow")
    let res = inst.invoke("infinite_self_call", &[], Some(10_000));
    assert!(
        matches!(res, Err(FfiError::GuestTrap { ref trap_code }) if trap_code.contains("StackOverflow")),
        "Expected StackOverflow GuestTrap, got: {res:?}"
    );

    // Mutual infinite recursion also hits call stack limit and traps as GuestTrap("StackOverflow")
    let res = inst.invoke("mutual_recursion", &[], Some(10_000));
    assert!(
        matches!(res, Err(FfiError::GuestTrap { ref trap_code }) if trap_code.contains("StackOverflow")),
        "Expected StackOverflow GuestTrap on mutual recursion, got: {res:?}"
    );

    // Scenario B: With large fuel (10,000,000 units), verify call stack exhaustion traps cleanly
    let res = inst.invoke("deep_recursion_with_args", &[Val::I32(1)], Some(10_000_000));
    assert!(
        matches!(res, Err(FfiError::GuestTrap { ref trap_code }) if trap_code.contains("StackOverflow")),
        "Expected StackOverflow GuestTrap with large fuel, got: {res:?}"
    );
}

// ============================================================================
// 5. Fuel Metering Stress & Determinism
// ============================================================================

const COMPUTE_WAT: &str = r#"
(module
  ;; Computes sum_{i=0}^{n} (i * 3 + 7) ^ 0x5A5A
  (func (export "deterministic_hash") (param $n i32) (result i32)
    (local $i i32)
    (local $acc i32)
    (local.set $i (i32.const 0))
    (local.set $acc (i32.const 0))
    (block $exit
      (loop $loop
        (br_if $exit (i32.ge_s (local.get $i) (local.get $n)))
        (local.set $acc
          (i32.add
            (local.get $acc)
            (i32.xor
              (i32.add
                (i32.mul (local.get $i) (i32.const 3))
                (i32.const 7)
              )
              (i32.const 23130) ;; 0x5A5A
            )
          )
        )
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $loop)
      )
    )
    (local.get $acc)
  )
)
"#;

#[test]
fn test_adversarial_fuel_stress_and_determinism() {
    // In debug test profile, 500k fuel iterations consume significant native frames;
    // Windows default thread stack is only 1MB, so we run on a 32MB stack thread.
    let handle = std::thread::Builder::new()
        .name("fuel_stress_worker".into())
        .stack_size(64 * 1024 * 1024)
        .spawn(|| {
            let loop_wat = include_str!("../../../fixtures/ffi/infinite_loop.wat");

            // 1. Diverse gas limits for infinite loop: 100, 1,000, 50,000, 500,000
            for &gas_limit in &[100u64, 1_000, 50_000, 500_000] {
                let mut host = WitHost::from_wat_with_fuel(loop_wat, gas_limit)
                    .expect("Host creation must succeed");

                let res = host.call_func_no_args("run_forever");
                match res {
                    Err(FfiError::FuelExhausted { gas_budget }) => {
                        assert_eq!(gas_budget, gas_limit);
                    }
                    other => panic!("For gas_limit {gas_limit}, expected FuelExhausted, got {other:?}"),
                }
                assert_eq!(host.remaining_fuel(), 0);
            }

            // 2. Strict fuel consumption determinism over 100 repeated runs
            let mut host = WitHost::from_wat(COMPUTE_WAT).expect("Compilation must succeed");
            let inst = host.instance_mut().expect("Instance must exist");

            let initial_budget = 1_000_000u64;
            let n_iterations = 500i32;

            // Run first trial to establish cold-start baseline (includes one-time function compilation in wasmi)
            let (outputs0, stats0) = inst
                .invoke("deterministic_hash", &[Val::I32(n_iterations)], Some(initial_budget))
                .expect("Trial 0 must succeed");
            let baseline_result = outputs0[0].i32().unwrap();
            let cold_start_fuel = stats0.fuel_consumed;

            // Run second trial to establish warm-cache baseline
            let (outputs1, stats1) = inst
                .invoke("deterministic_hash", &[Val::I32(n_iterations)], Some(initial_budget))
                .expect("Trial 1 must succeed");
            let warm_fuel = stats1.fuel_consumed;
            assert_eq!(outputs1[0].i32().unwrap(), baseline_result);

            // Run 100 repeated trials on the same instance: all warm runs MUST be 100% identical (0 jitter)
            for trial in 2..=100 {
                let (outputs, stats) = inst
                    .invoke("deterministic_hash", &[Val::I32(n_iterations)], Some(initial_budget))
                    .unwrap_or_else(|e| panic!("Trial {trial} failed: {e:?}"));

                assert_eq!(
                    outputs[0].i32().unwrap(),
                    baseline_result,
                    "Result mismatch on trial {trial}"
                );
                assert_eq!(
                    stats.fuel_consumed, warm_fuel,
                    "Fuel consumption jitter detected on warm trial {trial}: expected {warm_fuel}, got {}",
                    stats.fuel_consumed
                );
                assert_eq!(
                    stats.fuel_remaining,
                    initial_budget - warm_fuel,
                    "Fuel remaining mismatch on trial {trial}"
                );
            }

            // 3. Determinism across independently created fresh WitHost instances
            for instance_idx in 0..10 {
                let mut fresh_host = WitHost::from_wat(COMPUTE_WAT).expect("Fresh host must succeed");
                let inst = fresh_host.instance_mut().expect("Instance must exist");

                // Cold invocation must match cold_start_fuel exactly
                let (outputs, stats) = inst
                    .invoke("deterministic_hash", &[Val::I32(n_iterations)], Some(initial_budget))
                    .unwrap();
                assert_eq!(outputs[0].i32().unwrap(), baseline_result);
                assert_eq!(
                    stats.fuel_consumed, cold_start_fuel,
                    "Cold fuel mismatch across independent instance {instance_idx}: expected {cold_start_fuel}, got {}",
                    stats.fuel_consumed
                );

                // Subsequent invocation must match warm_fuel exactly
                let (outputs_warm, stats_warm) = inst
                    .invoke("deterministic_hash", &[Val::I32(n_iterations)], Some(initial_budget))
                    .unwrap();
                assert_eq!(outputs_warm[0].i32().unwrap(), baseline_result);
                assert_eq!(
                    stats_warm.fuel_consumed, warm_fuel,
                    "Warm fuel mismatch across independent instance {instance_idx}: expected {warm_fuel}, got {}",
                    stats_warm.fuel_consumed
                );
            }
        })
        .expect("Thread spawn must succeed");
    handle.join().expect("Thread should not panic or overflow");
}

// ============================================================================
// 6. Memory Growth Limits Battery: memory.grow & guest_alloc
// ============================================================================

const MEM_GROW_WAT: &str = r#"
(module
  ;; Initial 1 page (64 KiB), max permitted by host config is 64 pages (4 MiB)
  (memory (export "memory") 1)

  (func (export "current_pages") (result i32)
    (memory.size)
  )

  (func (export "try_grow") (param $pages i32) (result i32)
    (memory.grow (local.get $pages))
  )
)
"#;

#[test]
fn test_adversarial_memory_growth_limits() {
    let mut host = WitHost::from_wat(MEM_GROW_WAT).expect("Compilation must succeed");
    let inst = host.instance_mut().expect("Instance must exist");

    // Check initial pages = 1
    let (outputs, _) = inst.invoke("current_pages", &[], None).unwrap();
    assert_eq!(outputs[0].i32(), Some(1));

    // Case 1: Grow by 63 pages -> total becomes 64 pages (the max_memory_pages cap).
    // memory.grow returns the previous size (1).
    let (outputs, _) = inst.invoke("try_grow", &[Val::I32(63)], None).unwrap();
    assert_eq!(outputs[0].i32(), Some(1));

    // Confirm new size is 64 pages
    let (outputs, _) = inst.invoke("current_pages", &[], None).unwrap();
    assert_eq!(outputs[0].i32(), Some(64));

    // Case 2: Attempt to grow by 1 more page (64 -> 65 > 64 max pages).
    // Because trap_on_grow_failure(true) is enabled in StoreLimits, exceeding the limit traps!
    // Or if wasmi returns -1, that is also a safe rejection.
    let grow_beyond_res = inst.invoke("try_grow", &[Val::I32(1)], None);
    match grow_beyond_res {
        Err(FfiError::GuestTrap { trap_code }) => {
            // Trapped cleanly as GrowthOperationLimited or similar
            assert!(
                trap_code.contains("Growth") || trap_code.contains("Limited") || trap_code.contains("trap"),
                "Unexpected trap code: {trap_code}"
            );
        }
        Ok((outputs, _)) => {
            // Alternatively, WebAssembly standard memory.grow returns -1 on failure
            assert_eq!(
                outputs[0].i32(),
                Some(-1),
                "Growing beyond 64 pages must return -1 if not trapping"
            );
        }
        Err(other) => panic!("Unexpected error on memory growth: {other:?}"),
    }

    // Confirm page count did NOT exceed 64
    let (outputs, _) = inst.invoke("current_pages", &[], None).unwrap();
    assert!(outputs[0].i32().unwrap() <= 64);

    // Case 3: Huge memory.grow request from fresh instance (e.g. 100,000 pages = 6.4 GB)
    let mut host2 = WitHost::from_wat(MEM_GROW_WAT).expect("Compilation must succeed");
    let inst2 = host2.instance_mut().expect("Instance must exist");
    let huge_grow = inst2.invoke("try_grow", &[Val::I32(100_000)], None);
    match huge_grow {
        Err(FfiError::GuestTrap { .. }) => {
            // Trapped cleanly
        }
        Ok((outputs, _)) => {
            assert_eq!(outputs[0].i32(), Some(-1));
        }
        Err(other) => panic!("Unexpected error on huge memory growth: {other:?}"),
    }

    // Case 4: Host bump-allocator fallback requesting beyond max_memory_pages
    // Initial page is 64 KiB. Asking for 10 MiB allocation (> 4 MiB max) should fail
    let huge_alloc_res = inst2.guest_alloc(10 * 1024 * 1024, 8);
    match huge_alloc_res {
        Err(FfiError::GuestTrap { trap_code }) => {
            assert!(trap_code.contains("GrowthOperationLimited"));
        }
        Err(FfiError::SanitizerViolation { .. }) => {
            // Sanitizer caught buffer capacity
        }
        other => panic!("Allocating 10 MiB should fail, got: {other:?}"),
    }
}
