#![forbid(unsafe_code)]

use axiom_ffi::{CapFfiToken, FfiError, SandboxConfig, WitHost};

/// Spy guest module that increments a global counter every time `axiom_guest_alloc` is called.
const SPY_ALLOC_WAT: &str = r#"
(module
  (memory (export "memory") 2)
  (global $alloc_calls (mut i32) (i32.const 0))
  (global $next_ptr (mut i32) (i32.const 1024))

  (func (export "get_alloc_calls") (result i32)
    (global.get $alloc_calls)
  )

  (func (export "axiom_guest_alloc") (param $size i32) (param $align i32) (result i32)
    (local $ptr i32)
    (global.set $alloc_calls (i32.add (global.get $alloc_calls) (i32.const 1)))
    (local.set $ptr (global.get $next_ptr))
    (global.set $next_ptr (i32.add (global.get $next_ptr) (i32.const 256)))
    (local.get $ptr)
  )

  (func (export "vector_dot_product") (param i32 i32 i32) (result f64)
    (f64.const 42.0)
  )

  (func (export "dgemm_sandboxed") (param i32 i32 i32 i32 i32 f64 i32 i32 f64 i32)
    nop
  )

  (func (export "string_reverse") (param i32 i32 i32)
    nop
  )
)
"#;

/// Malicious guest allocator returning overlapping/aliased pointer `1024` on every call!
const ALIASED_ALLOC_WAT: &str = r#"
(module
  (memory (export "memory") 2)
  (func (export "axiom_guest_alloc") (param i32 i32) (result i32)
    (i32.const 1024)
  )
  (func (export "vector_dot_product") (param i32 i32 i32) (result f64)
    (f64.const 0.0)
  )
  (func (export "dgemm_sandboxed") (param i32 i32 i32 i32 i32 f64 i32 i32 f64 i32)
    nop
  )
  (func (export "string_reverse") (param i32 i32 i32)
    nop
  )
)
"#;

/// Malicious guest allocator returning a misaligned pointer (`1025`, not 8-byte aligned for `f64`).
const MISALIGNED_ALLOC_WAT: &str = r#"
(module
  (memory (export "memory") 2)
  (func (export "axiom_guest_alloc") (param i32 i32) (result i32)
    (i32.const 1025)
  )
  (func (export "vector_dot_product") (param i32 i32 i32) (result f64)
    (f64.const 0.0)
  )
)
"#;

/// Malicious guest allocator containing an infinite loop to test bounded allocator fuel.
const RUNAWAY_ALLOC_WAT: &str = r#"
(module
  (memory (export "memory") 2)
  (func (export "axiom_guest_alloc") (param i32 i32) (result i32)
    (loop $inf
      br $inf
    )
    (i32.const 1024)
  )
  (func (export "vector_dot_product") (param i32 i32 i32) (result f64)
    (f64.const 0.0)
  )
)
"#;

#[test]
fn test_swm_039_bounds_checked_before_untrusted_guest_alloc() {
    // Use default host (16 MiB cap): 2_500_000 f64s = 20_000_000 bytes > 16 MiB!
    let mut default_host = WitHost::from_wat(SPY_ALLOC_WAT).unwrap();
    let cap = CapFfiToken::new("math-oracle");

    let huge_vec = vec![1.0f64; 2_500_000];
    let err_dot = default_host
        .call_vector_dot_product(&cap, &huge_vec, &huge_vec)
        .expect_err("Oversized vector_dot_product must fail before guest_alloc");
    assert_eq!(err_dot.diagnostic_code(), "E0704_SANITIZER_VIOLATION");
    assert_eq!(
        default_host.call_func_no_args("get_alloc_calls").unwrap(),
        0,
        "axiom_guest_alloc MUST NOT be called when ingress buffer exceeds max_buffer_bytes"
    );

    let big_str = "x".repeat(17 * 1024 * 1024);
    let err_str = default_host
        .call_string_reverse(&cap, &big_str)
        .expect_err("Oversized string_reverse must fail before guest_alloc");
    assert_eq!(err_str.diagnostic_code(), "E0704_SANITIZER_VIOLATION");
    assert_eq!(
        default_host.call_func_no_args("get_alloc_calls").unwrap(),
        0,
        "axiom_guest_alloc MUST NOT be called when string exceeds max_buffer_bytes"
    );

    let mut huge_c = vec![0.0f64; 2_500_000];
    let one = vec![1.0f64; 2_500_000];
    let scalar = [1.0f64; 1];
    let err_dgemm = default_host
        .call_dgemm(
            &cap,
            false,
            false,
            2_500_000,
            1,
            1,
            1.0,
            &one,
            &scalar,
            0.0,
            &mut huge_c,
        )
        .expect_err("Oversized dgemm must fail before guest_alloc");
    assert_eq!(err_dgemm.diagnostic_code(), "E0704_SANITIZER_VIOLATION");
    assert_eq!(
        default_host.call_func_no_args("get_alloc_calls").unwrap(),
        0,
        "axiom_guest_alloc MUST NOT be called when dgemm matrix exceeds max_buffer_bytes"
    );
}

#[test]
fn test_swm_039_aliased_misaligned_and_runaway_guest_allocator_rejected() {
    let cap = CapFfiToken::new("math-oracle");

    // 1. Overlapping / aliased guest pointers rejected
    let mut aliased_host = WitHost::from_wat(ALIASED_ALLOC_WAT).unwrap();
    let err_alias_dot = aliased_host
        .call_vector_dot_product(&cap, &[1.0, 2.0], &[3.0, 4.0])
        .expect_err("Aliased guest pointers in vector_dot_product must fail");
    assert_eq!(err_alias_dot.diagnostic_code(), "E0704_SANITIZER_VIOLATION");
    assert!(err_alias_dot.to_string().contains("overlapping"));

    let mut c = [0.0f64; 4];
    let err_alias_dgemm = aliased_host
        .call_dgemm(
            &cap,
            false,
            false,
            2,
            2,
            2,
            1.0,
            &[1.0; 4],
            &[1.0; 4],
            0.0,
            &mut c,
        )
        .expect_err("Aliased guest pointers in dgemm must fail");
    assert_eq!(err_alias_dgemm.diagnostic_code(), "E0704_SANITIZER_VIOLATION");

    let err_alias_str = aliased_host
        .call_string_reverse(&cap, "hello")
        .expect_err("Aliased guest pointers in string_reverse must fail");
    assert_eq!(err_alias_str.diagnostic_code(), "E0704_SANITIZER_VIOLATION");

    // 2. Misaligned guest pointer rejected
    let mut misaligned_host = WitHost::from_wat(MISALIGNED_ALLOC_WAT).unwrap();
    let err_align = misaligned_host
        .call_vector_dot_product(&cap, &[1.0, 2.0], &[3.0, 4.0])
        .expect_err("Misaligned f64 pointer from guest_alloc must fail");
    assert_eq!(err_align.diagnostic_code(), "E0704_SANITIZER_VIOLATION");

    // 3. Runaway guest allocator halted by bounded allocator fuel
    let mut runaway_host = WitHost::from_wat_with_fuel(RUNAWAY_ALLOC_WAT, 5_000).unwrap();
    let err_fuel = runaway_host
        .call_vector_dot_product(&cap, &[1.0, 2.0], &[3.0, 4.0])
        .expect_err("Infinite loop in guest_alloc must trap with FuelExhausted");
    match err_fuel {
        FfiError::FuelExhausted { gas_budget } => {
            assert_eq!(gas_budget, 5_000, "Must report actual allocator fuel budget");
        }
        other => panic!("Expected FuelExhausted, got {other:?}"),
    }
}

/// Guest module WITHOUT `axiom_guest_alloc` so `WitHost` uses its host-managed fallback bump allocator.
/// Reads both the first and last element of each slice to verify the entire allocated range is mapped and written.
const FALLBACK_BUMP_WAT: &str = r#"
(module
  (memory (export "memory") 2)
  (func (export "add_u64") (param $a i64) (param $b i64) (result i64)
    (i64.add (local.get $a) (local.get $b))
  )
  (func (export "vector_dot_product") (param $ptr_a i32) (param $ptr_b i32) (param $len i32) (result f64)
    (local $last_off i32)
    (local.set $last_off (i32.shl (i32.sub (local.get $len) (i32.const 1)) (i32.const 3)))
    (f64.add
      (f64.mul (f64.load (local.get $ptr_a)) (f64.load (local.get $ptr_b)))
      (f64.mul
        (f64.load (i32.add (local.get $ptr_a) (local.get $last_off)))
        (f64.load (i32.add (local.get $ptr_b) (local.get $last_off)))
      )
    )
  )
)
"#;

#[inline(never)]
fn compile_wat_bytes(wat_src: &str) -> Vec<u8> {
    wat::parse_str(wat_src).unwrap()
}

#[test]
fn test_swm_039_bump_offset_reset_parameterized_interface_and_result_getters() {
    // 1. Unloaded WitHost getters return Err instead of panicking
    let mut empty_host = WitHost::new(SandboxConfig::default());
    assert!(empty_host.get_memory().is_err());
    assert!(empty_host.get_context().is_err());
    assert!(empty_host.get_context_mut().is_err());

    // 2. 80 consecutive 64 KiB calls on fallback bump allocator succeed within 4 MiB page cap
    let wasm_bytes = compile_wat_bytes(FALLBACK_BUMP_WAT);
    let mut host = WitHost::from_wasm_bytes(&wasm_bytes)
        .expect("Binary .wasm loading must succeed")
        .with_interface("custom-linalg");

    let wrong_cap = CapFfiToken::new("math-oracle");
    assert!(
        host.call_add_u64(&wrong_cap, 1, 2).is_err(),
        "math-oracle cap must not authorize custom-linalg host"
    );

    let custom_cap = CapFfiToken::parse("CapFFI<\"custom-linalg\">").unwrap();
    assert_eq!(host.call_add_u64(&custom_cap, 20, 22).unwrap(), 42);

    // 4_096 f64s * 8 = 32 KiB per vector -> 64 KiB per call; 80 calls = 5.12 MiB > 4 MiB cap!
    let vec_a = vec![1.0f64; 4_096];
    let vec_b = vec![2.0f64; 4_096];
    for _ in 0..80 {
        let dot = host
            .call_vector_dot_product(&custom_cap, &vec_a, &vec_b)
            .expect("Repeated calls must reset bump_alloc_offset without exhausting 4 MiB");
        assert_eq!(dot, 4.0);
    }
}
