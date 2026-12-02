#![forbid(unsafe_code)]

//! AXIOM v5.0 Wave 1C — `WitHost` & `SandboxedInstance` Multi-Slice Marshaling Unit Suite.

use axiom_ffi::{FfiError, FfiValue, SandboxConfig, WitHost};

const MULTI_SLICE_WAT: &str = r#"
(module
  (memory (export "memory") 9 64)
  (global $__slice_wp (mut i32) (i32.const 65536))

  (func $axiom_slice_reset (export "axiom_slice_reset")
    (global.set $__slice_wp (i32.const 65536))
  )

  (func $axiom_slice_alloc (export "axiom_slice_alloc") (param $len i64) (result i64)
    (local $w_off i32) (local $new_wp i32) (local $needed_pages i32) (local $cur_pages i32)
    (if (i64.gt_u (local.get $len) (i64.const 458752)) (then (unreachable)))
    (local.set $w_off (global.get $__slice_wp))
    (local.set $new_wp (i32.add (local.get $w_off) (i32.wrap_i64 (local.get $len))))
    (if (i32.gt_u (local.get $new_wp) (i32.const 524288)) (then (unreachable)))
    (local.set $needed_pages (i32.shr_u (i32.add (i32.shl (local.get $new_wp) (i32.const 3)) (i32.const 65535)) (i32.const 16)))
    (local.set $cur_pages (memory.size))
    (if (i32.gt_u (local.get $needed_pages) (local.get $cur_pages))
      (then
        (if (i32.lt_s (memory.grow (i32.sub (local.get $needed_pages) (local.get $cur_pages))) (i32.const 0))
          (then (unreachable))
        )
      )
    )
    (memory.fill (i32.shl (local.get $w_off) (i32.const 3)) (i32.const 0) (i32.shl (i32.wrap_i64 (local.get $len)) (i32.const 3)))
    (global.set $__slice_wp (local.get $new_wp))
    (i64.or (i64.shl (i64.extend_i32_u (local.get $w_off)) (i64.const 32)) (i64.and (local.get $len) (i64.const 4294967295)))
  )

  (func $axiom_slice_write_u64 (export "axiom_slice_write_u64") (param $handle i64) (param $idx i64) (param $bits i64)
    (local $len i64) (local $word i64)
    (local.set $len (i64.and (local.get $handle) (i64.const 4294967295)))
    (if (i64.lt_u (local.get $idx) (local.get $len))
      (then
        (local.set $word (i64.add (i64.shr_u (local.get $handle) (i64.const 32)) (local.get $idx)))
        (i64.store offset=0 align=8 (i32.shl (i32.wrap_i64 (local.get $word)) (i32.const 3)) (local.get $bits))
      )
    )
  )

  (func $axiom_slice_read_u64 (export "axiom_slice_read_u64") (param $handle i64) (param $idx i64) (result i64)
    (local $len i64) (local $word i64)
    (local.set $len (i64.and (local.get $handle) (i64.const 4294967295)))
    (if (i64.lt_u (local.get $idx) (local.get $len))
      (then
        (local.set $word (i64.add (i64.shr_u (local.get $handle) (i64.const 32)) (local.get $idx)))
        (return (i64.load offset=0 align=8 (i32.shl (i32.wrap_i64 (local.get $word)) (i32.const 3))))
      )
    )
    (i64.const 0)
  )

  (func $axpy_f64 (export "axpy_f64") (param $x i64) (param $y i64) (param $alpha f64) (param $out i64) (result i64)
    (local $n i64) (local $i i64) (local $vx f64) (local $vy f64) (local $res f64)
    (local.set $n (i64.and (local.get $out) (i64.const 4294967295)))
    (local.set $i (i64.const 0))
    (block $brk
      (loop $lp
        (br_if $brk (i64.ge_u (local.get $i) (local.get $n)))
        (local.set $vx (f64.reinterpret_i64 (call $axiom_slice_read_u64 (local.get $x) (local.get $i))))
        (local.set $vy (f64.reinterpret_i64 (call $axiom_slice_read_u64 (local.get $y) (local.get $i))))
        (local.set $res (f64.add (f64.mul (local.get $alpha) (local.get $vx)) (local.get $vy)))
        (call $axiom_slice_write_u64 (local.get $out) (local.get $i) (i64.reinterpret_f64 (local.get $res)))
        (local.set $i (i64.add (local.get $i) (i64.const 1)))
        (br $lp)
      )
    )
    (local.get $n)
  )

  (func $fnv1a_u8 (export "fnv1a_u8") (param $buf i64) (result i64)
    (local $n i64) (local $i i64) (local $h i64) (local $b i64)
    (local.set $n (i64.and (local.get $buf) (i64.const 4294967295)))
    (local.set $h (i64.const -3750763034362895579))
    (local.set $i (i64.const 0))
    (block $brk
      (loop $lp
        (br_if $brk (i64.ge_u (local.get $i) (local.get $n)))
        (local.set $b (i64.and (call $axiom_slice_read_u64 (local.get $buf) (local.get $i)) (i64.const 255)))
        (local.set $h (i64.mul (i64.xor (local.get $h) (local.get $b)) (i64.const 1099511628211)))
        (local.set $i (i64.add (local.get $i) (i64.const 1)))
        (br $lp)
      )
    )
    (local.get $h)
  )
)
"#;

// Note: fix `(i64.const 32)` in `$axiom_slice_alloc` above via clean WAT helper below.
fn valid_multi_slice_wat() -> String {
    MULTI_SLICE_WAT.replace("(i32.wrap_i64 (i64.const 32))", "(i64.const 32)")
}

#[test]
fn test_wit_host_multi_slice_axpy_empty_growth_and_500_reset_loop() {
    let wat = valid_multi_slice_wat();
    let mut host = WitHost::from_wat_with_fuel(&wat, 50_000_000).expect("WAT compilation must succeed");

    // 1. Empty slices (`len == 0`)
    let mut empty_args = [
        FfiValue::SliceF64(vec![]),
        FfiValue::SliceF64(vec![]),
        FfiValue::F64(2.5),
        FfiValue::SliceF64(vec![]),
    ];
    let (empty_ret, _) = host
        .invoke_with_slices("axpy_f64", &mut empty_args, None)
        .expect("Empty slice invocation must succeed");
    assert_eq!(empty_ret[0].as_i64(), Some(0));
    assert_eq!(empty_args[3].as_slice_f64(), Some(&[][..]));

    // 2. Dynamic page growth across 3 large slices (`4,096 * 3 = 12,288` words > 1 initial slice page)
    let n = 4096usize;
    let x: Vec<f64> = (0..n).map(|i| (i as f64) * 0.25 - 10.0).collect();
    let y: Vec<f64> = (0..n).map(|i| (i as f64) * -0.5 + 3.0).collect();
    let alpha = 3.5f64;
    let mut big_args = [
        FfiValue::SliceF64(x.clone()),
        FfiValue::SliceF64(y.clone()),
        FfiValue::F64(alpha),
        FfiValue::SliceF64(vec![0.0; n]),
    ];
    let (big_ret, big_stats) = host
        .invoke_with_slices("axpy_f64", &mut big_args, Some(50_000_000))
        .expect("Multi-page axpy_f64 invocation must succeed");
    assert_eq!(big_ret[0].as_i64(), Some(n as i64));
    assert!(
        big_stats.memory_pages_used >= 10,
        "Expected dynamic page growth beyond 9 pages, got {}",
        big_stats.memory_pages_used
    );
    let out_slice = big_args[3].as_slice_f64().unwrap();
    for i in 0..n {
        let expected = alpha * x[i] + y[i];
        assert_eq!(out_slice[i].to_bits(), expected.to_bits());
    }
    let pages_after_first_growth = big_stats.memory_pages_used;

    // 3. 500 sequential calls verifying `axiom_slice_reset()` reclaims bump arena with zero page leaks
    for iter in 0..500u64 {
        let mut args = [
            FfiValue::SliceF64(vec![1.0, 2.0, 3.0, 4.0]),
            FfiValue::SliceF64(vec![10.0, 20.0, 30.0, 40.0]),
            FfiValue::F64(iter as f64),
            FfiValue::SliceF64(vec![0.0; 4]),
        ];
        let (outs, stats) = host
            .invoke_with_slices("axpy_f64", &mut args, None)
            .expect("Loop axpy_f64 must succeed");
        assert_eq!(outs[0].as_i64(), Some(4));
        assert_eq!(
            stats.memory_pages_used, pages_after_first_growth,
            "Slice bump region leaked Wasm pages on iteration {iter}"
        );
        let got = args[3].as_slice_f64().unwrap();
        assert_eq!(got[2], (iter as f64) * 3.0 + 30.0);
    }

    // 4. Byte-slice FNV-1a (`FfiValue::SliceU8`)
    let payload = b"axiom-v50-multi-slice-abi".to_vec();
    let mut expected_fnv: u64 = 0xcbf29ce484222325;
    for &b in &payload {
        expected_fnv ^= b as u64;
        expected_fnv = expected_fnv.wrapping_mul(0x100000001b3);
    }
    let (fnv_out, _) = host
        .call_with_slices("fnv1a_u8", &[FfiValue::SliceU8(payload)], None)
        .expect("fnv1a_u8 call_with_slices must succeed");
    assert_eq!(fnv_out[0].as_i64().unwrap() as u64, expected_fnv);
}

#[test]
fn test_wit_host_multi_slice_enforces_max_buffer_bytes_before_alloc() {
    let wat = valid_multi_slice_wat();
    let wasm_bytes = wat::parse_str(&wat).unwrap();
    let cfg = SandboxConfig {
        max_buffer_bytes: 64, // 8 words max
        ..Default::default()
    };
    let host = WitHost::new(cfg);
    let mut inst = host.instantiate(&wasm_bytes).unwrap();

    let mut oversized = [
        FfiValue::SliceU64(vec![1u64; 16]),
        FfiValue::SliceU64(vec![2u64; 16]),
        FfiValue::F64(1.0),
        FfiValue::SliceU64(vec![0u64; 16]),
    ];
    let err = inst
        .invoke_with_slices("axpy_f64", &mut oversized, None)
        .expect_err("Oversized slice must fail MemorySanitizer pre-check");
    assert!(matches!(err, FfiError::SanitizerViolation { .. }));
}
