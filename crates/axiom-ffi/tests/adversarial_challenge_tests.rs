#![forbid(unsafe_code)]

//! Adversarial Challenge Test Harness for Milestone P2-M5a (`crates/axiom-ffi`).
//!
//! Stress-tests and empirically verifies:
//! 1. Capability Security Adversarial Testing (forged tokens, capability mismatches, missing tokens).
//! 2. Memory Boundary Sanitizer Bypass Attacks (integer wrap-around, misaligned reads, buffer explosion, invalid UTF-8).
//! 3. BLAS DGEMM Numerical Precision (identity, rectangular 2x3x2, alpha/beta scaling, zero matrices, negative floats).
//! 4. Concurrency & Isolation across multiple parallel sandboxes.

use std::thread;

use axiom_ffi::{
    CapFfi, CapFfiToken, FfiCapabilityGate, FfiError, MemorySanitizer, SanitizerError, WitHost,
};
use axiom_verify::EffectLabel;

const MATH_ORACLE_WAT: &str = include_str!("../../../fixtures/ffi/math_oracle.wat");

// ============================================================================
// 1. Capability Security Adversarial Testing
// ============================================================================

#[test]
fn test_adversarial_forged_capability_token_signature_tampering() {
    let mut host = WitHost::from_wat(MATH_ORACLE_WAT).expect("Host creation must succeed");

    // 1. Generate legitimate token for math-oracle
    let legit_token = CapFfiToken::new("math-oracle");
    assert!(legit_token.is_valid());
    assert!(legit_token.authorizes("math-oracle"));

    // 2. Tamper with token signature via JSON deserialization
    let mut json_val: serde_json::Value = serde_json::to_value(&legit_token).unwrap();
    {
        let sig_arr = json_val
            .get_mut("signature")
            .and_then(|v| v.as_array_mut())
            .expect("Token must serialize with signature array");
        // Flip the first byte of the BLAKE3 signature
        let original_byte = sig_arr[0].as_u64().unwrap();
        sig_arr[0] = serde_json::Value::from(original_byte ^ 0x01);
    }

    let forged_token: CapFfiToken =
        serde_json::from_value(json_val).expect("Deserialization of forged token succeeds");

    // Assert that the forged token fails verification
    assert!(
        !forged_token.is_valid(),
        "Forged capability token must be invalid"
    );
    assert!(
        !forged_token.authorizes("math-oracle"),
        "Forged capability token must not authorize math-oracle"
    );

    // 3. Attempt invoking host call with forged token
    let call_res = host.call_add_u64(&forged_token, 100, 200);
    match call_res {
        Err(err @ FfiError::MissingCapability { .. }) => {
            assert_eq!(
                err.diagnostic_code(),
                "E0302_UNAUTHORIZED_CAPABILITY",
                "Diagnostic code must match E0302"
            );
            assert_eq!(
                err.jsonrpc_code(),
                -32003,
                "JSON-RPC error code must be -32003"
            );
        }
        other => panic!("Expected MissingCapability error on forged token, got: {other:?}"),
    }
}

#[test]
fn test_adversarial_forged_interface_swap_attack() {
    let mut host = WitHost::from_wat(MATH_ORACLE_WAT).expect("Host creation must succeed");

    // 1. Generate legitimate token for crypto-oracle
    let crypto_token = CapFfiToken::new("crypto-oracle");
    assert!(crypto_token.is_valid());

    // 2. Attacker modifies interface field to "math-oracle" without recomputing signature
    let mut json_val = serde_json::to_value(&crypto_token).unwrap();
    json_val["interface"] = serde_json::Value::from("math-oracle");

    let forged_token: CapFfiToken =
        serde_json::from_value(json_val).expect("Deserialization succeeds");

    assert!(!forged_token.is_valid(), "Signature must not match altered interface");
    assert!(!forged_token.authorizes("math-oracle"));

    // 3. Host call must be rejected
    let err = host.call_add_u64(&forged_token, 5, 5).unwrap_err();
    assert_eq!(err.diagnostic_code(), "E0302_UNAUTHORIZED_CAPABILITY");
    assert_eq!(err.jsonrpc_code(), -32003);
}

#[test]
fn test_adversarial_wildcard_token_tampering() {
    let wildcard = CapFfiToken::wildcard();
    assert!(wildcard.is_valid());

    // Tamper signature of wildcard token
    let mut json_val = serde_json::to_value(&wildcard).unwrap();
    json_val["signature"][0] = serde_json::Value::from(99u64);

    let forged_wildcard: CapFfiToken = serde_json::from_value(json_val).unwrap();
    assert!(!forged_wildcard.is_valid());
    assert!(!forged_wildcard.authorizes("math-oracle"));
    assert!(!forged_wildcard.authorizes("any-interface"));
}

#[test]
fn test_adversarial_capability_mismatch_and_missing() {
    let mut host = WitHost::from_wat(MATH_ORACLE_WAT).expect("Host creation must succeed");

    // 1. Capability mismatch: holds crypto-oracle, targets math-oracle
    let crypto_cap = CapFfiToken::new("crypto-oracle");
    let err_mismatch = host.call_add_u64(&crypto_cap, 1, 2).unwrap_err();
    assert_eq!(err_mismatch.diagnostic_code(), "E0302_UNAUTHORIZED_CAPABILITY");
    assert_eq!(err_mismatch.jsonrpc_code(), -32003);

    // 2. Missing capability: ungated call attempt
    let err_missing = host.call_add_u64_ungated(1, 2).unwrap_err();
    assert_eq!(err_missing.diagnostic_code(), "E0302_UNAUTHORIZED_CAPABILITY");
    assert_eq!(err_missing.jsonrpc_code(), -32003);

    // 3. Capability gate with empty tokens
    let empty_gate = FfiCapabilityGate::default();
    let err_gate = empty_gate.check_authorization("math-oracle").unwrap_err();
    assert_eq!(err_gate.diagnostic_code(), "E0302_UNAUTHORIZED_CAPABILITY");
    assert_eq!(err_gate.jsonrpc_code(), -32003);

    // 4. Gate with capability but missing EffectLabel
    let gate_missing_eff = FfiCapabilityGate::new(
        vec![CapFfiToken::new("math-oracle")],
        vec![EffectLabel::Ffi(Some("other-oracle".to_string()))],
    );
    let err_eff = gate_missing_eff.check_authorization("math-oracle").unwrap_err();
    assert_eq!(err_eff.diagnostic_code(), "E0301_EFFECT_ROW_VIOLATION");
    assert_eq!(err_eff.jsonrpc_code(), -32003);
}

// ============================================================================
// 2. Boundary Sanitizer Bypass Attacks
// ============================================================================

#[test]
fn test_adversarial_sanitizer_integer_wraparound() {
    let sanitizer = MemorySanitizer::new();
    let host = WitHost::from_wat(MATH_ORACLE_WAT).unwrap();
    let memory = host.get_memory().unwrap();
    let ctx = host.get_context().unwrap();

    // Attack 1: ptr = 0xFFFF_FFF0, byte_len = 32 (exceeds u32::MAX = 0x1_0000_0010)
    let err = sanitizer
        .validate_slice_range::<u8, _>(&memory, ctx, 0xFFFF_FFF0, 32)
        .unwrap_err();
    assert_eq!(
        err,
        SanitizerError::PointerOverflow {
            ptr: 0xFFFF_FFF0,
            byte_len: 32,
        }
    );

    // Attack 2: ptr = 0xFFFF_FFF0, element_count = 4 of f64 (4 * 8 = 32 bytes)
    // Pointer is naturally 8-byte aligned (0xFFFF_FFF0 % 8 == 0), so it bypasses alignment check
    // but MUST be trapped by pointer arithmetic overflow
    let err_f64 = sanitizer
        .validate_slice_range::<f64, _>(&memory, ctx, 0xFFFF_FFF0, 4)
        .unwrap_err();
    assert_eq!(
        err_f64,
        SanitizerError::PointerOverflow {
            ptr: 0xFFFF_FFF0,
            byte_len: 32,
        }
    );

    // Attack 3: Huge element count causing count * sizeof(T) arithmetic overflow
    let err_count_overflow = sanitizer
        .validate_slice_range::<f64, _>(&memory, ctx, 1024, 0x2000_0000)
        .unwrap_err();
    assert_eq!(
        err_count_overflow,
        SanitizerError::PointerOverflow {
            ptr: 1024,
            byte_len: 0x2000_0000,
        }
    );

    // Attack 4: Near u32::MAX pointer
    let err_edge = sanitizer
        .validate_slice_range::<u8, _>(&memory, ctx, u32::MAX, 1)
        .unwrap_err();
    assert!(matches!(err_edge, SanitizerError::PointerOverflow { .. }));
}

#[test]
fn test_adversarial_sanitizer_misaligned_pointer_reads() {
    let sanitizer = MemorySanitizer::new();
    let host = WitHost::from_wat(MATH_ORACLE_WAT).unwrap();
    let memory = host.get_memory().unwrap();
    let ctx = host.get_context().unwrap();

    // f64 requires 8-byte alignment (align_of::<f64>() == 8)
    // Stress-test non-aligned offsets: 1, 3, 5, 7, and intermediate 2, 4, 6
    for offset in [1u32, 2, 3, 4, 5, 6, 7, 9, 11, 13, 15] {
        let err = sanitizer
            .validate_slice_range::<f64, _>(&memory, ctx, offset, 1)
            .unwrap_err();
        assert_eq!(
            err,
            SanitizerError::MisalignedPointer {
                ptr: offset,
                required_alignment: 8,
            },
            "Offset {offset} must fail with 8-byte misalignment"
        );
    }

    // u32 requires 4-byte alignment
    for offset in [1u32, 2, 3, 5, 6, 7] {
        let err = sanitizer
            .validate_slice_range::<u32, _>(&memory, ctx, offset, 1)
            .unwrap_err();
        assert_eq!(
            err,
            SanitizerError::MisalignedPointer {
                ptr: offset,
                required_alignment: 4,
            },
            "Offset {offset} must fail with 4-byte misalignment"
        );
    }
}

#[test]
fn test_adversarial_sanitizer_buffer_capacity_explosion() {
    let sanitizer = MemorySanitizer::new();
    let host = WitHost::from_wat(MATH_ORACLE_WAT).unwrap();
    let memory = host.get_memory().unwrap();
    let ctx = host.get_context().unwrap();

    let max_cap = sanitizer.max_buffer_bytes();
    assert_eq!(max_cap, 16 * 1024 * 1024, "Default cap must be 16 MiB");

    // Attack 1: Request 32 MiB buffer (33,554,432 bytes)
    let thirty_two_mb = 32 * 1024 * 1024;
    let err = sanitizer
        .validate_slice_range::<u8, _>(&memory, ctx, 1024, thirty_two_mb as u32)
        .unwrap_err();
    assert_eq!(
        err,
        SanitizerError::BufferCapacityExceeded {
            requested_bytes: thirty_two_mb,
            max_allowed_bytes: max_cap,
        }
    );

    // Attack 2: Boundary + 1 byte (16 MiB + 1 byte = 16_777_217 bytes)
    let one_byte_over = max_cap + 1;
    let err_edge = sanitizer
        .validate_slice_range::<u8, _>(&memory, ctx, 1024, one_byte_over as u32)
        .unwrap_err();
    assert_eq!(
        err_edge,
        SanitizerError::BufferCapacityExceeded {
            requested_bytes: one_byte_over,
            max_allowed_bytes: max_cap,
        }
    );
}

#[test]
fn test_adversarial_invalid_utf8_injection() {
    let sanitizer = MemorySanitizer::new();
    let mut host = WitHost::from_wat(MATH_ORACLE_WAT).unwrap();
    let memory = host.get_memory().unwrap();

    // Adversarial payloads: invalid UTF-8 byte sequences
    let test_payloads: Vec<&[u8]> = vec![
        &[0xFF, 0xFE, 0xFD],             // Invalid start bytes
        &[0xC0, 0x80],                   // Overlong ASCII NUL
        &[0xE0, 0x80, 0x80],             // Overlong sequence
        &[0xED, 0xA0, 0x80],             // UTF-16 surrogate half
        &[0xF4, 0x90, 0x80, 0x80],       // Out of Unicode range (> 0x10FFFF)
        &[b'h', b'e', b'l', b'l', 0xFF], // Valid prefix followed by bad byte
    ];

    for payload in test_payloads {
        let inst = host.instance_mut().unwrap();
        let ptr = inst.guest_alloc(payload.len(), 1).unwrap();
        memory.write(&mut inst.store, ptr as usize, payload).unwrap();

        // 1. MemorySanitizer::read_string
        let err = sanitizer
            .read_string(&memory, &inst.store, ptr, payload.len() as u32)
            .unwrap_err();
        assert!(
            matches!(err, SanitizerError::InvalidUtf8 { .. }),
            "Payload {payload:?} must fail with InvalidUtf8"
        );

        // 2. FfiError conversion mapping
        let ffi_err: FfiError = err.into();
        assert_eq!(ffi_err.diagnostic_code(), "E0704_SANITIZER_VIOLATION");
        assert_eq!(ffi_err.jsonrpc_code(), -32000);

        // 3. WasmMemory32::read_string directly
        let wasm_mem = inst.memory().unwrap();
        let wasm_err = wasm_mem
            .read_string(&inst.store, ptr, payload.len() as u32)
            .unwrap_err();
        assert_eq!(wasm_err.diagnostic_code(), "E0704_SANITIZER_VIOLATION");
    }
}

// ============================================================================
// 3. BLAS DGEMM Numerical Precision
// ============================================================================

fn max_abs_diff(a: &[f64], b: &[f64]) -> f64 {
    assert_eq!(a.len(), b.len());
    a.iter()
        .zip(b.iter())
        .map(|(x, y)| (x - y).abs())
        .fold(0.0, f64::max)
}

#[test]
fn test_blas_dgemm_identity_matrices() {
    let mut host = WitHost::from_wat(MATH_ORACLE_WAT).unwrap();
    let cap = CapFfi::new("math-oracle");

    // Case 1: 3x3 Identity * 3x3 Identity -> 3x3 Identity
    #[rustfmt::skip]
    let eye3 = vec![
        1.0, 0.0, 0.0,
        0.0, 1.0, 0.0,
        0.0, 0.0, 1.0,
    ];
    let mut c = vec![0.0; 9];
    host.call_dgemm(&cap, false, false, 3, 3, 3, 1.0, &eye3, &eye3, 0.0, &mut c)
        .expect("DGEMM must succeed");
    assert_eq!(c, eye3, "I3 * I3 must equal I3");

    // Case 2: I3 * M = M
    #[rustfmt::skip]
    let m_mat = vec![
        1.25, -3.50,  5.75,
        7.125, -9.0,  1.50,
        -2.25, 3.375, -4.50,
    ];
    let mut c_m = vec![0.0; 9];
    host.call_dgemm(&cap, false, false, 3, 3, 3, 1.0, &eye3, &m_mat, 0.0, &mut c_m)
        .expect("DGEMM must succeed");
    assert!(
        max_abs_diff(&c_m, &m_mat) <= 1e-12,
        "I3 * M must equal M with 0 precision loss"
    );

    // Case 3: M * I3 = M
    let mut c_m2 = vec![0.0; 9];
    host.call_dgemm(&cap, false, false, 3, 3, 3, 1.0, &m_mat, &eye3, 0.0, &mut c_m2)
        .expect("DGEMM must succeed");
    assert!(
        max_abs_diff(&c_m2, &m_mat) <= 1e-12,
        "M * I3 must equal M with 0 precision loss"
    );
}

#[test]
fn test_blas_dgemm_rectangular_and_scaling() {
    let mut host = WitHost::from_wat(MATH_ORACLE_WAT).unwrap();
    let cap = CapFfi::new("math-oracle");

    // Rectangular matrices: m=2, k=3, n=2 (2x3 * 3x2 -> 2x2)
    // A (2x3):
    // [  1.5, -2.0,  0.5 ]
    // [ -0.5,  3.0, -1.0 ]
    let a = vec![1.5, -2.0, 0.5, -0.5, 3.0, -1.0];

    // B (3x2):
    // [  2.0, -1.0 ]
    // [  0.5,  4.0 ]
    // [ -3.0,  2.0 ]
    let b = vec![2.0, -1.0, 0.5, 4.0, -3.0, 2.0];

    // Mathematical reference product A * B:
    // C[0,0] = 1.5*2.0 + (-2.0)*0.5 + 0.5*(-3.0) = 3.0 - 1.0 - 1.5 = 0.5
    // C[0,1] = 1.5*(-1.0) + (-2.0)*4.0 + 0.5*2.0 = -1.5 - 8.0 + 1.0 = -8.5
    // C[1,0] = (-0.5)*2.0 + 3.0*0.5 + (-1.0)*(-3.0) = -1.0 + 1.5 + 3.0 = 3.5
    // C[1,1] = (-0.5)*(-1.0) + 3.0*4.0 + (-1.0)*2.0 = 0.5 + 12.0 - 2.0 = 10.5
    let expected_ab = vec![0.5, -8.5, 3.5, 10.5];

    // 1. Unscaled product: alpha = 1.0, beta = 0.0
    let mut c_unscaled = vec![0.0; 4];
    host.call_dgemm(&cap, false, false, 2, 2, 3, 1.0, &a, &b, 0.0, &mut c_unscaled)
        .expect("DGEMM rectangular unscaled");
    assert!(
        max_abs_diff(&c_unscaled, &expected_ab) <= 1e-12,
        "Rectangular DGEMM product mismatch"
    );

    // 2. Scaling with alpha = 2.5 and beta = -1.5
    // Initial C:
    // [  1.0, 2.0 ]
    // [ -1.0, 0.5 ]
    let mut c_scaled = vec![1.0, 2.0, -1.0, 0.5];

    // Expected: C = 2.5 * (A * B) + (-1.5) * C_init
    // C[0,0] = 2.5 * 0.5 + (-1.5) * 1.0 = 1.25 - 1.5 = -0.25
    // C[0,1] = 2.5 * (-8.5) + (-1.5) * 2.0 = -21.25 - 3.0 = -24.25
    // C[1,0] = 2.5 * 3.5 + (-1.5) * (-1.0) = 8.75 + 1.5 = 10.25
    // C[1,1] = 2.5 * 10.5 + (-1.5) * 0.5 = 26.25 - 0.75 = 25.5
    let expected_scaled = vec![-0.25, -24.25, 10.25, 25.5];

    host.call_dgemm(&cap, false, false, 2, 2, 3, 2.5, &a, &b, -1.5, &mut c_scaled)
        .expect("DGEMM scaled");
    assert!(
        max_abs_diff(&c_scaled, &expected_scaled) <= 1e-12,
        "DGEMM alpha/beta scaling precision mismatch"
    );
}

#[test]
fn test_blas_dgemm_zero_matrices_and_negative_floats() {
    let mut host = WitHost::from_wat(MATH_ORACLE_WAT).unwrap();
    let cap = CapFfi::new("math-oracle");

    // Case 1: A = 0, B != 0 -> C = 0
    let a_zero = vec![0.0; 6];
    let b_nonzero = vec![1.0, 2.0, 3.0, 4.0, 5.0, 6.0];
    let mut c = vec![99.0; 4];
    host.call_dgemm(&cap, false, false, 2, 2, 3, 1.0, &a_zero, &b_nonzero, 0.0, &mut c)
        .expect("Zero A DGEMM");
    assert_eq!(c, vec![0.0; 4], "0 * B must equal 0");

    // Case 2: A != 0, B = 0 -> C = 0
    let b_zero = vec![0.0; 6];
    let mut c2 = vec![99.0; 4];
    host.call_dgemm(&cap, false, false, 2, 2, 3, 1.0, &b_nonzero, &b_zero, 0.0, &mut c2)
        .expect("Zero B DGEMM");
    assert_eq!(c2, vec![0.0; 4], "A * 0 must equal 0");

    // Case 3: alpha = 0.0, beta = 1.0 -> C unchanged
    let c_orig = vec![10.0, 20.0, 30.0, 40.0];
    let mut c_preserved = c_orig.clone();
    host.call_dgemm(&cap, false, false, 2, 2, 3, 0.0, &b_nonzero, &b_nonzero, 1.0, &mut c_preserved)
        .expect("alpha=0 DGEMM");
    assert_eq!(c_preserved, c_orig, "alpha=0, beta=1 must preserve C");

    // Case 4: Negative floats with exact cancellation
    // A = [1.0, -1.0], B = [1.0, 1.0]^T -> A * B = 1*1 + (-1)*1 = 0.0
    let a_cancel = vec![1.0, -1.0];
    let b_cancel = vec![1.0, 1.0];
    let mut c_cancel = vec![5.0];
    host.call_dgemm(&cap, false, false, 1, 1, 2, 1.0, &a_cancel, &b_cancel, 0.0, &mut c_cancel)
        .expect("Cancellation DGEMM");
    assert_eq!(c_cancel[0], 0.0, "1*1 + (-1)*1 must cancel to exactly 0.0");
}

// ============================================================================
// 4. Multi-Threaded Concurrency & Isolation
// ============================================================================

#[test]
fn test_concurrent_independent_sandboxes() {
    let num_threads = 8;
    let mut handles = Vec::with_capacity(num_threads);

    for thread_id in 0..num_threads {
        let handle = thread::spawn(move || {
            let mut host = WitHost::from_wat(MATH_ORACLE_WAT).unwrap();
            let cap = CapFfi::new("math-oracle");

            // Perform repeated DGEMMs
            for iteration in 0..10 {
                let factor = (thread_id as f64 + 1.0) * (iteration as f64 + 1.0);
                let a = vec![factor, 0.0, 0.0, factor];
                let b = vec![1.0, 0.0, 0.0, 1.0];
                let mut c = vec![0.0; 4];

                host.call_dgemm(&cap, false, false, 2, 2, 2, 1.0, &a, &b, 0.0, &mut c)
                    .unwrap();

                assert_eq!(c[0], factor);
                assert_eq!(c[1], 0.0);
                assert_eq!(c[2], 0.0);
                assert_eq!(c[3], factor);
            }
        });
        handles.push(handle);
    }

    for h in handles {
        h.join().expect("Worker thread must not panic");
    }
}
