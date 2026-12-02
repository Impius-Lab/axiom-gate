#![forbid(unsafe_code)]

//! Comprehensive 6-suite verification test harness for WASI 0.2 / WIT Sandboxed FFI.
//!
//! Suites:
//! 1. WIT Schema Parsing & AST Validation
//! 2. `CapFFI` Capability Gating & Effect Row Authorization
//! 3. Sandbox Numerical Accuracy (DGEMM, dot product, u64 addition, string reverse)
//! 4. Guest Trap Containment & Host Isolation (OOB read/write, div-by-zero, unreachable)
//! 5. Deterministic Fuel Metering & Runaway Loop Exhaustion
//! 6. Dynamic Memory Boundary & Shape Sanitizers

use axiom_ffi::{
    CapFfi, FfiCapabilityGate, FfiError, MemorySanitizer, SanitizerError, WitHost, WitParser,
    WitType,
};
use axiom_verify::EffectLabel;

// ============================================================================
// Suite 1: WIT Schema Parsing & AST Validation
// ============================================================================

#[test]
fn test_wit_schema_parsing_valid() {
    let schema_text = include_str!("../../../fixtures/ffi/axiom_ffi.wit");
    let package = WitParser::parse_str(schema_text).expect("Valid WIT schema must parse");

    assert_eq!(package.name, "axiom:ffi@0.1.0");
    assert_eq!(package.namespace, "axiom");
    assert_eq!(package.package_name, "ffi");
    assert_eq!(package.version, Some("0.1.0".to_string()));

    let iface = package
        .find_interface("math-oracle")
        .expect("math-oracle interface must exist");

    // Verify record
    let record = iface
        .find_record("matrix-shape")
        .expect("matrix-shape record must exist");
    assert_eq!(record.fields.len(), 2);
    assert_eq!(record.fields[0].name, "rows");
    assert_eq!(record.fields[0].ty, WitType::U32);
    assert_eq!(record.fields[1].name, "cols");
    assert_eq!(record.fields[1].ty, WitType::U32);

    // Verify functions
    let add_fn = iface
        .find_func("add-u64")
        .expect("add-u64 function must exist");
    assert_eq!(add_fn.params.len(), 2);
    assert_eq!(add_fn.params[0].name, "a");
    assert_eq!(add_fn.params[0].ty, WitType::U64);
    assert_eq!(add_fn.params[1].name, "b");
    assert_eq!(add_fn.params[1].ty, WitType::U64);
    assert_eq!(add_fn.ret_type, Some(WitType::U64));

    let dot_fn = iface
        .find_func("vector-dot-product")
        .expect("vector-dot-product must exist");
    assert_eq!(dot_fn.params.len(), 2);

    let dgemm_fn = iface
        .find_func("dgemm-sandboxed")
        .expect("dgemm-sandboxed must exist");
    assert_eq!(dgemm_fn.params.len(), 10);

    let rev_fn = iface
        .find_func("string-reverse")
        .expect("string-reverse must exist");
    assert_eq!(rev_fn.params.len(), 1);
    assert_eq!(rev_fn.ret_type, Some(WitType::String));

    // Verify world
    assert_eq!(package.worlds.len(), 1);
    let world = &package.worlds[0];
    assert_eq!(world.name, "axiom-runtime");
    assert_eq!(world.imports.len(), 1);
    assert_eq!(world.exports.len(), 1);
}

#[test]
fn test_wit_schema_parsing_adversarial_syntax_errors() {
    let invalid_schemas = [
        "package;",                               // Missing identifier
        "interface foo { bar: func(x: unknown);", // Unclosed brace, unknown type
        "world w { import 123; }",                // Invalid identifier
        "package ns:pkg@1.0; interface a { /* unclosed block comment }",
    ];
    for bad in invalid_schemas {
        assert!(
            WitParser::parse_str(bad).is_err(),
            "Invalid WIT schema must return Err"
        );
    }
}

// ============================================================================
// Suite 2: CapFFI Authorization Gating & Effect Row Enforcement
// ============================================================================

#[test]
fn test_cap_ffi_authorization_gate() {
    let mut host = WitHost::from_wat(include_str!("../../../fixtures/ffi/math_oracle.wat"))
        .expect("Host creation must succeed");

    // Case 1: Caller holds CapFFI<"math-oracle"> -> Execution succeeds
    let cap = CapFfi::new("math-oracle");
    let res = host.call_add_u64(&cap, 40, 2);
    assert_eq!(res.expect("Authorized call must succeed"), 42);

    // Case 2: Caller has no capability -> Rejected immediately
    let missing_cap = host.call_add_u64_ungated(40, 2);
    match missing_cap {
        Err(FfiError::MissingCapability { interface, .. }) => {
            assert_eq!(interface, "math-oracle");
        }
        other => panic!("Expected MissingCapability, got {other:?}"),
    }

    // Case 3: Caller holds mismatched capability CapFFI<"crypto-oracle"> -> Rejected
    let wrong_cap = CapFfi::new("crypto-oracle");
    let mismatch = host.call_add_u64(&wrong_cap, 40, 2);
    match mismatch {
        Err(FfiError::MissingCapability { interface, .. }) => {
            assert_eq!(interface, "math-oracle");
        }
        other => panic!("Expected MissingCapability, got {other:?}"),
    }

    // Case 4: Wildcard token authorizes any interface
    let wildcard_cap = CapFfi::wildcard();
    let wildcard_res = host.call_add_u64(&wildcard_cap, 15, 27);
    assert_eq!(wildcard_res.expect("Wildcard token must succeed"), 42);

    // Case 5: Static Effect Row gate validation
    let gate_ok = FfiCapabilityGate::new(
        vec![CapFfi::new("math-oracle")],
        vec![EffectLabel::Ffi(Some("math-oracle".to_string()))],
    );
    assert!(gate_ok.check_authorization("math-oracle").is_ok());

    let gate_missing_eff = FfiCapabilityGate::new(
        vec![CapFfi::new("math-oracle")],
        vec![EffectLabel::Io], // Missing Ffi effect!
    );
    match gate_missing_eff.check_authorization("math-oracle") {
        Err(FfiError::MissingEffect { interface, .. }) => {
            assert_eq!(interface, "math-oracle");
        }
        other => panic!("Expected MissingEffect, got {other:?}"),
    }
}

// ============================================================================
// Suite 3: Sandbox Numerical Accuracy
// ============================================================================

#[test]
fn test_sandbox_numerical_execution() {
    let mut host = WitHost::from_wat(include_str!("../../../fixtures/ffi/math_oracle.wat"))
        .expect("Host creation must succeed");
    let cap = CapFfi::new("math-oracle");

    // 1. Integer addition: u64 boundary conditions
    assert_eq!(host.call_add_u64(&cap, 0, 0).unwrap(), 0);
    assert_eq!(host.call_add_u64(&cap, 100, 200).unwrap(), 300);
    assert_eq!(host.call_add_u64(&cap, u64::MAX - 1, 1).unwrap(), u64::MAX);

    // 2. Vector dot product
    let a = vec![1.0, 2.0, 3.0, 4.0];
    let b = vec![5.0, 6.0, 7.0, 8.0];
    // 1*5 + 2*6 + 3*7 + 4*8 = 5 + 12 + 21 + 32 = 70.0
    let dot = host.call_vector_dot_product(&cap, &a, &b).unwrap();
    assert_eq!(dot, 70.0);

    // Orthogonal vectors
    let v1 = vec![1.0, 0.0, 0.0];
    let v2 = vec![0.0, 1.0, 0.0];
    assert_eq!(host.call_vector_dot_product(&cap, &v1, &v2).unwrap(), 0.0);

    // 3. Matrix multiplication (DGEMM): 2x3 * 3x2 -> 2x2
    // A = [[1, 2, 3], [4, 5, 6]]
    // B = [[7, 8], [9, 1], [2, 3]]
    // C = [[0, 0], [0, 0]]
    // Expected C = [[1*7+2*9+3*2, 1*8+2*1+3*3], [4*7+5*9+6*2, 4*8+5*1+6*3]]
    //            = [[7+18+6, 8+2+9], [28+45+12, 32+5+18]]
    //            = [[31, 19], [85, 55]]
    let a_mat = vec![1.0, 2.0, 3.0, 4.0, 5.0, 6.0];
    let b_mat = vec![7.0, 8.0, 9.0, 1.0, 2.0, 3.0];
    let mut c_mat = vec![0.0, 0.0, 0.0, 0.0];

    host.call_dgemm(
        &cap, false, false, 2, 2, 3, 1.0, &a_mat, &b_mat, 0.0, &mut c_mat,
    )
    .unwrap();

    assert_eq!(c_mat, vec![31.0, 19.0, 85.0, 55.0]);

    // DGEMM 2x2 * 2x2 with scaling: A = [[1, 2], [3, 4]], B = [[5, 6], [7, 8]]
    // AB = [[19, 22], [43, 50]]
    let a2 = vec![1.0, 2.0, 3.0, 4.0];
    let b2 = vec![5.0, 6.0, 7.0, 8.0];
    let mut c2 = vec![0.0, 0.0, 0.0, 0.0];

    host.call_dgemm(
        &cap, false, false, 2, 2, 2, 1.0, &a2, &b2, 0.0, &mut c2,
    )
    .unwrap();

    assert_eq!(c2, vec![19.0, 22.0, 43.0, 50.0]);

    // 4. String reversal
    let reversed = host.call_string_reverse(&cap, "AXIOM-Language").unwrap();
    assert_eq!(reversed, "egaugnaL-MOIXA");

    let palindrome = host.call_string_reverse(&cap, "racecar").unwrap();
    assert_eq!(palindrome, "racecar");

    let empty = host.call_string_reverse(&cap, "").unwrap();
    assert_eq!(empty, "");
}

// ============================================================================
// Suite 4: Guest Trap Containment & Isolation
// ============================================================================

#[test]
fn test_trap_containment_and_isolation() {
    let mut host = WitHost::from_wat(include_str!("../../../fixtures/ffi/malicious_oob.wat"))
        .expect("Host creation must succeed");

    // Case 1: Out-of-bounds load at offset 0xFFFF_FFFF
    let oob_read_res = host.call_func_no_args("trigger_oob_read");
    match oob_read_res {
        Err(FfiError::GuestTrap { trap_code }) => {
            assert!(
                trap_code.contains("out of bounds") || trap_code.contains("MemoryOutOfBounds"),
                "Unexpected trap code: {trap_code}"
            );
        }
        other => panic!("Expected GuestTrap, got {other:?}"),
    }

    // Case 2: Out-of-bounds store at offset 0xFFFF_FFFF
    let oob_write_res = host.call_func_i32_arg("trigger_oob_write", 42);
    match oob_write_res {
        Err(FfiError::GuestTrap { trap_code }) => {
            assert!(
                trap_code.contains("out of bounds") || trap_code.contains("MemoryOutOfBounds"),
                "Unexpected trap code: {trap_code}"
            );
        }
        other => panic!("Expected GuestTrap, got {other:?}"),
    }

    // Case 3: Integer division by zero
    let div_zero_res = host.call_func_no_args("trigger_div_zero");
    match div_zero_res {
        Err(FfiError::GuestTrap { trap_code }) => {
            assert!(
                trap_code.contains("division by zero")
                    || trap_code.contains("IntegerDivisionByZero"),
                "Unexpected trap code: {trap_code}"
            );
        }
        other => panic!("Expected GuestTrap, got {other:?}"),
    }

    // Case 4: Unreachable opcode
    let unreachable_res = host.call_func_no_args("trigger_unreachable");
    match unreachable_res {
        Err(FfiError::GuestTrap { trap_code }) => {
            assert!(
                trap_code.contains("unreachable") || trap_code.contains("UnreachableCodeReached"),
                "Unexpected trap code: {trap_code}"
            );
        }
        other => panic!("Expected GuestTrap, got {other:?}"),
    }

    // Verification of host stability: host process survives all traps with zero crash
}

// ============================================================================
// Suite 5: Deterministic Fuel Exhaustion
// ============================================================================

#[test]
fn test_deterministic_fuel_exhaustion() {
    let mut host = WitHost::from_wat_with_fuel(
        include_str!("../../../fixtures/ffi/infinite_loop.wat"),
        1_000, // Strict gas budget: 1,000 units
    )
    .expect("Host creation must succeed");

    let start = std::time::Instant::now();
    let res = host.call_func_no_args("run_forever");
    let elapsed = start.elapsed();

    // Verify error is FuelExhausted
    match res {
        Err(FfiError::FuelExhausted { gas_budget }) => {
            assert_eq!(gas_budget, 1_000);
        }
        other => panic!("Expected FuelExhausted, got {other:?}"),
    }

    // Must terminate within < 100 milliseconds
    assert!(
        elapsed.as_millis() < 100,
        "Fuel exhaustion must abort immediately"
    );

    // Verify remaining fuel is 0
    assert_eq!(host.remaining_fuel(), 0);

    // Verify parameterized counter consumption
    host.set_fuel(50_000);
    host.call_func_i32_arg("spin_iterations", 100)
        .expect("100 iterations should succeed within 50k fuel");
    assert!(host.remaining_fuel() < 50_000, "Fuel must have decreased");
    assert!(host.remaining_fuel() > 0, "Fuel must not have run out");
}

// ============================================================================
// Suite 6: Dynamic Memory Boundary & Shape Sanitizers
// ============================================================================

#[test]
fn test_dynamic_memory_boundary_sanitizers() {
    let sanitizer = MemorySanitizer::new();
    let host = WitHost::from_wat(include_str!("../../../fixtures/ffi/math_oracle.wat")).unwrap();
    let memory = host.get_memory().unwrap();
    let ctx = host.get_context().unwrap();

    // 1. Pointer arithmetic overflow (ptr + byte_len > u32::MAX)
    let err = sanitizer
        .validate_slice_range::<f64, _>(&memory, ctx, 0xFFFF_FFF8, 10)
        .unwrap_err();
    assert!(matches!(err, SanitizerError::PointerOverflow { .. }));

    // 2. Out-of-bounds pointer (exceeds 128 KiB memory size)
    let err = sanitizer
        .validate_slice_range::<f64, _>(&memory, ctx, 200_000, 10)
        .unwrap_err();
    assert!(matches!(err, SanitizerError::PointerOutOfBounds { .. }));

    // 3. Misaligned pointer (f64 requires 8-byte alignment)
    let err = sanitizer
        .validate_slice_range::<f64, _>(&memory, ctx, 1001, 1)
        .unwrap_err();
    assert_eq!(
        err,
        SanitizerError::MisalignedPointer {
            ptr: 1001,
            required_alignment: 8,
        }
    );

    let err = sanitizer
        .validate_slice_range::<u32, _>(&memory, ctx, 1002, 1)
        .unwrap_err();
    assert_eq!(
        err,
        SanitizerError::MisalignedPointer {
            ptr: 1002,
            required_alignment: 4,
        }
    );

    // 4. Excessive buffer request (> 16 MiB default limit)
    let err = sanitizer
        .validate_slice_range::<u8, _>(&memory, ctx, 1024, 20 * 1024 * 1024)
        .unwrap_err();
    assert!(matches!(err, SanitizerError::BufferCapacityExceeded { .. }));

    // 5. Matrix dimension product overflow
    let err = MemorySanitizer::validate_matrix_shape(u32::MAX, 2, 10, "overflow_mat").unwrap_err();
    assert!(matches!(err, SanitizerError::ShapeDimensionOverflow { .. }));

    // 6. Matrix shape element length mismatch
    let err = MemorySanitizer::validate_matrix_shape(2, 3, 5, "test_mat").unwrap_err();
    assert_eq!(
        err,
        SanitizerError::ShapeMismatch {
            expected_len: 6,
            actual_len: 5,
            context: "Matrix 'test_mat' (2x3)".to_string(),
        }
    );

    // 7. DGEMM dimension mismatch
    let err = MemorySanitizer::validate_dgemm_shapes(
        false, false, 2, 2, 3,
        5, // A should have length 6 (2x3)
        6, // B length 6 (3x2)
        4, // C length 4 (2x2)
    )
    .unwrap_err();
    assert!(matches!(err, SanitizerError::ShapeMismatch { .. }));

    // 8. Vector pair length mismatch
    let err =
        MemorySanitizer::validate_vector_pair_lengths(3, 4, "vector-dot-product").unwrap_err();
    assert_eq!(
        err,
        SanitizerError::ShapeMismatch {
            expected_len: 3,
            actual_len: 4,
            context: "vector-dot-product".to_string(),
        }
    );
}
