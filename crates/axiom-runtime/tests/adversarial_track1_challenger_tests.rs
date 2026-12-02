#![forbid(unsafe_code)]

//! Track 1 Clean Sweep Adversarial Challenger Empirical Test Suite
//! Rigorous stress testing for:
//! 1. LinearRegion::get_str boundary offsets (capacity, len=0, invalid UTF-8 at start/end)
//! 2. FbipHeap & WireInterpreter constructor reuse layout mismatch propagation (addr, ctor, expected, actual)

use axiom_codec::wire::ast::{WireExpr, WireModule};
use axiom_runtime::eval::{EvalError, Frame, RuntimeValue, WireInterpreter};
use axiom_runtime::heap::{CellSlot, FbipHeap, HeapAddr, HeapError, ReuseToken};
use axiom_runtime::region::{ArenaSlice, LinearRegion, StaleHandleError};

// ===========================================================================
// STRESS TEST SET 1: LinearRegion::get_str Boundary Offsets & Edge Cases
// ===========================================================================

#[test]
fn test_get_str_len_zero_at_offset_zero() {
    let region = LinearRegion::new(1024);
    let slice = ArenaSlice {
        offset: 0,
        len: 0,
        align: 1,
        generation: 0,
    };
    let s = region.get_str(&slice).expect("len=0 at offset 0 must return Ok(\"\")");
    assert_eq!(s, "");
}

#[test]
fn test_get_str_len_zero_at_intermediate_bump() {
    let mut region = LinearRegion::new(1024);
    let s_data = region.alloc_bytes(b"hello world", 1).unwrap();
    assert_eq!(region.get_str(&s_data).unwrap(), "hello world");

    // len=0 at current bump offset
    let slice_at_bump = ArenaSlice {
        offset: region.used_bytes(),
        len: 0,
        align: 1,
        generation: region.generation(),
    };
    let s = region
        .get_str(&slice_at_bump)
        .expect("len=0 at current bump must return Ok(\"\")");
    assert_eq!(s, "");
}

#[test]
fn test_get_str_len_zero_at_full_capacity_boundary() {
    let cap = 512;
    let mut region = LinearRegion::new(cap);
    let data = vec![b'A'; cap];
    let s_full = region.alloc_bytes(&data, 1).unwrap();
    assert_eq!(region.used_bytes(), cap);
    assert_eq!(s_full.len(), cap);

    // Slice at offset = capacity, len = 0 when bump == capacity
    let slice_boundary = ArenaSlice {
        offset: cap,
        len: 0,
        align: 1,
        generation: region.generation(),
    };
    let s = region
        .get_str(&slice_boundary)
        .expect("len=0 at offset=capacity (when bump=capacity) must return Ok(\"\")");
    assert_eq!(s, "");
}

#[test]
fn test_get_str_len_zero_at_capacity_when_not_allocated() {
    let cap = 512;
    let region = LinearRegion::new(cap);
    // Bump is 0, so offset = cap exceeds allocated bump
    let slice = ArenaSlice {
        offset: cap,
        len: 0,
        align: 1,
        generation: 0,
    };
    let err = region.get_str(&slice).unwrap_err();
    assert_eq!(
        err,
        StaleHandleError::ExceedsAllocatedBump {
            offset: cap,
            end: cap,
            bump: 0,
        }
    );
}

#[test]
fn test_get_str_len_greater_than_zero_at_capacity() {
    let cap = 256;
    let mut region = LinearRegion::new(cap);
    let _ = region.alloc_bytes(&vec![b'X'; cap], 1).unwrap();

    let slice = ArenaSlice {
        offset: cap,
        len: 1,
        align: 1,
        generation: region.generation(),
    };
    let err = region.get_str(&slice).unwrap_err();
    // Offset + len exceeds both bump and capacity
    assert!(
        matches!(
            err,
            StaleHandleError::ExceedsAllocatedBump { .. } | StaleHandleError::OutOfBounds { .. }
        ),
        "Expected boundary rejection for slice past capacity, got {err:?}"
    );
}

#[test]
fn test_get_str_arithmetic_overflow_protection() {
    let region = LinearRegion::new(1024);

    let slice_overflow_offset = ArenaSlice {
        offset: usize::MAX,
        len: 1,
        align: 1,
        generation: 0,
    };
    let err1 = region.get_str(&slice_overflow_offset).unwrap_err();
    assert_eq!(
        err1,
        StaleHandleError::ArithmeticOverflow {
            offset: usize::MAX,
            len: 1,
        }
    );

    let slice_overflow_len = ArenaSlice {
        offset: 10,
        len: usize::MAX,
        align: 1,
        generation: 0,
    };
    let err2 = region.get_str(&slice_overflow_len).unwrap_err();
    assert_eq!(
        err2,
        StaleHandleError::ArithmeticOverflow {
            offset: 10,
            len: usize::MAX,
        }
    );
}

#[test]
fn test_get_str_invalid_utf8_at_buffer_start() {
    let mut region = LinearRegion::new(1024);

    // 1. Single byte 0xFF at start
    let s1 = region.alloc_bytes(&[0xFF, b'a', b'b', b'c'], 1).unwrap();
    let err1 = region.get_str(&s1).unwrap_err();
    match err1 {
        StaleHandleError::InvalidUtf8(uerr) => {
            assert_eq!(uerr.valid_up_to(), 0);
            assert_eq!(uerr.error_len(), Some(1));
        }
        other => panic!("Expected InvalidUtf8, got {other:?}"),
    }

    // 2. Stray continuation byte 0x80 at start
    let s2 = region.alloc_bytes(&[0x80, b'x'], 1).unwrap();
    let err2 = region.get_str(&s2).unwrap_err();
    match err2 {
        StaleHandleError::InvalidUtf8(uerr) => {
            assert_eq!(uerr.valid_up_to(), 0);
            assert_eq!(uerr.error_len(), Some(1));
        }
        other => panic!("Expected InvalidUtf8, got {other:?}"),
    }

    // 3. Overlong NUL encoding (0xC0, 0x80) at start
    let s3 = region.alloc_bytes(&[0xC0, 0x80], 1).unwrap();
    let err3 = region.get_str(&s3).unwrap_err();
    match err3 {
        StaleHandleError::InvalidUtf8(uerr) => {
            assert_eq!(uerr.valid_up_to(), 0);
            assert_eq!(uerr.error_len(), Some(1));
        }
        other => panic!("Expected InvalidUtf8, got {other:?}"),
    }

    // 4. Incomplete multi-byte sequence at start
    let s4 = region.alloc_bytes(&[0xE0, 0xA0], 1).unwrap();
    let err4 = region.get_str(&s4).unwrap_err();
    match err4 {
        StaleHandleError::InvalidUtf8(uerr) => {
            assert_eq!(uerr.valid_up_to(), 0);
            assert_eq!(uerr.error_len(), None); // Truncated at EOF
        }
        other => panic!("Expected InvalidUtf8, got {other:?}"),
    }
}

#[test]
fn test_get_str_invalid_utf8_at_buffer_end() {
    let cap = 64;
    let mut region = LinearRegion::new(cap);

    // Fill buffer up to cap - 1 with valid ASCII 'A', and place invalid byte 0xFF at the very end
    let mut data = vec![b'A'; cap - 1];
    data.push(0xFF);
    assert_eq!(data.len(), cap);

    let s_end_invalid = region.alloc_bytes(&data, 1).unwrap();
    let err = region.get_str(&s_end_invalid).unwrap_err();
    match err {
        StaleHandleError::InvalidUtf8(uerr) => {
            assert_eq!(uerr.valid_up_to(), cap - 1);
            assert_eq!(uerr.error_len(), Some(1));
        }
        other => panic!("Expected InvalidUtf8, got {other:?}"),
    }
}

#[test]
fn test_get_str_truncated_utf8_sequence_at_exact_capacity() {
    let cap = 32;
    let mut region = LinearRegion::new(cap);

    // Valid ASCII followed by 0xC2 (start of 2-byte sequence) at cap - 1 (truncated!)
    let mut data = vec![b'z'; cap - 1];
    data.push(0xC2); // Missing continuation byte

    let s_trunc = region.alloc_bytes(&data, 1).unwrap();
    let err = region.get_str(&s_trunc).unwrap_err();
    match err {
        StaleHandleError::InvalidUtf8(uerr) => {
            assert_eq!(uerr.valid_up_to(), cap - 1);
            assert_eq!(uerr.error_len(), None); // Incomplete sequence at end of slice
        }
        other => panic!("Expected InvalidUtf8 with error_len None, got {other:?}"),
    }
}

#[test]
fn test_get_str_valid_multibyte_utf8_ending_at_exact_capacity() {
    let cap = 32;
    let mut region = LinearRegion::new(cap);

    // 28 ASCII bytes ('x') + 4-byte UTF-8 crab emoji "🦀" ([0xF0, 0x9F, 0xA6, 0x80])
    let mut data = vec![b'x'; cap - 4];
    data.extend_from_slice("🦀".as_bytes());
    assert_eq!(data.len(), cap);

    let s_valid = region.alloc_bytes(&data, 1).unwrap();
    let text = region.get_str(&s_valid).expect("Valid UTF-8 at capacity must succeed");
    assert_eq!(text.len(), cap);
    assert!(text.ends_with('🦀'));
}

// ===========================================================================
// STRESS TEST SET 2: Constructor Reuse Layout Mismatch & Field Propagation
// ===========================================================================

#[test]
fn test_fbip_heap_try_reuse_layout_mismatch_field_preservation() {
    let mut heap = FbipHeap::new();

    // 1. Allocate a constructor with 3 fields: Triple(10, 20, 30)
    let addr = heap.alloc_ctor(
        "Triple",
        vec![
            RuntimeValue::I64(10),
            RuntimeValue::I64(20),
            RuntimeValue::I64(30),
        ],
    );
    assert_eq!(addr, HeapAddr(1));

    // 2. DropReuse with RC == 1 -> slot transitions to FreedReserved { prev_ctor: "Triple", prev_field_count: 3 }
    let token = heap.try_drop_reuse(addr).unwrap();
    assert_eq!(token, Some(ReuseToken(addr)));

    // 3. Attempt in-place reuse with a 2-field constructor "Pair":
    let reuse_res = heap.try_reuse(
        token,
        "Pair",
        vec![RuntimeValue::I64(100), RuntimeValue::I64(200)],
    );

    match reuse_res {
        Err(HeapError::LayoutMismatch {
            addr: err_addr,
            ctor: err_ctor,
            expected,
            actual,
        }) => {
            assert_eq!(err_addr, addr, "Mismatch addr must match token addr");
            assert_eq!(err_ctor, "Pair", "Mismatch ctor must be candidate constructor");
            assert_eq!(expected, 3, "Expected field count must match original cell");
            assert_eq!(actual, 2, "Actual field count must match candidate fields");
        }
        other => panic!("Expected HeapError::LayoutMismatch, got {other:?}"),
    }

    // 4. Verify slot is still FreedReserved and undamaged
    match heap.get_cell(addr) {
        Some(CellSlot::FreedReserved {
            prev_ctor,
            prev_field_count,
        }) => {
            assert_eq!(prev_ctor, "Triple");
            assert_eq!(*prev_field_count, 3);
        }
        other => panic!("Slot should remain FreedReserved after failed reuse, got {other:?}"),
    }

    // 5. Subsequent valid reuse with matching field count (3) succeeds in-place
    let success_addr = heap
        .try_reuse(
            token,
            "Node3",
            vec![
                RuntimeValue::I64(1),
                RuntimeValue::I64(2),
                RuntimeValue::I64(3),
            ],
        )
        .expect("try_reuse with matching 3 fields must succeed");
    assert_eq!(success_addr, addr);
    assert_eq!(heap.telemetry().in_place_reuses, 1);
}

#[test]
fn test_heap_error_to_eval_error_layout_mismatch_complete_fidelity() {
    let test_addr = HeapAddr(42);
    let test_ctor = "MyCustomConstructor".to_string();
    let test_expected = 5;
    let test_actual = 2;

    let heap_err = HeapError::LayoutMismatch {
        addr: test_addr,
        ctor: test_ctor.clone(),
        expected: test_expected,
        actual: test_actual,
    };

    let eval_err: EvalError = heap_err.into();

    match eval_err {
        EvalError::LayoutMismatch {
            addr,
            ctor,
            expected,
            actual,
        } => {
            assert_eq!(addr, test_addr);
            assert_eq!(ctor, test_ctor);
            assert_eq!(expected, test_expected);
            assert_eq!(actual, test_actual);
        }
        other => panic!("Expected EvalError::LayoutMismatch, got {other:?}"),
    }
}

#[test]
fn test_wire_interpreter_reuse_layout_mismatch_propagates_all_fields() {
    let module = WireModule {
        hash: [0u8; 32],
        decls: vec![],
    };
    let mut interp = WireInterpreter::new(&module);
    let mut frame = Frame::new();

    // 1. Allocate constructor with 4 fields
    let initial_addr = interp.heap.alloc_ctor(
        "Quad",
        vec![
            RuntimeValue::I64(1),
            RuntimeValue::I64(2),
            RuntimeValue::I64(3),
            RuntimeValue::I64(4),
        ],
    );
    frame.push(RuntimeValue::HeapPtr(initial_addr));

    // 2. Evaluate Block [DropReuse(0), Reuse(0, "Single", [99])]
    // Attempting to reuse 4-field slot with 1 field -> LayoutMismatch
    let expr = WireExpr::Block(vec![
        WireExpr::DropReuse(0),
        WireExpr::Reuse(
            0,
            "Single".into(),
            vec![WireExpr::ConstI64(99)],
        ),
    ]);

    let res = interp.eval_expr(&expr, &mut frame);
    match res {
        Err(EvalError::LayoutMismatch {
            addr,
            ctor,
            expected,
            actual,
        }) => {
            assert_eq!(addr, initial_addr, "Address in EvalError must match original heap cell");
            assert_eq!(ctor, "Single", "Constructor name must be 'Single'");
            assert_eq!(expected, 4, "Expected field count must be 4");
            assert_eq!(actual, 1, "Actual field count must be 1");
        }
        other => panic!("Expected EvalError::LayoutMismatch with all 4 fields, got {other:?}"),
    }
}

#[test]
fn test_wire_interpreter_reuse_exact_layout_match_succeeds_in_place() {
    let module = WireModule {
        hash: [0u8; 32],
        decls: vec![],
    };
    let mut interp = WireInterpreter::new(&module);
    let mut frame = Frame::new();

    // Allocate 2-field Pair
    let initial_addr = interp.heap.alloc_ctor(
        "Pair",
        vec![RuntimeValue::I64(10), RuntimeValue::I64(20)],
    );
    frame.push(RuntimeValue::HeapPtr(initial_addr));

    // Evaluate DropReuse and Reuse with matching 2 fields:
    let expr = WireExpr::Block(vec![
        WireExpr::DropReuse(0),
        WireExpr::Reuse(
            0,
            "Vector2".into(),
            vec![WireExpr::ConstI64(100), WireExpr::ConstI64(200)],
        ),
    ]);

    let res = interp.eval_expr(&expr, &mut frame).expect("Matching layout reuse must succeed");
    assert_eq!(res, RuntimeValue::HeapPtr(initial_addr));
    assert_eq!(interp.heap.telemetry().in_place_reuses, 1);

    // Verify cell contents
    let cell = interp.heap.get_cell(initial_addr).unwrap();
    match cell {
        CellSlot::Occupied { ctor, fields, rc } => {
            assert_eq!(ctor, "Vector2");
            assert_eq!(rc, &1);
            assert_eq!(fields, &[RuntimeValue::I64(100), RuntimeValue::I64(200)]);
        }
        other => panic!("Expected Occupied cell, got {other:?}"),
    }
}
