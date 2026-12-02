#![forbid(unsafe_code)]

//! Milestone 1 Adversarial Challenger Test Suite: REV-TCB-010 & REV-TCB-012
//! Empirical stress tests for:
//! 1. REV-TCB-010: LinearRegion::get_str with valid ASCII, multi-byte UTF-8, truncated UTF-8,
//!    and invalid byte sequences (yielding StaleHandleError::InvalidUtf8), plus bounds/stale handle handling.
//! 2. REV-TCB-012: In-place constructor reuse in runtime evaluation (try_reuse) with matching layout
//!    (succeeds) and mismatched layout (fails closed with EvalError::LayoutMismatch).

use axiom_codec::wire::ast::{WireExpr, WireModule};
use axiom_runtime::eval::{EvalError, Frame, RuntimeValue, WireInterpreter};
use axiom_runtime::region::{ArenaSlice, LinearRegion, StaleHandleError};

// ============================================================================
// PART 1: REV-TCB-010 — UTF-8 Validation and Error Taxonomy in LinearRegion
// ============================================================================

#[test]
fn test_m1_challenger_rev_tcb_010_valid_utf8_ascii_and_multibyte() {
    let mut region = LinearRegion::new(4096);

    // 1. Plain ASCII
    let s_ascii = region.alloc_bytes(b"Hello, AXIOM!", 1).unwrap();
    assert_eq!(region.get_str(&s_ascii).unwrap(), "Hello, AXIOM!");

    // 2. 2-byte UTF-8 (Latin-1 supplement, accented characters)
    let latin_text = "Café au lait, naïve façade, Zürich";
    let s_latin = region.alloc_bytes(latin_text.as_bytes(), 1).unwrap();
    assert_eq!(region.get_str(&s_latin).unwrap(), latin_text);

    // 3. 3-byte UTF-8 (CJK ideographs, Hiragana, Katakana)
    let cjk_text = "日本語のプログラミング言語 AXIOM: 形式手法とゼロGC";
    let s_cjk = region.alloc_bytes(cjk_text.as_bytes(), 1).unwrap();
    assert_eq!(region.get_str(&s_cjk).unwrap(), cjk_text);

    // 4. 4-byte UTF-8 (Emojis, mathematical alphanumeric symbols)
    let emoji_text = "🚀🦀 AXIOM ⚡🛡️ 100% Safe Rust 🔒";
    let s_emoji = region.alloc_bytes(emoji_text.as_bytes(), 1).unwrap();
    assert_eq!(region.get_str(&s_emoji).unwrap(), emoji_text);

    // 5. Empty string
    let s_empty = region.alloc_bytes(b"", 1).unwrap();
    assert_eq!(region.get_str(&s_empty).unwrap(), "");
}

#[test]
fn test_m1_challenger_rev_tcb_010_truncated_utf8_sequences() {
    let mut region = LinearRegion::new(1024);

    // 1. Truncated 2-byte sequence: lead byte 0xC3 alone (needs 1 continuation byte)
    let s_trunc2 = region.alloc_bytes(&[0xC3], 1).unwrap();
    let err2 = region.get_str(&s_trunc2).unwrap_err();
    match err2 {
        StaleHandleError::InvalidUtf8(e) => {
            assert_eq!(e.valid_up_to(), 0);
            assert_eq!(e.error_len(), None, "Truncated sequences have error_len() == None");
        }
        other => panic!("Expected StaleHandleError::InvalidUtf8, got {other:?}"),
    }

    // 2. Truncated 3-byte sequence: [0xE3, 0x81] (needs 1 more continuation byte)
    let s_trunc3 = region.alloc_bytes(&[b'O', b'K', 0xE3, 0x81], 1).unwrap();
    let err3 = region.get_str(&s_trunc3).unwrap_err();
    match err3 {
        StaleHandleError::InvalidUtf8(e) => {
            assert_eq!(e.valid_up_to(), 2);
            assert_eq!(e.error_len(), None);
        }
        other => panic!("Expected StaleHandleError::InvalidUtf8, got {other:?}"),
    }

    // 3. Truncated 4-byte sequence: [0xF0, 0x9F, 0x9A] (needs 1 more continuation byte)
    let s_trunc4 = region.alloc_bytes(&[0xF0, 0x9F, 0x9A], 1).unwrap();
    let err4 = region.get_str(&s_trunc4).unwrap_err();
    match err4 {
        StaleHandleError::InvalidUtf8(e) => {
            assert_eq!(e.valid_up_to(), 0);
            assert_eq!(e.error_len(), None);
        }
        other => panic!("Expected StaleHandleError::InvalidUtf8, got {other:?}"),
    }
}

#[test]
fn test_m1_challenger_rev_tcb_010_invalid_utf8_byte_sequences() {
    let mut region = LinearRegion::new(1024);

    // Matrix of invalid byte sequences:
    // (name, bytes, expected_valid_up_to)
    let invalid_cases: &[(&str, &[u8], usize)] = &[
        ("Isolated 0xFF byte", &[0xFF], 0),
        ("Isolated 0xFE byte", &[0xFE], 0),
        ("Overlong NUL (0xC0 0x80)", &[0xC0, 0x80], 0),
        ("Overlong slash (0xC0 0xAF)", &[0xC0, 0xAF], 0),
        ("Prefix ASCII followed by invalid lead (0xF5)", &[b'a', b'b', 0xF5, 0x80, 0x80, 0x80], 2),
        ("Unpaired continuation byte 0x80", &[0x80], 0),
        ("Unpaired continuation byte 0xBF", &[0xBF], 0),
        ("Invalid 2nd byte in 3-byte sequence (0xE0 0x80 0x80)", &[0xE0, 0x80, 0x80], 0),
        ("Invalid continuation byte (0xC3 0x20)", &[0xC3, 0x20], 0),
        ("Multiple 0xFF delimiters", &[b'a', 0xFF, b'b', 0xFF], 1),
    ];

    for (name, bytes, expected_valid) in invalid_cases {
        let s = region.alloc_bytes(bytes, 1).unwrap();
        let err = region.get_str(&s).unwrap_err();
        match err {
            StaleHandleError::InvalidUtf8(e) => {
                assert_eq!(
                    e.valid_up_to(),
                    *expected_valid,
                    "Failed valid_up_to check for case '{name}'"
                );
            }
            other => panic!("Case '{name}' expected StaleHandleError::InvalidUtf8, got {other:?}"),
        }
    }
}

#[test]
fn test_m1_challenger_rev_tcb_010_bounds_and_stale_handles() {
    let mut region = LinearRegion::new(512);

    let s1 = region.alloc_bytes(b"valid slice", 1).unwrap();
    assert_eq!(region.get_str(&s1).unwrap(), "valid slice");

    // 1. Handle exceeding current bump
    let bad_slice_bump = ArenaSlice {
        offset: 400,
        len: 100,
        align: 1,
        generation: region.generation(),
    };
    let err_bump = region.get_str(&bad_slice_bump).unwrap_err();
    assert!(
        matches!(err_bump, StaleHandleError::ExceedsAllocatedBump { .. }),
        "Expected ExceedsAllocatedBump, got {err_bump:?}"
    );

    // 2. Handle with arithmetic overflow
    let bad_slice_overflow = ArenaSlice {
        offset: usize::MAX - 10,
        len: 20,
        align: 1,
        generation: region.generation(),
    };
    let err_overflow = region.get_str(&bad_slice_overflow).unwrap_err();
    assert_eq!(
        err_overflow,
        StaleHandleError::ArithmeticOverflow {
            offset: usize::MAX - 10,
            len: 20
        }
    );

    // 3. Stale generation after reset
    region.reset();
    let err_stale = region.get_str(&s1).unwrap_err();
    assert!(
        matches!(err_stale, StaleHandleError::StaleGeneration { .. }),
        "Expected StaleGeneration after reset, got {err_stale:?}"
    );
}

// ============================================================================
// PART 2: REV-TCB-012 — try_reuse Runtime Constructor Evaluation
// ============================================================================

#[test]
fn test_m1_challenger_rev_tcb_012_matching_layout_reuse_succeeds() {
    let module = WireModule {
        hash: [0u8; 32],
        decls: vec![],
    };
    let mut interp = WireInterpreter::new(&module);
    let mut frame = Frame::new();

    // Allocate a 3-field cell: Node(10, 20, 30)
    let addr = interp.heap.alloc_ctor(
        "Node",
        vec![
            RuntimeValue::I64(10),
            RuntimeValue::I64(20),
            RuntimeValue::I64(30),
        ],
    );
    frame.push(RuntimeValue::HeapPtr(addr));

    let initial_in_place = interp.heap.telemetry().in_place_reuses;

    // DropReuse(0) -> reserves the 3-field slot at addr
    // Reuse(0, "NewNode", [100, 200, 300]) -> matching 3-field layout -> succeeds in-place!
    let expr = WireExpr::Block(vec![
        WireExpr::DropReuse(0),
        WireExpr::Reuse(
            0,
            "NewNode".into(),
            vec![
                WireExpr::ConstI64(100),
                WireExpr::ConstI64(200),
                WireExpr::ConstI64(300),
            ],
        ),
    ]);

    let res = interp.eval_expr(&expr, &mut frame).unwrap();
    match res {
        RuntimeValue::HeapPtr(new_addr) => {
            assert_eq!(new_addr, addr, "In-place reuse MUST reuse the exact same heap address");
        }
        other => panic!("Expected HeapPtr, got {other:?}"),
    }

    assert_eq!(
        interp.heap.telemetry().in_place_reuses,
        initial_in_place + 1,
        "In-place reuse count must increment"
    );

    // Verify cell contents in heap
    let (ctor, fields) = interp.heap.get_occupied(addr).unwrap();
    assert_eq!(ctor, "NewNode");
    assert_eq!(
        fields,
        &[
            RuntimeValue::I64(100),
            RuntimeValue::I64(200),
            RuntimeValue::I64(300),
        ]
    );
}

#[test]
fn test_m1_challenger_rev_tcb_012_mismatched_layout_rejected_fail_closed() {
    let module = WireModule {
        hash: [0u8; 32],
        decls: vec![],
    };
    let mut interp = WireInterpreter::new(&module);

    // Test matrix of mismatched field counts:
    // (allocated_count, reused_count)
    let mismatch_cases = [(3, 2), (3, 4), (1, 0), (0, 1), (2, 0), (2, 5)];

    for (alloc_n, reuse_n) in mismatch_cases {
        let mut frame = Frame::new();
        let alloc_fields: Vec<RuntimeValue> = (0..alloc_n).map(|i| RuntimeValue::I64(i as i64)).collect();
        let addr = interp.heap.alloc_ctor("OrigCtor", alloc_fields);
        frame.push(RuntimeValue::HeapPtr(addr));

        let reuse_args: Vec<WireExpr> = (0..reuse_n).map(|i| WireExpr::ConstI64(i as i64 + 10)).collect();
        let expr = WireExpr::Block(vec![
            WireExpr::DropReuse(0),
            WireExpr::Reuse(0, "MismatchedCtor".into(), reuse_args),
        ]);

        let err = interp.eval_expr(&expr, &mut frame).unwrap_err();
        match err {
            EvalError::LayoutMismatch {
                addr: err_addr,
                ctor,
                expected,
                actual,
            } => {
                assert_eq!(err_addr, addr);
                assert_eq!(ctor, "MismatchedCtor");
                assert_eq!(expected, alloc_n);
                assert_eq!(actual, reuse_n);
            }
            other => panic!(
                "Expected EvalError::LayoutMismatch for ({alloc_n} vs {reuse_n}), got {other:?}"
            ),
        }
    }
}

#[test]
fn test_m1_challenger_rev_tcb_012_fallback_on_none_token() {
    let module = WireModule {
        hash: [0u8; 32],
        decls: vec![],
    };
    let mut interp = WireInterpreter::new(&module);
    let mut frame = Frame::new();

    // When the token in frame is Unit or a non-reserved HeapPtr (e.g., RC > 1),
    // opt_tok resolves to None. Reuse should fall back cleanly to alloc_ctor!
    frame.push(RuntimeValue::Unit);

    let expr = WireExpr::Reuse(
        0,
        "FallbackPair".into(),
        vec![WireExpr::ConstI64(11), WireExpr::ConstI64(22)],
    );

    let res = interp.eval_expr(&expr, &mut frame).unwrap();
    match res {
        RuntimeValue::HeapPtr(addr) => {
            let (ctor, fields) = interp.heap.get_occupied(addr).unwrap();
            assert_eq!(ctor, "FallbackPair");
            assert_eq!(fields, &[RuntimeValue::I64(11), RuntimeValue::I64(22)]);
        }
        other => panic!("Expected HeapPtr on fallback allocation, got {other:?}"),
    }
}
