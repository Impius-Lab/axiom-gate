#![forbid(unsafe_code)]

//! Unit tests for `FfiValue`, `FfiError` diagnostic codes, and cryptographic capability tampering.

use std::collections::BTreeMap;
use axiom_ffi::{CapFfiToken, FfiError, FfiValue, MemorySanitizer, SanitizerError, WitHost};

#[test]
fn test_ffi_value_primitives_and_json_roundtrip() {
    let vals = vec![
        FfiValue::from(42u8),
        FfiValue::from(1000u16),
        FfiValue::from(100_000u32),
        FfiValue::from(9_000_000_000u64),
        FfiValue::from(-10i8),
        FfiValue::from(-500i16),
        FfiValue::from(-50_000i32),
        FfiValue::from(-7_000_000_000i64),
        FfiValue::from(std::f32::consts::PI),
        FfiValue::from(std::f64::consts::E),
        FfiValue::from(true),
        FfiValue::from("axiom sandboxed string"),
    ];

    for val in vals {
        let json = val.to_json();
        let reconstructed = FfiValue::from_json(json).expect("JSON conversion must succeed");
        match (&val, &reconstructed) {
            (FfiValue::U64(a), FfiValue::U64(b)) => assert_eq!(a, b),
            (FfiValue::I64(a), FfiValue::I64(b)) => assert_eq!(a, b),
            (FfiValue::F64(a), FfiValue::F64(b)) => assert!((a - b).abs() < 1e-6),
            (FfiValue::Bool(a), FfiValue::Bool(b)) => assert_eq!(a, b),
            (FfiValue::String(a), FfiValue::String(b)) => assert_eq!(a, b),
            _ => {
                // Number conversions through JSON represent integers as u64/i64
                assert_eq!(val.as_i64(), reconstructed.as_i64());
            }
        }
    }
}

#[test]
fn test_ffi_value_compound_structures() {
    let mut fields = BTreeMap::new();
    fields.insert("rows".to_string(), FfiValue::from(10u32));
    fields.insert("cols".to_string(), FfiValue::from(20u32));
    fields.insert("tag".to_string(), FfiValue::from("matrix"));

    let record = FfiValue::Record(fields);
    assert!(record.as_record().is_some());
    let json = record.to_json();
    let parsed = FfiValue::from_json(json).unwrap();
    let rec_map = parsed.as_record().unwrap();
    assert_eq!(rec_map.get("tag").unwrap().as_str().unwrap(), "matrix");

    let list = FfiValue::List(vec![
        FfiValue::from(1u32),
        FfiValue::from(2u32),
        FfiValue::from(3u32),
    ]);
    assert_eq!(list.as_list().unwrap().len(), 3);
}

#[test]
fn test_error_diagnostic_and_jsonrpc_codes() {
    let err_cap = FfiError::MissingCapability {
        interface: "oracle".into(),
        required_capability: "CapFFI<\"oracle\">".into(),
    };
    assert_eq!(err_cap.diagnostic_code(), "E0302_UNAUTHORIZED_CAPABILITY");
    assert_eq!(err_cap.jsonrpc_code(), -32003);

    let err_eff = FfiError::MissingEffect {
        interface: "oracle".into(),
        required_effect: "ffi.oracle".into(),
    };
    assert_eq!(err_eff.diagnostic_code(), "E0301_EFFECT_ROW_VIOLATION");
    assert_eq!(err_eff.jsonrpc_code(), -32003);

    let err_iface = FfiError::InterfaceMismatch {
        requested: "foo".into(),
        available: vec!["bar".into()],
    };
    assert_eq!(err_iface.diagnostic_code(), "E0701_INTERFACE_MISMATCH");
    assert_eq!(err_iface.jsonrpc_code(), -32001);

    let err_trap = FfiError::GuestTrap {
        trap_code: "MemoryOutOfBounds".into(),
    };
    assert_eq!(err_trap.diagnostic_code(), "E0705_GUEST_TRAP");
    assert_eq!(err_trap.jsonrpc_code(), -32000);

    let err_fuel = FfiError::FuelExhausted { gas_budget: 10_000 };
    assert_eq!(err_fuel.diagnostic_code(), "E0706_FUEL_EXHAUSTED");
    assert_eq!(err_fuel.jsonrpc_code(), -32000);

    let err_sanitizer = FfiError::SanitizerViolation {
        message: "OOB".into(),
    };
    assert_eq!(err_sanitizer.diagnostic_code(), "E0704_SANITIZER_VIOLATION");
    assert_eq!(err_sanitizer.jsonrpc_code(), -32000);
}

#[test]
fn test_capability_token_parsing_and_tampering() {
    let token = CapFfiToken::parse("CapFFI<\"math-oracle\">").unwrap();
    assert_eq!(token.interface(), Some("math-oracle"));
    assert!(token.is_valid());
    assert!(token.authorizes("math-oracle"));
    assert!(!token.authorizes("crypto-oracle"));

    let token_wire = CapFfiToken::parse("Cap<\"ffi.crypto-oracle\">").unwrap();
    assert_eq!(token_wire.interface(), Some("crypto-oracle"));
    assert!(token_wire.authorizes("crypto-oracle"));

    assert!(CapFfiToken::parse("*").is_none());
    assert!(CapFfiToken::parse("CapFFI<\"*\">").is_none());
    assert!(CapFfiToken::parse("CapFFI<>").is_none());
    assert!(CapFfiToken::parse("Cap<\"ffi\">").is_none());
    assert!(CapFfiToken::parse("Cap<\"ffi.*\">").is_none());

    let wildcard = CapFfiToken::wildcard();
    assert!(wildcard.authorizes("any-interface"));
}

#[test]
fn test_string_sanitizer_utf8_rejection() {
    let sanitizer = MemorySanitizer::new();
    let mut host = WitHost::from_wat(include_str!("../../../fixtures/ffi/math_oracle.wat")).unwrap();
    let memory = host.get_memory().unwrap();

    // Allocate 4 bytes and write invalid non-UTF-8 bytes (e.g. lone continuation byte 0x80)
    let inst = host.instance_mut().unwrap();
    let ptr = inst.guest_alloc(4, 1).unwrap();
    memory.write(&mut inst.store, ptr as usize, &[0xFF, 0xFE, 0x80, 0x00]).unwrap();

    let err = sanitizer.read_string(&memory, &inst.store, ptr, 4).unwrap_err();
    assert!(matches!(err, SanitizerError::InvalidUtf8 { .. }));
}
