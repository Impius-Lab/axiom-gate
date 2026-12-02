use axiom_codec::binwire::{decode_binwire, encode_binwire, HEADER_SIZE};
use axiom_codec::wire::{WireDecl, WireExpr, WireFunc, WireModule};

#[test]
fn test_binwire_roundtrip_and_40byte_header() {
    let func = WireFunc::new(
        "test_fn",
        vec!["u64".into(), "u64".into()],
        "u64",
        vec!["pure".into()],
        WireExpr::Add(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::Var(1)),
        ),
    );

    let original_mod = WireModule {
        hash: [7u8; 32],
        decls: vec![WireDecl::Func(func)],
    };

    let bytes = encode_binwire(&original_mod).unwrap();
    assert!(bytes.len() >= HEADER_SIZE);
    assert_eq!(&bytes[0..4], b"AXIO");
    assert_eq!(bytes[4], 0); // Major version
    assert_eq!(bytes[5], 2); // Minor version (v0.2 baseline on concrete module)

    // Verify roundtrip decoding
    let decoded = decode_binwire(&bytes).unwrap();
    assert_eq!(decoded.decls.len(), original_mod.decls.len());
    match (&decoded.decls[0], &original_mod.decls[0]) {
        (WireDecl::Func(f1), WireDecl::Func(f2)) => {
            assert_eq!(f1.name, f2.name);
            assert_eq!(f1.params, f2.params);
            assert_eq!(f1.ret_type, f2.ret_type);
            assert_eq!(f1.effects, f2.effects);
            assert_eq!(f1.body, f2.body);
        }
        _ => panic!("Expected Func"),
    }

    // Corrupted magic check
    let mut corrupt_magic = bytes.clone();
    corrupt_magic[0] = b'Z';
    let err = decode_binwire(&corrupt_magic).unwrap_err();
    assert_eq!(err.error_code, "E0200_INVALID_MAGIC");

    // Corrupted checksum check (tamper with payload)
    let mut corrupt_payload = bytes.clone();
    let last_idx = corrupt_payload.len() - 1;
    corrupt_payload[last_idx] ^= 0xFF;
    let err = decode_binwire(&corrupt_payload).unwrap_err();
    assert_eq!(err.error_code, "E0202_CHECKSUM_MISMATCH");

    // Truncated stream check
    let truncated = &bytes[0..20];
    let err = decode_binwire(truncated).unwrap_err();
    assert_eq!(err.error_code, "E0204_TRUNCATED_STREAM");
}
