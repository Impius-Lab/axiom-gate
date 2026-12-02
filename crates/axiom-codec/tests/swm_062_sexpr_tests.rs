#![forbid(unsafe_code)]

//! SWM-062 Remediation Tests:
//! S-Expression Wire Parser (`sexpr.rs`) must fail closed with `E0103_INVALID_SYNTAX`
//! on missing, non-integer, negative, overflowing, string-quoted, list-structured, or
//! superfluous arguments in `(drop_reuse ...)`, `(reuse ...)`, and indexed wire forms,
//! never silently coercing malformed indices to `0`.

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_codec::wire::sexpr::{format_wire_sexpr, parse_wire_expr, parse_wire_module};

fn assert_e0103(input: &str) {
    let err = parse_wire_expr(input)
        .expect_err(&format!("Malformed S-expr '{input}' must fail closed"));
    assert_eq!(
        err.error_code, "E0103_INVALID_SYNTAX",
        "Expected E0103_INVALID_SYNTAX for '{input}', got {} ({})",
        err.error_code, err.message
    );
}

#[test]
fn test_swm_062_drop_reuse_rejects_malformed_indices() {
    let bad_cases = [
        "(drop_reuse)",
        "(drop_reuse abc)",
        "(drop_reuse -1)",
        "(drop_reuse +0)",
        "(drop_reuse 1.5)",
        "(drop_reuse 4294967296)",
        "(drop_reuse \"0\")",
        "(drop_reuse (0))",
        "(drop_reuse 0 1)",
    ];

    for case in bad_cases {
        assert_e0103(case);
    }
}

#[test]
fn test_swm_062_reuse_rejects_malformed_indices_and_constructors() {
    let bad_cases = [
        "(reuse)",
        "(reuse 0)",
        "(reuse abc \"Cons\" 1)",
        "(reuse -1 \"Cons\" 1)",
        "(reuse +2 \"Cons\" 1)",
        "(reuse 4294967296 \"Cons\" 1)",
        "(reuse \"0\" \"Cons\" 1)",
        "(reuse (0) \"Cons\" 1)",
        "(reuse 0 \"\" 1)",
        "(reuse 0 (bad_ctor) 1)",
    ];

    for case in bad_cases {
        assert_e0103(case);
    }
}

#[test]
fn test_swm_062_module_level_malformed_reuse_fails_closed() {
    let bad_mod = r#"(module 0000000000000000000000000000000000000000000000000000000000000000
  (func "f"
    (params "Node")
    (ret "Node")
    (effects "pure")
    (body (let (drop_reuse bad_tok) (reuse 0 "Node" (const_i64 1))))
  )
)"#;

    let err = parse_wire_module(bad_mod).expect_err("Module with bad drop_reuse must fail");
    assert_eq!(err.error_code, "E0103_INVALID_SYNTAX");

    let bad_mod_reuse = r#"(module 0000000000000000000000000000000000000000000000000000000000000000
  (func "f"
    (params "Node")
    (ret "Node")
    (effects "pure")
    (body (let (drop_reuse 0) (reuse not_a_u32 "Node" (const_i64 1))))
  )
)"#;

    let err2 = parse_wire_module(bad_mod_reuse).expect_err("Module with bad reuse idx must fail");
    assert_eq!(err2.error_code, "E0103_INVALID_SYNTAX");
}

#[test]
fn test_swm_062_indexed_and_const_forms_reject_silent_zero_coercion() {
    let bad_cases = [
        "(var)",
        "(var abc)",
        "(var -1)",
        "(var \"0\")",
        "(var 0 1)",
        "(dup)",
        "(dup abc)",
        "(dup -1)",
        "(dup \"0\")",
        "(drop)",
        "(drop abc)",
        "(drop -1)",
        "(assign_mut abc 1 (var 0))",
        "(assign_mut -1 1 (var 0))",
        "(const_u64)",
        "(const_u64 \"42\")",
        "(const_u64 -1)",
        "(const_i64)",
        "(const_i64 \"42\")",
        "(const_f64)",
        "(const_f64 \"3.14\")",
    ];

    for case in bad_cases {
        assert_e0103(case);
    }
}

#[test]
fn test_swm_062_valid_drop_reuse_and_reuse_roundtrip() {
    let expr = parse_wire_expr(
        "(let (drop_reuse 0) (reuse 1 \"Node\" (var 0) (const_u64 42)))",
    )
    .expect("Valid drop_reuse/reuse S-expr must parse");

    assert_eq!(
        expr,
        WireExpr::Let(
            Box::new(WireExpr::DropReuse(0)),
            Box::new(WireExpr::Reuse(
                1,
                "Node".to_string(),
                vec![WireExpr::Var(0), WireExpr::ConstU64(42)]
            ))
        )
    );

    let module = WireModule {
        hash: [0x11; 32],
        decls: vec![WireDecl::Func(WireFunc {
            name: "fbip_step".to_string(),
            params: vec!["Node".to_string()],
            param_borrows: vec![false],
            ret_type: "Node".to_string(),
            effects: vec!["pure".to_string()],
            requires: vec![],
            ensures: vec![],
            body: expr,
        })],
    };

    let formatted = format_wire_sexpr(&module);
    let reparsed = parse_wire_module(&formatted).expect("Formatted S-expr module must reparse");
    assert_eq!(module.decls, reparsed.decls);
}
