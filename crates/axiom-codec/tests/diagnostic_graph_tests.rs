use axiom_codec::parser::parse_surface;

#[test]
fn test_parse_invalid_syntax_emits_structured_diagnostic_graph() {
    let invalid_src = "fn bad_syntax( { let x = ; }";
    let err = parse_surface(invalid_src).unwrap_err();

    assert_eq!(err.schema, "https://axiom-lang.org/spec/v0.1/diagnostic_graph.json");
    assert_eq!(err.status, "PARSE_ERROR");
    assert!(err.error_code.starts_with("E01"));
    assert!(err.source_span.start_line >= 1);

    // Verify it serializes into valid JSON
    let json_str = serde_json::to_string(&err).unwrap();
    assert!(json_str.contains(r#""$schema":"https://axiom-lang.org/spec/v0.1/diagnostic_graph.json""#));
    assert!(json_str.contains(r#""status":"PARSE_ERROR""#));
}
