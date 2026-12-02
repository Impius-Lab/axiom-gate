use std::fs;
use std::path::Path;

#[test]
fn test_zero_forbidden_dependencies() {
    let cargo_toml_path = Path::new(env!("CARGO_MANIFEST_DIR")).join("Cargo.toml");
    let content = fs::read_to_string(&cargo_toml_path).expect("Failed to read Cargo.toml");

    let forbidden = [
        "axiom-core",
        "axiom-codec",
        "axiom-cli",
        "z3",
        "llvm",
        "mlir",
        "tokio",
        "regex",
    ];

    for dep in &forbidden {
        assert!(
            !content.contains(dep),
            "CRITICAL: crates/axiom-tcb MUST NOT depend on '{dep}'!"
        );
    }
}
