use axiom_core::cnf::{canonical_topological_sort, validate_declaration_order};
use axiom_core::error::CoreError;
use axiom_core::ir::nodes::Expr;
use axiom_core::ir::regions::{Declaration, LambdaNode};
use axiom_core::ir::types::{PrimitiveType, Type};

#[test]
fn test_cnf_forward_reference_rejection() {
    // f1 calls f2, but f2 is defined after f1
    let f1 = Declaration::Func(LambdaNode {
        name: Some("f1".into()),
        params: vec![],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Call {
            func: Box::new(Expr::Var("f2".into())),
            args: vec![],
        }),
    });

    let f2 = Declaration::Func(LambdaNode {
        name: Some("f2".into()),
        params: vec![],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Var("x".into())),
    });

    let decls = vec![f1, f2];

    let val_res = validate_declaration_order(&decls);
    assert!(val_res.is_err());
    match val_res.unwrap_err() {
        CoreError::IllegalForwardReference { symbol, defined_at, used_at } => {
            assert_eq!(symbol, "f2");
            assert_eq!(defined_at, 1);
            assert_eq!(used_at, 0);
        }
        _ => panic!("Expected IllegalForwardReference"),
    }
}

#[test]
fn test_cnf_blake3_tie_breaking_determinism() {
    let d_alpha = Declaration::TypeDef {
        name: "Alpha".into(),
        ty: Type::Primitive(PrimitiveType::U64),
    };
    let d_beta = Declaration::TypeDef {
        name: "Beta".into(),
        ty: Type::Primitive(PrimitiveType::U32),
    };
    let d_gamma = Declaration::TypeDef {
        name: "Gamma".into(),
        ty: Type::Primitive(PrimitiveType::I64),
    };

    // Independent declarations in two different initial orderings
    let order1 = vec![d_alpha.clone(), d_beta.clone(), d_gamma.clone()];
    let order2 = vec![d_gamma.clone(), d_alpha.clone(), d_beta.clone()];

    let sorted1 = canonical_topological_sort(&order1).unwrap();
    let sorted2 = canonical_topological_sort(&order2).unwrap();

    // Both must yield the exact identical sorted order based on BLAKE3 digests!
    assert_eq!(sorted1, sorted2);
}

#[test]
fn test_cnf_mutual_block_allowed() {
    let f1 = Declaration::Func(LambdaNode {
        name: Some("f1".into()),
        params: vec![],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Call {
            func: Box::new(Expr::Var("f2".into())),
            args: vec![],
        }),
    });

    let f2 = Declaration::Func(LambdaNode {
        name: Some("f2".into()),
        params: vec![],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec![],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Call {
            func: Box::new(Expr::Var("f1".into())),
            args: vec![],
        }),
    });

    let mutual = Declaration::MutualBlock {
        declarations: vec![f1, f2],
    };

    let decls = vec![mutual];
    assert!(validate_declaration_order(&decls).is_ok());
    assert!(canonical_topological_sort(&decls).is_ok());
}
