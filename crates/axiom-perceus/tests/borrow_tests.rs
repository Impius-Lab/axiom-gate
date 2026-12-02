#![forbid(unsafe_code)]
#![allow(clippy::uninlined_format_args)]

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_perceus::borrow::infer_borrow_parameters;

fn make_test_module(decls: Vec<WireDecl>) -> WireModule {
    WireModule {
        hash: [0u8; 32],
        decls,
    }
}

#[test]
fn test_read_only_tree_sum_infers_borrow() {
    // fn tree_sum(t: Tree) -> i64 with [pure] {
    //   t.val
    // }
    let func = WireFunc::new(
        "tree_sum",
        vec!["Tree".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "val".into()),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![
                ("val".into(), "i64".into()),
                ("left".into(), "u64".into()),
                ("right".into(), "u64".into()),
            ],
        },
        WireDecl::Func(func),
    ]);

    let summary = infer_borrow_parameters(&mut module).expect("Borrow inference failed");
    assert_eq!(summary.total_borrows_inferred, 1);
    assert_eq!(summary.per_function_borrows["tree_sum"], vec![true]);

    if let WireDecl::Func(f) = &module.decls[1] {
        assert_eq!(f.param_borrows, vec![true]);
    } else {
        panic!("Expected func declaration");
    }
}

#[test]
fn test_recursive_tree_sum_infers_borrow() {
    // Recursive tree_sum:
    // fn tree_sum(t: Tree) -> i64 {
    //   // if cond then 0 else add(t.val, tree_sum(t.left))
    //   Gamma(
    //     ConstBool(false),
    //     ConstI64(0),
    //     Call("tree_sum", [FieldAccess(Var(0), "left")])
    //   )
    // }
    let func = WireFunc::new(
        "tree_sum",
        vec!["Tree".into()],
        "i64",
        vec!["pure".into()],
        WireExpr::Gamma(
            Box::new(WireExpr::ConstBool(false)),
            Box::new(WireExpr::ConstI64(0)),
            Box::new(WireExpr::Call(
                "tree_sum".into(),
                vec![WireExpr::FieldAccess(
                    Box::new(WireExpr::Var(0)),
                    "left".into(),
                )],
            )),
        ),
    );

    let mut module = make_test_module(vec![
        WireDecl::TypeDef {
            name: "Tree".into(),
            fields: vec![
                ("val".into(), "i64".into()),
                ("left".into(), "Tree".into()),
                ("right".into(), "Tree".into()),
            ],
        },
        WireDecl::Func(func),
    ]);

    let summary = infer_borrow_parameters(&mut module).expect("Borrow inference failed");
    assert_eq!(summary.per_function_borrows["tree_sum"], vec![true]);
}

#[test]
fn test_identity_function_infers_owned() {
    // fn id_tree(t: Tree) -> Tree {
    //   t // Returns t -> cannot be borrowed!
    // }
    let func = WireFunc::new(
        "id_tree",
        vec!["Tree".into()],
        "Tree",
        vec![],
        WireExpr::Var(0),
    );

    let mut module = make_test_module(vec![WireDecl::Func(func)]);
    let summary = infer_borrow_parameters(&mut module).expect("Borrow inference failed");
    assert_eq!(summary.total_borrows_inferred, 0);
    assert_eq!(summary.per_function_borrows["id_tree"], vec![false]);
}

#[test]
fn test_constructor_storage_infers_owned() {
    // fn store_tree(t: Tree) -> Container {
    //   ctor_Container(t) // Stored into heap cell -> cannot be borrowed!
    // }
    let func = WireFunc::new(
        "store_tree",
        vec!["Tree".into()],
        "Container",
        vec![],
        WireExpr::DialectOp {
            dialect: "core".into(),
            op: "ctor_Container".into(),
            args: vec![WireExpr::Var(0)],
            attrs: vec![],
        },
    );

    let mut module = make_test_module(vec![WireDecl::Func(func)]);
    let summary = infer_borrow_parameters(&mut module).expect("Borrow inference failed");
    assert_eq!(summary.total_borrows_inferred, 0);
    assert_eq!(summary.per_function_borrows["store_tree"], vec![false]);
}

#[test]
fn test_mutually_recursive_functions_infer_borrow() {
    // fn ping(t: Tree) -> i64 { pong(t) }
    // fn pong(t: Tree) -> i64 { ping(t) }
    let ping = WireFunc::new(
        "ping",
        vec!["Tree".into()],
        "i64",
        vec![],
        WireExpr::Call("pong".into(), vec![WireExpr::Var(0)]),
    );

    let pong = WireFunc::new(
        "pong",
        vec!["Tree".into()],
        "i64",
        vec![],
        WireExpr::Call("ping".into(), vec![WireExpr::Var(0)]),
    );

    let mut module = make_test_module(vec![WireDecl::Func(ping), WireDecl::Func(pong)]);
    let summary = infer_borrow_parameters(&mut module).expect("Borrow inference failed");
    assert_eq!(summary.per_function_borrows["ping"], vec![true]);
    assert_eq!(summary.per_function_borrows["pong"], vec![true]);
}

#[test]
fn test_callee_owned_demotes_caller_parameter() {
    // fn takes_owned(t: Tree) -> Tree { t }
    // fn caller(t: Tree) -> Tree { takes_owned(t) }
    let callee = WireFunc::new(
        "takes_owned",
        vec!["Tree".into()],
        "Tree",
        vec![],
        WireExpr::Var(0),
    );

    let caller = WireFunc::new(
        "caller",
        vec!["Tree".into()],
        "Tree",
        vec![],
        WireExpr::Call("takes_owned".into(), vec![WireExpr::Var(0)]),
    );

    let mut module = make_test_module(vec![WireDecl::Func(callee), WireDecl::Func(caller)]);
    let summary = infer_borrow_parameters(&mut module).expect("Borrow inference failed");
    assert_eq!(summary.per_function_borrows["takes_owned"], vec![false]);
    assert_eq!(summary.per_function_borrows["caller"], vec![false]);
}
