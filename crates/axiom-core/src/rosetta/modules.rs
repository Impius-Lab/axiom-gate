#![forbid(unsafe_code)]

use crate::ir::memory::MemoryOp;
use crate::ir::nodes::{BinaryOp, Expr, Literal};
use crate::ir::regions::{Declaration, LambdaNode, OmegaNode};
use crate::ir::types::{Param, PrimitiveType, Type};

/// Constructs the AST for Rosetta Stone Example 1: tensor_matmul
pub fn build_rosetta_01_tensor_matmul() -> OmegaNode {
    let matmul_fn = Declaration::Func(LambdaNode {
        name: Some("matmul".into()),
        params: vec![
            Param {
                name: "a".into(),
                ty: Type::Tensor {
                    element: PrimitiveType::F32,
                    dims: vec![128, 64],
                },
                is_borrow: true,
            },
            Param {
                name: "b".into(),
                ty: Type::Tensor {
                    element: PrimitiveType::F32,
                    dims: vec![64, 256],
                },
                is_borrow: true,
            },
        ],
        ret_type: Type::Tensor {
            element: PrimitiveType::F32,
            dims: vec![128, 256],
        },
        effects: vec!["pure".into()],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::DialectOp {
            dialect: "tensor".into(),
            op: "matmul".into(),
            args: vec![Expr::Var("a".into()), Expr::Var("b".into())],
            attrs: vec![
                ("m".into(), "128".into()),
                ("k".into(), "64".into()),
                ("n".into(), "256".into()),
            ],
        }),
    });

    OmegaNode {
        name: "tensor_matmul".into(),
        declarations: vec![matmul_fn],
        digest: None,
    }
}

/// Constructs the AST for Rosetta Stone Example 2: agent_task_scheduler
pub fn build_rosetta_02_agent_task_scheduler() -> OmegaNode {
    let task_type = Declaration::TypeDef {
        name: "Task".into(),
        ty: Type::Record(vec![
            ("id".into(), Type::Primitive(PrimitiveType::U64)),
            ("priority".into(), Type::Primitive(PrimitiveType::U64)),
            ("gas".into(), Type::Primitive(PrimitiveType::U64)),
        ]),
    };

    let schedule_fn = Declaration::Func(LambdaNode {
        name: Some("schedule_task".into()),
        params: vec![
            Param {
                name: "task".into(),
                ty: Type::Var("Task".into()),
                is_borrow: false,
            },
            Param {
                name: "gas_state".into(),
                ty: Type::LinearState("Gas".into()),
                is_borrow: false,
            },
        ],
        ret_type: Type::Primitive(PrimitiveType::Bool),
        effects: vec!["resource".into()],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Binary {
            op: BinaryOp::Gt,
            lhs: Box::new(Expr::FieldAccess {
                target: Box::new(Expr::Var("task".into())),
                field: "priority".into(),
            }),
            rhs: Box::new(Expr::Const(Literal::U64(0))),
        }),
    });

    OmegaNode {
        name: "agent_task_scheduler".into(),
        declarations: vec![task_type, schedule_fn],
        digest: None,
    }
}

/// Constructs the AST for Rosetta Stone Example 3: perceus_tree_fusion
pub fn build_rosetta_03_perceus_tree_fusion() -> OmegaNode {
    let tree_type = Declaration::TypeDef {
        name: "Tree".into(),
        ty: Type::Record(vec![
            ("val".into(), Type::Primitive(PrimitiveType::I64)),
            ("left".into(), Type::Primitive(PrimitiveType::U64)),
            ("right".into(), Type::Primitive(PrimitiveType::U64)),
        ]),
    };

    let fuse_fn = Declaration::Func(LambdaNode {
        name: Some("fuse_node".into()),
        params: vec![
            Param {
                name: "t".into(),
                ty: Type::Var("Tree".into()),
                is_borrow: false,
            },
            Param {
                name: "delta".into(),
                ty: Type::Primitive(PrimitiveType::I64),
                is_borrow: false,
            },
        ],
        ret_type: Type::Var("Tree".into()),
        effects: vec!["pure".into()],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Let {
            name: "new_val".into(),
            val: Box::new(Expr::Binary {
                op: BinaryOp::Add,
                lhs: Box::new(Expr::FieldAccess {
                    target: Box::new(Expr::Var("t".into())),
                    field: "val".into(),
                }),
                rhs: Box::new(Expr::Var("delta".into())),
            }),
            body: Box::new(Expr::Let {
                name: "left_child".into(),
                val: Box::new(Expr::FieldAccess {
                    target: Box::new(Expr::Var("t".into())),
                    field: "left".into(),
                }),
                body: Box::new(Expr::Let {
                    name: "right_child".into(),
                    val: Box::new(Expr::FieldAccess {
                        target: Box::new(Expr::Var("t".into())),
                        field: "right".into(),
                    }),
                    body: Box::new(Expr::Block(vec![
                        Expr::Memory(MemoryOp::DropReuse("t".into())),
                        Expr::Memory(MemoryOp::Reuse {
                            token: "t".into(),
                            ctor: "Tree".into(),
                            args: vec![
                                Expr::Var("new_val".into()),
                                Expr::Var("left_child".into()),
                                Expr::Var("right_child".into()),
                            ],
                        }),
                    ])),
                }),
            }),
        }),
    });

    OmegaNode {
        name: "perceus_tree_fusion".into(),
        declarations: vec![tree_type, fuse_fn],
        digest: None,
    }
}

/// Constructs the AST for Rosetta Stone Example 4: merkle_dag_consensus
pub fn build_rosetta_04_merkle_dag_consensus() -> OmegaNode {
    let hash_fn = Declaration::Func(LambdaNode {
        name: Some("verify_node".into()),
        params: vec![
            Param {
                name: "left_hash".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
            Param {
                name: "right_hash".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
        ],
        ret_type: Type::Primitive(PrimitiveType::U64),
        effects: vec!["pure".into()],
        preconditions: vec![],
        postconditions: vec![],
        body: Box::new(Expr::Binary {
            op: BinaryOp::BitXor,
            lhs: Box::new(Expr::Var("left_hash".into())),
            rhs: Box::new(Expr::Var("right_hash".into())),
        }),
    });

    OmegaNode {
        name: "merkle_dag_consensus".into(),
        declarations: vec![hash_fn],
        digest: None,
    }
}

/// Constructs the AST for Rosetta Stone Example 5: verified_crypto_keccak
pub fn build_rosetta_05_verified_crypto_keccak() -> OmegaNode {
    let keccak_step = Declaration::Func(LambdaNode {
        name: Some("keccak_theta_step".into()),
        params: vec![
            Param {
                name: "state".into(),
                ty: Type::Array {
                    element: Box::new(Type::Primitive(PrimitiveType::U64)),
                    size: 25,
                },
                is_borrow: false,
            },
            Param {
                name: "round".into(),
                ty: Type::Primitive(PrimitiveType::U64),
                is_borrow: false,
            },
        ],
        ret_type: Type::Array {
            element: Box::new(Type::Primitive(PrimitiveType::U64)),
            size: 25,
        },
        effects: vec!["pure".into()],
        preconditions: vec![Expr::Binary {
            op: BinaryOp::Lt,
            lhs: Box::new(Expr::Var("round".into())),
            rhs: Box::new(Expr::Const(Literal::U64(24))),
        }],
        postconditions: vec![],
        body: Box::new(Expr::Var("state".into())),
    });

    OmegaNode {
        name: "verified_crypto_keccak".into(),
        declarations: vec![keccak_step],
        digest: None,
    }
}
