#![forbid(unsafe_code)]

use super::memory::MemoryOp;
use super::regions::{GammaNode, LambdaNode, ThetaNode};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Literal {
    U64(u64),
    I64(i64),
    F64Bits(u64),
    Bool(bool),
    Unit,
    String(String),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Eq,
    Neq,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    BitAnd,
    BitOr,
    BitXor,
}

impl BinaryOp {
    pub fn is_commutative(&self) -> bool {
        matches!(
            self,
            Self::Add | Self::Mul | Self::Eq | Self::Neq | Self::And | Self::Or | Self::BitAnd | Self::BitOr | Self::BitXor
        )
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum UnaryOp {
    Neg,
    Not,
    BitNot,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Expr {
    Var(String),
    Const(Literal),
    Let {
        name: String,
        val: Box<Expr>,
        body: Box<Expr>,
    },
    LetMut {
        name: String,
        val: Box<Expr>,
        body: Box<Expr>,
    },
    AssignMut {
        target: String,
        val: Box<Expr>,
        body: Box<Expr>,
    },
    Binary {
        op: BinaryOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Unary {
        op: UnaryOp,
        expr: Box<Expr>,
    },
    Call {
        func: Box<Expr>,
        args: Vec<Expr>,
    },
    Gamma(GammaNode),
    Theta(ThetaNode),
    Lambda(LambdaNode),
    Memory(MemoryOp),
    Block(Vec<Expr>),
    Return(Box<Expr>),
    RecordConstruct {
        ctor: String,
        fields: Vec<(String, Expr)>,
    },
    FieldAccess {
        target: Box<Expr>,
        field: String,
    },
    DialectOp {
        dialect: String,
        op: String,
        args: Vec<Expr>,
        attrs: Vec<(String, String)>,
    },
}
