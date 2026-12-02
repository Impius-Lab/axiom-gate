#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum PrimitiveType {
    U8,
    U16,
    U32,
    U64,
    I8,
    I16,
    I32,
    I64,
    F32,
    F64,
    Bool,
    Unit,
}

#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum Type {
    Primitive(PrimitiveType),
    Var(String),
    Array {
        element: Box<Type>,
        size: usize,
    },
    Tensor {
        element: PrimitiveType,
        dims: Vec<usize>,
    },
    Record(Vec<(String, Type)>),
    RegionRef {
        region: String,
        inner: Box<Type>,
    },
    Borrow(Box<Type>),
    Capability(String),
    LinearState(String),
    Refined {
        base: PrimitiveType,
        var: String,
        predicate: String,
    },
    Func {
        params: Vec<Type>,
        ret: Box<Type>,
        effects: Vec<String>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Param {
    pub name: String,
    pub ty: Type,
    pub is_borrow: bool,
}
