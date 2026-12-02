#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SurfaceModule {
    pub name: String,
    pub decls: Vec<SurfaceDecl>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SurfaceVariant {
    pub name: String,
    pub fields: Vec<(String, String)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SurfaceDecl {
    Use {
        module: String,
    },
    Func(SurfaceFunc),
    TypeDef {
        name: String,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        type_params: Vec<String>,
        fields: Vec<(String, String)>,
    },
    EnumDef {
        name: String,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        type_params: Vec<String>,
        variants: Vec<SurfaceVariant>,
    },
    EffectDef {
        name: String,
        ops: Vec<(String, String)>,
    },
    MutualBlock(Vec<SurfaceDecl>),
}

impl SurfaceDecl {
    pub fn name(&self) -> Option<&str> {
        match self {
            Self::Use { .. } => None,
            Self::Func(f) => Some(&f.name),
            Self::TypeDef { name, .. } => Some(name),
            Self::EnumDef { name, .. } => Some(name),
            Self::EffectDef { name, .. } => Some(name),
            Self::MutualBlock(_) => None,
        }
    }

    pub fn type_params(&self) -> &[String] {
        match self {
            Self::Func(f) => &f.type_params,
            Self::TypeDef { type_params, .. } | Self::EnumDef { type_params, .. } => type_params,
            _ => &[],
        }
    }

    pub fn type_def(name: impl Into<String>, fields: Vec<(String, String)>) -> Self {
        Self::TypeDef {
            name: name.into(),
            type_params: Vec::new(),
            fields,
        }
    }

    pub fn generic_type_def(
        name: impl Into<String>,
        type_params: Vec<String>,
        fields: Vec<(String, String)>,
    ) -> Self {
        Self::TypeDef {
            name: name.into(),
            type_params,
            fields,
        }
    }

    pub fn enum_def(name: impl Into<String>, variants: Vec<SurfaceVariant>) -> Self {
        Self::EnumDef {
            name: name.into(),
            type_params: Vec::new(),
            variants,
        }
    }

    pub fn generic_enum_def(
        name: impl Into<String>,
        type_params: Vec<String>,
        variants: Vec<SurfaceVariant>,
    ) -> Self {
        Self::EnumDef {
            name: name.into(),
            type_params,
            variants,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SurfaceParam {
    pub name: String,
    pub ty: String,
    pub is_borrow: bool,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SurfaceFunc {
    pub name: String,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub type_params: Vec<String>,
    pub params: Vec<SurfaceParam>,
    pub ret_type: String,
    pub effects: Vec<String>,
    pub requires: Vec<SurfaceExpr>,
    pub ensures: Vec<SurfaceExpr>,
    pub body: SurfaceExpr,
}

impl SurfaceFunc {
    pub fn new(
        name: impl Into<String>,
        params: Vec<SurfaceParam>,
        ret_type: impl Into<String>,
        effects: Vec<String>,
        body: SurfaceExpr,
    ) -> Self {
        Self {
            name: name.into(),
            type_params: Vec::new(),
            params,
            ret_type: ret_type.into(),
            effects,
            requires: Vec::new(),
            ensures: Vec::new(),
            body,
        }
    }

    pub fn with_type_params(mut self, type_params: Vec<String>) -> Self {
        self.type_params = type_params;
        self
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SurfacePattern {
    Wildcard,
    Var(String),
    LitU64(u64),
    LitI64(i64),
    LitBool(bool),
    Record {
        ctor: String,
        fields: Vec<(String, String)>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SurfaceMatchArm {
    pub pattern: SurfacePattern,
    pub body: SurfaceExpr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SurfaceExpr {
    Var(String),
    ConstU64(u64),
    ConstI64(i64),
    ConstF64(u64),
    ConstBool(bool),
    ConstUnit,
    StringLit(String),
    Let {
        name: String,
        val: Box<SurfaceExpr>,
        body: Box<SurfaceExpr>,
    },
    If {
        cond: Box<SurfaceExpr>,
        then_branch: Box<SurfaceExpr>,
        else_branch: Box<SurfaceExpr>,
    },
    Match {
        scrutinee: Box<SurfaceExpr>,
        arms: Vec<SurfaceMatchArm>,
    },
    Loop {
        init: Vec<(String, SurfaceExpr)>,
        cond: Box<SurfaceExpr>,
        step: Box<SurfaceExpr>,
    },
    Call {
        func: String,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        type_args: Vec<String>,
        args: Vec<SurfaceExpr>,
    },
    Binary {
        op: String,
        lhs: Box<SurfaceExpr>,
        rhs: Box<SurfaceExpr>,
    },
    Unary {
        op: String,
        expr: Box<SurfaceExpr>,
    },
    Block(Vec<SurfaceExpr>),
    RecordConstruct {
        ctor: String,
        #[serde(default, skip_serializing_if = "Vec::is_empty")]
        type_args: Vec<String>,
        fields: Vec<(String, SurfaceExpr)>,
    },
    FieldAccess {
        target: Box<SurfaceExpr>,
        field: String,
    },
    DialectOp {
        dialect: String,
        op: String,
        args: Vec<SurfaceExpr>,
        attrs: Vec<(String, String)>,
    },
    Ret(Box<SurfaceExpr>),
    DropReuse(String),
    Reuse {
        token: String,
        ctor: String,
        args: Vec<SurfaceExpr>,
    },
    LetMut {
        name: String,
        val: Box<SurfaceExpr>,
        body: Box<SurfaceExpr>,
    },
    AssignMut {
        target: String,
        val: Box<SurfaceExpr>,
        body: Box<SurfaceExpr>,
    },
    Dup(String),
    Drop(String),
    RegionScope {
        region: String,
        body: Box<SurfaceExpr>,
    },
    RegionAlloc {
        region: String,
        ctor: String,
        args: Vec<SurfaceExpr>,
    },
}

impl SurfaceExpr {
    pub fn call(func: impl Into<String>, args: Vec<SurfaceExpr>) -> Self {
        Self::Call {
            func: func.into(),
            type_args: Vec::new(),
            args,
        }
    }

    pub fn call_generic(
        func: impl Into<String>,
        type_args: Vec<String>,
        args: Vec<SurfaceExpr>,
    ) -> Self {
        Self::Call {
            func: func.into(),
            type_args,
            args,
        }
    }

    pub fn record_construct(
        ctor: impl Into<String>,
        fields: Vec<(String, SurfaceExpr)>,
    ) -> Self {
        Self::RecordConstruct {
            ctor: ctor.into(),
            type_args: Vec::new(),
            fields,
        }
    }

    pub fn record_construct_generic(
        ctor: impl Into<String>,
        type_args: Vec<String>,
        fields: Vec<(String, SurfaceExpr)>,
    ) -> Self {
        Self::RecordConstruct {
            ctor: ctor.into(),
            type_args,
            fields,
        }
    }
}
