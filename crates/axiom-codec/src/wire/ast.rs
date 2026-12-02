#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};

/// Formats an optional generic parameter/argument list onto a base identifier:
/// `("Option", &["T"])` -> `"Option<T>"`, `("Point", &[])` -> `"Point"`.
pub fn format_generic_header(base: &str, params: &[String]) -> String {
    if params.is_empty() {
        base.to_string()
    } else {
        format!("{base}<{}>", params.join(", "))
    }
}

/// Splits a canonical generic header or type application into `(base_name, type_args)`
/// using balanced `<...>` and `[...]` delimiter tracking.
pub fn split_generic_header(header: &str) -> (&str, Vec<String>) {
    let trimmed = header.trim();
    let Some(lt_idx) = trimmed.find('<') else {
        return (trimmed, Vec::new());
    };
    if !trimmed.ends_with('>') {
        return (trimmed, Vec::new());
    }
    let base = trimmed[..lt_idx].trim();
    if base.is_empty() || base.starts_with('&') || base.starts_with('[') {
        return (trimmed, Vec::new());
    }

    let inner = &trimmed[lt_idx + 1..trimmed.len() - 1];
    let mut args = Vec::new();
    let mut start = 0usize;
    let mut angle_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut in_quotes = false;
    let mut escaped = false;

    for (idx, ch) in inner.char_indices() {
        if in_quotes {
            if escaped {
                escaped = false;
            } else if ch == '\\' {
                escaped = true;
            } else if ch == '"' {
                in_quotes = false;
            }
            continue;
        }
        match ch {
            '"' => in_quotes = true,
            '<' => angle_depth += 1,
            '>' => {
                if angle_depth == 0 {
                    return (trimmed, Vec::new());
                }
                angle_depth -= 1;
            }
            '[' => bracket_depth += 1,
            ']' => {
                if bracket_depth == 0 {
                    return (trimmed, Vec::new());
                }
                bracket_depth -= 1;
            }
            ',' if angle_depth == 0 && bracket_depth == 0 => {
                let piece = inner[start..idx].trim();
                if piece.is_empty() {
                    return (trimmed, Vec::new());
                }
                args.push(piece.to_string());
                start = idx + 1;
            }
            _ => {}
        }
    }

    if in_quotes || angle_depth != 0 || bracket_depth != 0 {
        return (trimmed, Vec::new());
    }
    let tail = inner[start..].trim();
    if tail.is_empty() {
        return (trimmed, Vec::new());
    }
    args.push(tail.to_string());
    (base, args)
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WireModule {
    pub hash: [u8; 32],
    pub decls: Vec<WireDecl>,
}

#[allow(clippy::large_enum_variant)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum WireDecl {
    Func(WireFunc),
    TypeDef {
        name: String,
        fields: Vec<(String, String)>,
    },
    EffectDef {
        name: String,
        ops: Vec<(String, String)>,
    },
}

impl WireDecl {
    pub fn name(&self) -> &str {
        match self {
            Self::Func(f) => &f.name,
            Self::TypeDef { name, .. } => name,
            Self::EffectDef { name, .. } => name,
        }
    }

    pub fn base_name(&self) -> &str {
        split_generic_header(self.name()).0
    }

    pub fn type_params(&self) -> Vec<String> {
        match self {
            Self::Func(f) => f.type_params(),
            Self::TypeDef { name, .. } => split_generic_header(name).1,
            Self::EffectDef { .. } => Vec::new(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct WireFunc {
    pub name: String,
    pub params: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub param_borrows: Vec<bool>,
    pub ret_type: String,
    pub effects: Vec<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub requires: Vec<WireExpr>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub ensures: Vec<WireExpr>,
    pub body: WireExpr,
}

impl WireFunc {
    pub fn new(
        name: impl Into<String>,
        params: Vec<String>,
        ret_type: impl Into<String>,
        effects: Vec<String>,
        body: WireExpr,
    ) -> Self {
        let param_count = params.len();
        Self {
            name: name.into(),
            params,
            param_borrows: vec![false; param_count],
            ret_type: ret_type.into(),
            effects,
            requires: Vec::new(),
            ensures: Vec::new(),
            body,
        }
    }

    pub fn with_contracts(
        mut self,
        param_borrows: Vec<bool>,
        requires: Vec<WireExpr>,
        ensures: Vec<WireExpr>,
    ) -> Self {
        self.param_borrows = param_borrows;
        self.requires = requires;
        self.ensures = ensures;
        self
    }

    pub fn base_name(&self) -> &str {
        split_generic_header(&self.name).0
    }

    pub fn type_params(&self) -> Vec<String> {
        split_generic_header(&self.name).1
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum WireExpr {
    Var(u32),
    FreeVar(String),
    ConstU64(u64),
    ConstI64(i64),
    ConstF64(u64),
    ConstBool(bool),
    ConstUnit,
    StringLit(String),
    Let(Box<WireExpr>, Box<WireExpr>),
    Gamma(Box<WireExpr>, Box<WireExpr>, Box<WireExpr>),
    Call(String, Vec<WireExpr>),
    Add(Box<WireExpr>, Box<WireExpr>),
    Sub(Box<WireExpr>, Box<WireExpr>),
    Mul(Box<WireExpr>, Box<WireExpr>),
    Le(Box<WireExpr>, Box<WireExpr>),
    Eq(Box<WireExpr>, Box<WireExpr>),
    Binary(String, Box<WireExpr>, Box<WireExpr>),
    Unary(String, Box<WireExpr>),
    Block(Vec<WireExpr>),
    Ret(Box<WireExpr>),
    FieldAccess(Box<WireExpr>, String),
    DropReuse(u32),
    Reuse(u32, String, Vec<WireExpr>),
    DialectOp {
        dialect: String,
        op: String,
        args: Vec<WireExpr>,
        attrs: Vec<(String, String)>,
    },
    Dup(u32),
    Drop(u32),
    RegionScope(String, Box<WireExpr>),
    RegionAlloc(String, String, Vec<WireExpr>),
    LetMut(Box<WireExpr>, Box<WireExpr>),
    AssignMut(u32, Box<WireExpr>, Box<WireExpr>),
}
