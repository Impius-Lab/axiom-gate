#![forbid(unsafe_code)]

use super::nodes::Expr;
use super::types::{Param, Type};
use serde::{Deserialize, Serialize};

/// Γ (Gamma) Region: Structured conditional branching replacing basic blocks
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GammaNode {
    pub condition: Box<Expr>,
    pub then_branch: Box<Expr>,
    pub else_branch: Box<Expr>,
}

/// Θ (Theta) Region: Structured recurrent looping without cyclic CFG edges
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ThetaNode {
    pub initial_values: Vec<Expr>,
    pub initial_states: Vec<Expr>,
    pub predicate: Box<Expr>,
    pub step_body: Box<Expr>,
}

/// Λ (Lambda) Region: Functional abstraction with effects and Hoare contracts
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct LambdaNode {
    pub name: Option<String>,
    pub params: Vec<Param>,
    pub ret_type: Type,
    pub effects: Vec<String>,
    pub preconditions: Vec<Expr>,
    pub postconditions: Vec<Expr>,
    pub body: Box<Expr>,
}

/// Top-level declaration in an AXIOM module
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Declaration {
    Func(LambdaNode),
    TypeDef {
        name: String,
        ty: Type,
    },
    EffectDef {
        name: String,
        operations: Vec<(String, Type)>,
    },
    MutualBlock {
        declarations: Vec<Declaration>,
    },
}

impl Declaration {
    pub fn name(&self) -> Option<&str> {
        match self {
            Self::Func(lam) => lam.name.as_deref(),
            Self::TypeDef { name, .. } => Some(name.as_str()),
            Self::EffectDef { name, .. } => Some(name.as_str()),
            Self::MutualBlock { .. } => None,
        }
    }
}

/// Ω (Omega) Region: Module compilation boundary identified by 256-bit BLAKE3 digest
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OmegaNode {
    pub name: String,
    pub declarations: Vec<Declaration>,
    pub digest: Option<String>,
}
