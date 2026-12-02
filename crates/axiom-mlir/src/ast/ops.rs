#![forbid(unsafe_code)]

use super::region::MlirRegion;
use super::types::MlirType;
use super::values::MlirValue;
use serde::{Deserialize, Serialize};

/// MLIR Attribute values.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum MlirAttr {
    String(String),
    Int(i64, MlirType),
    Float(String),
    Bool(bool),
    Type(MlirType),
    Symbol(String),
    Array(Vec<MlirAttr>),
    Dict(Vec<(String, MlirAttr)>),
}

/// A structured MLIR operation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct MlirOp {
    pub dialect: String,
    pub op_name: String,
    pub operands: Vec<MlirValue>,
    pub results: Vec<(MlirValue, MlirType)>,
    pub attributes: Vec<(String, MlirAttr)>,
    pub regions: Vec<MlirRegion>,
}

impl MlirOp {
    pub fn new(dialect: impl Into<String>, op_name: impl Into<String>) -> Self {
        Self {
            dialect: dialect.into(),
            op_name: op_name.into(),
            operands: Vec::new(),
            results: Vec::new(),
            attributes: Vec::new(),
            regions: Vec::new(),
        }
    }

    pub fn with_operands(mut self, operands: Vec<MlirValue>) -> Self {
        self.operands = operands;
        self
    }

    pub fn with_results(mut self, results: Vec<(MlirValue, MlirType)>) -> Self {
        self.results = results;
        self
    }

    pub fn with_attributes(mut self, attributes: Vec<(String, MlirAttr)>) -> Self {
        self.attributes = attributes;
        self
    }

    pub fn with_regions(mut self, regions: Vec<MlirRegion>) -> Self {
        self.regions = regions;
        self
    }

    pub fn full_name(&self) -> String {
        format!("{}.{}", self.dialect, self.op_name)
    }

    pub fn get_attr(&self, key: &str) -> Option<&MlirAttr> {
        self.attributes.iter().find(|(k, _)| k == key).map(|(_, v)| v)
    }
}
