#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};
use std::fmt;

/// MLIR Types encompassing standard, axiom, and frontier domain dialects.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum MlirType {
    Unit,
    Bool,
    I(u32),
    SI(u32),
    UI(u32),
    F32,
    F64,
    Index,
    Clock,
    Reset,
    AxiomTok,
    AxiomPtr(Box<MlirType>),
    AxiomBorrow(Box<MlirType>),
    AxiomRegion,
    AxiomCap(String),
    AxiomState(String),
    AxiomMut(Box<MlirType>),
    MemRef {
        shape: Vec<i64>,
        elem_ty: Box<MlirType>,
        memory_space: Option<u32>,
    },
    Tensor {
        shape: Vec<Option<u64>>,
        elem_ty: Box<MlirType>,
    },
    Function {
        inputs: Vec<MlirType>,
        outputs: Vec<MlirType>,
    },
    Custom(String),
}

impl MlirType {
    pub fn is_integer(&self) -> bool {
        matches!(self, MlirType::I(_) | MlirType::SI(_) | MlirType::UI(_) | MlirType::Index)
    }

    pub fn is_float(&self) -> bool {
        matches!(self, MlirType::F32 | MlirType::F64)
    }

    pub fn bitwidth(&self) -> u32 {
        match self {
            MlirType::Unit => 0,
            MlirType::Bool => 1,
            MlirType::I(w) | MlirType::SI(w) | MlirType::UI(w) => *w,
            MlirType::F32 => 32,
            MlirType::F64 => 64,
            MlirType::Index => 64,
            MlirType::Clock | MlirType::Reset => 1,
            MlirType::AxiomTok => 64,
            MlirType::AxiomPtr(_) | MlirType::AxiomBorrow(_) => 64,
            MlirType::AxiomRegion => 64,
            MlirType::AxiomCap(_) | MlirType::AxiomState(_) => 64,
            MlirType::AxiomMut(inner) => inner.bitwidth(),
            MlirType::MemRef { .. } => 64,
            MlirType::Tensor { .. } => 64,
            MlirType::Function { .. } => 64,
            MlirType::Custom(_) => 64,
        }
    }
}

impl fmt::Display for MlirType {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            MlirType::Unit => write!(f, "none"),
            MlirType::Bool => write!(f, "i1"),
            MlirType::I(w) => write!(f, "i{w}"),
            MlirType::SI(w) => write!(f, "si{w}"),
            MlirType::UI(w) => write!(f, "ui{w}"),
            MlirType::F32 => write!(f, "f32"),
            MlirType::F64 => write!(f, "f64"),
            MlirType::Index => write!(f, "index"),
            MlirType::Clock => write!(f, "!seq.clock"),
            MlirType::Reset => write!(f, "!seq.reset"),
            MlirType::AxiomTok => write!(f, "!axiom.tok"),
            MlirType::AxiomPtr(inner) => write!(f, "!axiom.ptr<{inner}>"),
            MlirType::AxiomBorrow(inner) => write!(f, "!axiom.borrow<{inner}>"),
            MlirType::AxiomRegion => write!(f, "!axiom.region"),
            MlirType::AxiomCap(c) => write!(f, "!axiom.cap<\"{c}\">"),
            MlirType::AxiomState(s) => write!(f, "!axiom.state<\"{s}\">"),
            MlirType::AxiomMut(inner) => write!(f, "!axiom.mut<{inner}>"),
            MlirType::MemRef { shape, elem_ty, memory_space } => {
                write!(f, "memref<")?;
                for dim in shape {
                    if *dim < 0 {
                        write!(f, "?x")?;
                    } else {
                        write!(f, "{dim}x")?;
                    }
                }
                write!(f, "{elem_ty}")?;
                if let Some(space) = memory_space {
                    write!(f, ", {space}")?;
                }
                write!(f, ">")
            }
            MlirType::Tensor { shape, elem_ty } => {
                write!(f, "tensor<")?;
                for dim in shape {
                    match dim {
                        Some(d) => write!(f, "{d}x")?,
                        None => write!(f, "?x")?,
                    }
                }
                write!(f, "{elem_ty}>")
            }
            MlirType::Function { inputs, outputs } => {
                write!(f, "(")?;
                for (i, in_ty) in inputs.iter().enumerate() {
                    if i > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{in_ty}")?;
                }
                write!(f, ") -> ")?;
                if outputs.len() == 1 {
                    write!(f, "{}", outputs[0])
                } else {
                    write!(f, "(")?;
                    for (i, out_ty) in outputs.iter().enumerate() {
                        if i > 0 {
                            write!(f, ", ")?;
                        }
                        write!(f, "{out_ty}")?;
                    }
                    write!(f, ")")
                }
            }
            MlirType::Custom(s) => write!(f, "{s}"),
        }
    }
}
