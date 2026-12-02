#![forbid(unsafe_code)]

//! Dynamic value representation for foreign function ingress and egress (`FfiValue`).
//!
//! Provides bidirectional conversion with `serde_json::Value` and typed extraction
//! for all primitives, records, and list sequences.

use std::collections::BTreeMap;
use serde::{Deserialize, Serialize};

use crate::error::FfiError;

/// Dynamic value representation across the WebAssembly / WIT foreign boundary.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
#[serde(tag = "type", content = "value", rename_all = "snake_case")]
pub enum FfiValue {
    U8(u8),
    U16(u16),
    U32(u32),
    U64(u64),
    I8(i8),
    I16(i16),
    I32(i32),
    I64(i64),
    F32(f32),
    F64(f64),
    Bool(bool),
    String(String),
    SliceU64(Vec<u64>),
    SliceI64(Vec<i64>),
    SliceF64(Vec<f64>),
    SliceF32(Vec<f32>),
    SliceU8(Vec<u8>),
    List(Vec<FfiValue>),
    Record(BTreeMap<String, FfiValue>),
    Option(Option<Box<FfiValue>>),
    Result {
        is_ok: bool,
        payload: Box<FfiValue>,
    },
}

impl FfiValue {
    /// Attempt to extract as `u64`.
    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Self::U8(v) => Some(*v as u64),
            Self::U16(v) => Some(*v as u64),
            Self::U32(v) => Some(*v as u64),
            Self::U64(v) => Some(*v),
            Self::I8(v) if *v >= 0 => Some(*v as u64),
            Self::I16(v) if *v >= 0 => Some(*v as u64),
            Self::I32(v) if *v >= 0 => Some(*v as u64),
            Self::I64(v) if *v >= 0 => Some(*v as u64),
            _ => None,
        }
    }

    /// Attempt to extract as `i64`.
    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Self::I8(v) => Some(*v as i64),
            Self::I16(v) => Some(*v as i64),
            Self::I32(v) => Some(*v as i64),
            Self::I64(v) => Some(*v),
            Self::U8(v) => Some(*v as i64),
            Self::U16(v) => Some(*v as i64),
            Self::U32(v) => Some(*v as i64),
            Self::U64(v) => (*v).try_into().ok(),
            _ => None,
        }
    }

    /// Attempt to extract as `f64`.
    pub fn as_f64(&self) -> Option<f64> {
        match self {
            Self::F32(v) => Some(*v as f64),
            Self::F64(v) => Some(*v),
            _ => None,
        }
    }

    /// Attempt to extract as `bool`.
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(v) => Some(*v),
            _ => None,
        }
    }

    /// Attempt to extract as string reference.
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::String(s) => Some(s.as_str()),
            _ => None,
        }
    }

    /// Attempt to extract as list slice.
    pub fn as_list(&self) -> Option<&[FfiValue]> {
        match self {
            Self::List(items) => Some(items.as_slice()),
            _ => None,
        }
    }

    /// Attempt to extract as `f32`.
    pub fn as_f32(&self) -> Option<f32> {
        match self {
            Self::F32(v) => Some(*v),
            Self::F64(v) => Some(*v as f32),
            _ => None,
        }
    }

    /// Attempt to extract as `&[u64]`.
    pub fn as_slice_u64(&self) -> Option<&[u64]> {
        match self {
            Self::SliceU64(v) => Some(v.as_slice()),
            _ => None,
        }
    }

    /// Attempt to extract as `&[i64]`.
    pub fn as_slice_i64(&self) -> Option<&[i64]> {
        match self {
            Self::SliceI64(v) => Some(v.as_slice()),
            _ => None,
        }
    }

    /// Attempt to extract as `&[f64]`.
    pub fn as_slice_f64(&self) -> Option<&[f64]> {
        match self {
            Self::SliceF64(v) => Some(v.as_slice()),
            _ => None,
        }
    }

    /// Attempt to extract as `&[f32]`.
    pub fn as_slice_f32(&self) -> Option<&[f32]> {
        match self {
            Self::SliceF32(v) => Some(v.as_slice()),
            _ => None,
        }
    }

    /// Attempt to extract as `&[u8]`.
    pub fn as_slice_u8(&self) -> Option<&[u8]> {
        match self {
            Self::SliceU8(v) => Some(v.as_slice()),
            _ => None,
        }
    }

    /// Returns `true` if this value is a typed multi-slice buffer (`Slice*`).
    pub fn is_slice(&self) -> bool {
        matches!(
            self,
            Self::SliceU64(_)
                | Self::SliceI64(_)
                | Self::SliceF64(_)
                | Self::SliceF32(_)
                | Self::SliceU8(_)
        )
    }

    /// Attempt to extract as record map reference.
    pub fn as_record(&self) -> Option<&BTreeMap<String, FfiValue>> {
        match self {
            Self::Record(map) => Some(map),
            _ => None,
        }
    }

    /// Convert to JSON representation.
    pub fn to_json(&self) -> serde_json::Value {
        match self {
            Self::U8(v) => serde_json::Value::Number((*v).into()),
            Self::U16(v) => serde_json::Value::Number((*v).into()),
            Self::U32(v) => serde_json::Value::Number((*v).into()),
            Self::U64(v) => serde_json::Value::Number((*v).into()),
            Self::I8(v) => serde_json::Value::Number((*v).into()),
            Self::I16(v) => serde_json::Value::Number((*v).into()),
            Self::I32(v) => serde_json::Value::Number((*v).into()),
            Self::I64(v) => serde_json::Value::Number((*v).into()),
            Self::F32(v) => serde_json::Number::from_f64(*v as f64)
                .map(serde_json::Value::Number)
                .unwrap_or(serde_json::Value::Null),
            Self::F64(v) => serde_json::Number::from_f64(*v)
                .map(serde_json::Value::Number)
                .unwrap_or(serde_json::Value::Null),
            Self::Bool(v) => serde_json::Value::Bool(*v),
            Self::String(s) => serde_json::Value::String(s.clone()),
            Self::SliceU64(items) => serde_json::Value::Array(
                items
                    .iter()
                    .map(|&v| serde_json::Value::Number(v.into()))
                    .collect(),
            ),
            Self::SliceI64(items) => serde_json::Value::Array(
                items
                    .iter()
                    .map(|&v| serde_json::Value::Number(v.into()))
                    .collect(),
            ),
            Self::SliceF64(items) => serde_json::Value::Array(
                items
                    .iter()
                    .map(|&v| {
                        serde_json::Number::from_f64(v)
                            .map(serde_json::Value::Number)
                            .unwrap_or(serde_json::Value::Null)
                    })
                    .collect(),
            ),
            Self::SliceF32(items) => serde_json::Value::Array(
                items
                    .iter()
                    .map(|&v| {
                        serde_json::Number::from_f64(v as f64)
                            .map(serde_json::Value::Number)
                            .unwrap_or(serde_json::Value::Null)
                    })
                    .collect(),
            ),
            Self::SliceU8(items) => serde_json::Value::Array(
                items
                    .iter()
                    .map(|&v| serde_json::Value::Number(v.into()))
                    .collect(),
            ),
            Self::List(items) => {
                let json_items: Vec<serde_json::Value> = items.iter().map(|i| i.to_json()).collect();
                serde_json::Value::Array(json_items)
            }
            Self::Record(fields) => {
                let mut map = serde_json::Map::new();
                for (k, v) in fields {
                    map.insert(k.clone(), v.to_json());
                }
                serde_json::Value::Object(map)
            }
            Self::Option(opt) => match opt {
                Some(inner) => inner.to_json(),
                None => serde_json::Value::Null,
            },
            Self::Result { is_ok, payload } => {
                let mut map = serde_json::Map::new();
                let status = if *is_ok { "ok" } else { "err" };
                map.insert(status.to_string(), payload.to_json());
                serde_json::Value::Object(map)
            }
        }
    }

    /// Construct an `FfiValue` from untyped `serde_json::Value`.
    pub fn from_json(val: serde_json::Value) -> Result<Self, FfiError> {
        match val {
            serde_json::Value::Null => Ok(Self::Option(None)),
            serde_json::Value::Bool(b) => Ok(Self::Bool(b)),
            serde_json::Value::Number(n) => {
                if let Some(u) = n.as_u64() {
                    Ok(Self::U64(u))
                } else if let Some(i) = n.as_i64() {
                    Ok(Self::I64(i))
                } else if let Some(f) = n.as_f64() {
                    Ok(Self::F64(f))
                } else {
                    Err(FfiError::SerializationError(format!("Unsupported JSON number: {n}")))
                }
            }
            serde_json::Value::String(s) => Ok(Self::String(s)),
            serde_json::Value::Array(items) => {
                let mut list = Vec::with_capacity(items.len());
                for item in items {
                    list.push(Self::from_json(item)?);
                }
                Ok(Self::List(list))
            }
            serde_json::Value::Object(map) => {
                let mut record = BTreeMap::new();
                for (k, v) in map {
                    record.insert(k, Self::from_json(v)?);
                }
                Ok(Self::Record(record))
            }
        }
    }
}

impl From<u8> for FfiValue {
    fn from(v: u8) -> Self {
        Self::U8(v)
    }
}

impl From<u16> for FfiValue {
    fn from(v: u16) -> Self {
        Self::U16(v)
    }
}

impl From<u32> for FfiValue {
    fn from(v: u32) -> Self {
        Self::U32(v)
    }
}

impl From<u64> for FfiValue {
    fn from(v: u64) -> Self {
        Self::U64(v)
    }
}

impl From<i8> for FfiValue {
    fn from(v: i8) -> Self {
        Self::I8(v)
    }
}

impl From<i16> for FfiValue {
    fn from(v: i16) -> Self {
        Self::I16(v)
    }
}

impl From<i32> for FfiValue {
    fn from(v: i32) -> Self {
        Self::I32(v)
    }
}

impl From<i64> for FfiValue {
    fn from(v: i64) -> Self {
        Self::I64(v)
    }
}

impl From<f32> for FfiValue {
    fn from(v: f32) -> Self {
        Self::F32(v)
    }
}

impl From<f64> for FfiValue {
    fn from(v: f64) -> Self {
        Self::F64(v)
    }
}

impl From<bool> for FfiValue {
    fn from(v: bool) -> Self {
        Self::Bool(v)
    }
}

impl From<String> for FfiValue {
    fn from(s: String) -> Self {
        Self::String(s)
    }
}

impl From<&str> for FfiValue {
    fn from(s: &str) -> Self {
        Self::String(s.to_string())
    }
}

impl From<Vec<u64>> for FfiValue {
    fn from(v: Vec<u64>) -> Self {
        Self::SliceU64(v)
    }
}

impl From<Vec<i64>> for FfiValue {
    fn from(v: Vec<i64>) -> Self {
        Self::SliceI64(v)
    }
}

impl From<Vec<f64>> for FfiValue {
    fn from(v: Vec<f64>) -> Self {
        Self::SliceF64(v)
    }
}

impl From<Vec<f32>> for FfiValue {
    fn from(v: Vec<f32>) -> Self {
        Self::SliceF32(v)
    }
}

impl From<Vec<u8>> for FfiValue {
    fn from(v: Vec<u8>) -> Self {
        Self::SliceU8(v)
    }
}
