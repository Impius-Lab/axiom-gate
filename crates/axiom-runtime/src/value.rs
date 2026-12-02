#![forbid(unsafe_code)]

use crate::heap::{HeapAddr, ReuseToken, StrHandle, VecHandle};
use crate::region::ArenaSlice;
use serde::{Deserialize, Serialize};

/// Concrete runtime value evaluated by the AXIOM interpreter.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum RuntimeValue {
    I64(i64),
    U64(u64),
    /// Raw IEEE-754 bit representation for deterministic equality and hashing.
    F64(u64),
    Bool(bool),
    Unit,
    String(String),
    /// Multi-valued tuple (used for multiple returns and Theta loop state vectors).
    Tuple(Vec<RuntimeValue>),
    /// Pointer to an inductive constructor cell allocated in the FbipHeap.
    HeapPtr(HeapAddr),
    /// Generation-checked handle to an owned growable `Vec<T>` in the FbipHeap (`v7.0`).
    VecHandle(VecHandle),
    /// Generation-checked handle to an owned RFC-3629 UTF-8 `Str` in the FbipHeap (`v7.0`).
    StrHandle(StrHandle),
    /// Borrowed immutable slice view `&[T]` (e.g. from `vec_as_slice`) (`v7.0`).
    SliceView(Vec<RuntimeValue>),
    /// Zero-sized WASI 0.2 capability token `Cap<"<label>">` (`v7.0`).
    CapToken(String),
    /// Slice allocated in a scoped linear bump-pointer region.
    ArenaPtr(ArenaSlice),
    /// Transient reuse token produced by drop_reuse.
    ReuseTok(Option<ReuseToken>),
    /// Inline / unboxed constructor.
    Ctor {
        name: String,
        fields: Vec<RuntimeValue>,
    },
    /// Functional closure with captured environment.
    Closure {
        func_name: String,
        captured: Vec<RuntimeValue>,
    },
}

impl RuntimeValue {
    pub fn type_name(&self) -> &'static str {
        match self {
            Self::I64(_) => "i64",
            Self::U64(_) => "u64",
            Self::F64(_) => "f64",
            Self::Bool(_) => "bool",
            Self::Unit => "unit",
            Self::String(_) => "String",
            Self::Tuple(_) => "tuple",
            Self::HeapPtr(_) => "HeapPtr",
            Self::VecHandle(_) => "VecHandle",
            Self::StrHandle(_) => "StrHandle",
            Self::SliceView(_) => "SliceView",
            Self::CapToken(_) => "CapToken",
            Self::ArenaPtr(_) => "ArenaPtr",
            Self::ReuseTok(_) => "ReuseTok",
            Self::Ctor { .. } => "Ctor",
            Self::Closure { .. } => "Closure",
        }
    }

    /// Extracts all child heap addresses directly or transitively contained within this value.
    pub fn child_heap_addrs(&self) -> Vec<HeapAddr> {
        let mut addrs = Vec::new();
        self.collect_heap_addrs(&mut addrs);
        addrs
    }

    /// Extracts all child `VecHandle`s directly or transitively owned within this value.
    pub fn child_vec_handles(&self) -> Vec<VecHandle> {
        let mut out = Vec::new();
        self.collect_vec_handles(&mut out);
        out
    }

    /// Extracts all child `StrHandle`s directly or transitively owned within this value.
    pub fn child_str_handles(&self) -> Vec<StrHandle> {
        let mut out = Vec::new();
        self.collect_str_handles(&mut out);
        out
    }

    fn collect_heap_addrs(&self, out: &mut Vec<HeapAddr>) {
        match self {
            Self::HeapPtr(addr) => out.push(*addr),
            Self::Tuple(items) => {
                for item in items {
                    item.collect_heap_addrs(out);
                }
            }
            Self::Ctor { fields, .. } => {
                for field in fields {
                    field.collect_heap_addrs(out);
                }
            }
            Self::Closure { captured, .. } => {
                for val in captured {
                    val.collect_heap_addrs(out);
                }
            }
            Self::I64(_)
            | Self::U64(_)
            | Self::F64(_)
            | Self::Bool(_)
            | Self::Unit
            | Self::String(_)
            | Self::VecHandle(_)
            | Self::StrHandle(_)
            | Self::SliceView(_)
            | Self::CapToken(_)
            | Self::ArenaPtr(_)
            | Self::ReuseTok(_) => {}
        }
    }

    fn collect_vec_handles(&self, out: &mut Vec<VecHandle>) {
        match self {
            Self::VecHandle(h) => out.push(*h),
            Self::Tuple(items) => {
                for item in items {
                    item.collect_vec_handles(out);
                }
            }
            Self::Ctor { fields, .. } => {
                for field in fields {
                    field.collect_vec_handles(out);
                }
            }
            Self::Closure { captured, .. } => {
                for val in captured {
                    val.collect_vec_handles(out);
                }
            }
            _ => {}
        }
    }

    fn collect_str_handles(&self, out: &mut Vec<StrHandle>) {
        match self {
            Self::StrHandle(h) => out.push(*h),
            Self::Tuple(items) => {
                for item in items {
                    item.collect_str_handles(out);
                }
            }
            Self::Ctor { fields, .. } => {
                for field in fields {
                    field.collect_str_handles(out);
                }
            }
            Self::Closure { captured, .. } => {
                for val in captured {
                    val.collect_str_handles(out);
                }
            }
            _ => {}
        }
    }

    pub fn as_i64(&self) -> Option<i64> {
        match self {
            Self::I64(v) => Some(*v),
            _ => None,
        }
    }

    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Self::U64(v) => Some(*v),
            Self::HeapPtr(addr) => Some(addr.0 as u64),
            _ => None,
        }
    }

    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Self::Bool(v) => Some(*v),
            _ => None,
        }
    }

    pub fn as_heap_ptr(&self) -> Option<HeapAddr> {
        match self {
            Self::HeapPtr(addr) => Some(*addr),
            Self::U64(n) => Some(HeapAddr(*n as usize)),
            _ => None,
        }
    }

    pub fn as_heap_addr(&self) -> Option<HeapAddr> {
        self.as_heap_ptr()
    }

    pub fn as_vec_handle(&self) -> Option<VecHandle> {
        match self {
            Self::VecHandle(h) => Some(*h),
            _ => None,
        }
    }

    pub fn as_str_handle(&self) -> Option<StrHandle> {
        match self {
            Self::StrHandle(h) => Some(*h),
            _ => None,
        }
    }

    pub fn as_slice_view(&self) -> Option<&[RuntimeValue]> {
        match self {
            Self::SliceView(items) => Some(items.as_slice()),
            _ => None,
        }
    }

    pub fn as_cap_token(&self) -> Option<&str> {
        match self {
            Self::CapToken(label) => Some(label.as_str()),
            _ => None,
        }
    }
}
