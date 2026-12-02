#![forbid(unsafe_code)]

//! Milestone P2-M3b: Deterministic Zero-GC FBIP Heap
//! Implements exact small-step Perceus operational memory rules from spec/01 §4 & §5.

pub use crate::telemetry::MemoryTelemetry;
use crate::value::RuntimeValue;
use serde::{Deserialize, Serialize};

/// Type-safe newtype handle for a slot in the FbipHeap.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct HeapAddr(pub usize);

impl HeapAddr {
    /// Sentinel NULL address (index 0).
    pub const NULL: HeapAddr = HeapAddr(0);

    #[inline]
    pub fn is_null(&self) -> bool {
        self.0 == 0
    }
}
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ReuseToken(pub HeapAddr);

/// Internal state of a cell slot in FbipHeap.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum CellSlot {
    /// Slot is actively occupied by a heap cell with reference count rc >= 1.
    Occupied {
        rc: usize,
        ctor: String,
        fields: Vec<RuntimeValue>,
    },
    /// Slot was dropped via drop_reuse with RC == 1;
    /// Slot is exclusively reserved for in-place reuse by the subsequent reuse opcode.
    FreedReserved {
        prev_ctor: String,
        prev_field_count: usize,
    },
    /// Slot is completely free and linked into the free list.
    Free {
        next_free: Option<usize>,
    },
}

/// Default hard capacity bound for `Vec<T>` buffers (elements) to prevent DoS/OOM.
pub const DEFAULT_MAX_VEC_CAPACITY: usize = 16 * 1024 * 1024;
/// Default hard byte bound for `Str` buffers (bytes) to prevent DoS/OOM.
pub const DEFAULT_MAX_STR_BYTES: usize = 16 * 1024 * 1024;

/// Generation-checked safe-Rust handle to an owned growable `Vec<T>` in `FbipHeap` (`v7.0`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct VecHandle {
    pub index: u32,
    pub generation: u32,
}

/// Generation-checked safe-Rust handle to an owned RFC-3629 UTF-8 `Str` in `FbipHeap` (`v7.0`).
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct StrHandle {
    pub index: u32,
    pub generation: u32,
}

/// Slot state for an owned `Vec<T>` entry in `FbipHeap`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum VecSlotState {
    Occupied {
        rc: usize,
        elem_type: String,
        data: Vec<RuntimeValue>,
        logical_cap: usize,
    },
    Free {
        next_free: Option<u32>,
    },
}

/// Generation-stamped `Vec<T>` table entry in `FbipHeap`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct VecSlot {
    pub generation: u32,
    pub state: VecSlotState,
}

/// Slot state for an owned RFC-3629 UTF-8 `Str` entry in `FbipHeap`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub enum StrSlotState {
    Occupied {
        rc: usize,
        bytes: Vec<u8>,
        logical_cap: usize,
    },
    Free {
        next_free: Option<u32>,
    },
}

/// Generation-stamped `Str` table entry in `FbipHeap`.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct StrSlot {
    pub generation: u32,
    pub state: StrSlotState,
}

/// Validates a byte slice strictly against RFC-3629 UTF-8 (rejecting overlong sequences,
/// UTF-16 surrogates `U+D800..=U+DFFF`, code points `> U+10FFFF`, and truncated sequences).
/// Returns `Ok(&str)` on valid UTF-8 or `Err(first_invalid_byte_offset)` on failure.
pub fn validate_utf8_rfc3629(bytes: &[u8]) -> Result<&str, usize> {
    std::str::from_utf8(bytes).map_err(|e| e.valid_up_to())
}

/// Strictly parses an unsigned base-10 ASCII integer string into `u64`.
/// Returns `Err(1)` on empty input, `Err(2)` on non-digit bytes, and `Err(3)` on `u64` overflow.
pub fn parse_strict_u64_str(s: &str) -> Result<u64, u64> {
    if s.is_empty() {
        return Err(1);
    }
    let mut acc = 0u64;
    for &b in s.as_bytes() {
        if !b.is_ascii_digit() {
            return Err(2);
        }
        let digit = (b - b'0') as u64;
        acc = acc
            .checked_mul(10)
            .and_then(|v| v.checked_add(digit))
            .ok_or(3u64)?;
    }
    Ok(acc)
}

/// Errors raised during heap operations.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum HeapError {
    #[error("Invalid heap address: index {0} out of bounds")]
    InvalidAddress(usize),

    #[error("Use after free: cell at heap address {0:?} is already freed")]
    UseAfterFree(HeapAddr),

    #[error("Double reuse detected: reuse token for address {0:?} was already consumed")]
    DoubleReuse(HeapAddr),

    #[error("Layout mismatch during reuse: expected {expected} fields for '{ctor}', got {actual} fields at {addr:?}")]
    LayoutMismatch {
        addr: HeapAddr,
        ctor: String,
        expected: usize,
        actual: usize,
    },

    #[error("Field index {field_idx} out of bounds for constructor '{ctor}' with {field_count} fields at {addr:?}")]
    FieldOutOfBounds {
        addr: HeapAddr,
        ctor: String,
        field_idx: usize,
        field_count: usize,
    },

    #[error("Memory leak detected: {live_cells} live cells remaining on heap")]
    MemoryLeak {
        live_cells: usize,
    },

    #[error("Stale or invalid Vec handle: {0:?}")]
    StaleVecHandle(VecHandle),

    #[error("Stale or invalid Str handle: {0:?}")]
    StaleStrHandle(StrHandle),

    #[error("Cannot mutate shared {handle_kind} handle at index {index} (rc = {rc} > 1)")]
    SharedMutation {
        handle_kind: &'static str,
        index: u32,
        rc: usize,
    },

    #[error("{kind} index {index} out of bounds (len = {len})")]
    IndexOutOfBounds {
        kind: &'static str,
        index: usize,
        len: usize,
    },

    #[error("{kind} capacity exceeded: requested {requested}, max allowed {max_allowed}")]
    CapacityExceeded {
        kind: &'static str,
        requested: usize,
        max_allowed: usize,
    },

    #[error("Invalid UTF-8 char boundary at byte offset {index} (len = {len})")]
    InvalidUtf8Boundary {
        index: usize,
        len: usize,
    },
}

#[derive(Debug, Clone, Copy)]
enum DropItem {
    Cell(HeapAddr),
    Vec(VecHandle),
    Str(StrHandle),
}

/// Deterministic cell store implementing exact small-step Perceus rules under `#![forbid(unsafe_code)]`.
#[derive(Debug, Clone, PartialEq)]
pub struct FbipHeap {
    slots: Vec<CellSlot>,
    first_free: Option<usize>,
    vec_slots: Vec<VecSlot>,
    vec_first_free: Option<u32>,
    str_slots: Vec<StrSlot>,
    str_first_free: Option<u32>,
    max_vec_capacity: usize,
    max_str_bytes: usize,
    telemetry: MemoryTelemetry,
}

impl Default for FbipHeap {
    fn default() -> Self {
        Self::new()
    }
}

impl FbipHeap {
    pub fn new() -> Self {
        Self {
            slots: vec![CellSlot::Free { next_free: None }],
            first_free: None,
            vec_slots: vec![VecSlot {
                generation: 0,
                state: VecSlotState::Free { next_free: None },
            }],
            vec_first_free: None,
            str_slots: vec![StrSlot {
                generation: 0,
                state: StrSlotState::Free { next_free: None },
            }],
            str_first_free: None,
            max_vec_capacity: DEFAULT_MAX_VEC_CAPACITY,
            max_str_bytes: DEFAULT_MAX_STR_BYTES,
            telemetry: MemoryTelemetry::default(),
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        let mut slots = Vec::with_capacity(capacity + 1);
        slots.push(CellSlot::Free { next_free: None });
        Self {
            slots,
            first_free: None,
            vec_slots: vec![VecSlot {
                generation: 0,
                state: VecSlotState::Free { next_free: None },
            }],
            vec_first_free: None,
            str_slots: vec![StrSlot {
                generation: 0,
                state: StrSlotState::Free { next_free: None },
            }],
            str_first_free: None,
            max_vec_capacity: DEFAULT_MAX_VEC_CAPACITY,
            max_str_bytes: DEFAULT_MAX_STR_BYTES,
            telemetry: MemoryTelemetry::default(),
        }
    }

    /// Configures explicit upper bounds on `Vec<T>` element capacity and `Str` byte length.
    pub fn with_collection_limits(mut self, max_vec_capacity: usize, max_str_bytes: usize) -> Self {
        self.max_vec_capacity = max_vec_capacity;
        self.max_str_bytes = max_str_bytes;
        self
    }

    pub fn max_vec_capacity(&self) -> usize {
        self.max_vec_capacity
    }

    pub fn max_str_bytes(&self) -> usize {
        self.max_str_bytes
    }

    /// Allocates a new constructor cell with initial RC = 1.
    /// Increments telemetry.heap_allocations only when minting a new slot or recycling a free slot.
    pub fn alloc_ctor(&mut self, ctor: impl Into<String>, fields: Vec<RuntimeValue>) -> HeapAddr {
        let ctor = ctor.into();
        let addr = if let Some(free_idx) = self.first_free {
            match self.slots.get(free_idx) {
                Some(CellSlot::Free { next_free }) => {
                    self.first_free = *next_free;
                }
                _ => panic!("Corrupted free list in FbipHeap at index {free_idx}"),
            }
            self.slots[free_idx] = CellSlot::Occupied {
                rc: 1,
                ctor,
                fields,
            };
            HeapAddr(free_idx)
        } else {
            let idx = self.slots.len();
            self.slots.push(CellSlot::Occupied {
                rc: 1,
                ctor,
                fields,
            });
            HeapAddr(idx)
        };

        self.telemetry.heap_allocations += 1;
        self.telemetry.current_live_cells += 1;
        self.telemetry.peak_live_cells =
            self.telemetry.peak_live_cells.max(self.telemetry.current_live_cells);

        addr
    }

    /// Rule E-Dup: Increments reference count `rc += 1` and updates telemetry.
    pub fn dup(&mut self, addr: HeapAddr) {
        let _ = self.try_dup(addr);
    }

    /// Checked Rule E-Dup.
    pub fn try_dup(&mut self, addr: HeapAddr) -> Result<(), HeapError> {
        let slot = self
            .slots
            .get_mut(addr.0)
            .ok_or(HeapError::InvalidAddress(addr.0))?;
        match slot {
            CellSlot::Occupied { rc, .. } => {
                *rc += 1;
                self.telemetry.dup_count += 1;
                Ok(())
            }
            CellSlot::FreedReserved { .. } | CellSlot::Free { .. } => {
                Err(HeapError::UseAfterFree(addr))
            }
        }
    }

    /// Rule E-Drop-Dec & E-Drop-Free: Decrements `rc -= 1`.
    /// If `rc == 1`, deeply drops child heap references and transitions slot to free list.
    /// Uses an iterative worklist to prevent Rust call-stack overflow on deep structures.
    pub fn drop(&mut self, addr: HeapAddr) {
        let _ = self.try_drop(addr);
    }

    fn push_value_children(val: &RuntimeValue, worklist: &mut Vec<DropItem>) {
        for child_addr in val.child_heap_addrs() {
            if !child_addr.is_null() {
                worklist.push(DropItem::Cell(child_addr));
            }
        }
        for vh in val.child_vec_handles() {
            worklist.push(DropItem::Vec(vh));
        }
        for sh in val.child_str_handles() {
            worklist.push(DropItem::Str(sh));
        }
    }

    fn dup_value_children(&mut self, val: &RuntimeValue) -> Result<(), HeapError> {
        for child_addr in val.child_heap_addrs() {
            if !child_addr.is_null() {
                self.try_dup(child_addr)?;
            }
        }
        for vh in val.child_vec_handles() {
            self.try_dup_vec(vh)?;
        }
        for sh in val.child_str_handles() {
            self.try_dup_str(sh)?;
        }
        Ok(())
    }

    /// Unified iterative worklist drop across ADT cells, `VecHandle`s, and `StrHandle`s.
    /// Prevents call-stack overflow on deep graphs and reclaims cross-container references cleanly.
    fn drain_drop_worklist(&mut self, mut worklist: Vec<DropItem>) -> Result<(), HeapError> {
        while let Some(item) = worklist.pop() {
            match item {
                DropItem::Cell(curr_addr) => {
                    if curr_addr.is_null() {
                        continue;
                    }
                    if curr_addr.0 >= self.slots.len() {
                        return Err(HeapError::InvalidAddress(curr_addr.0));
                    }
                    let slot = &mut self.slots[curr_addr.0];
                    match slot {
                        CellSlot::Occupied { rc, .. } => {
                            self.telemetry.drop_count += 1;
                            if *rc > 1 {
                                *rc -= 1;
                            } else {
                                self.telemetry.current_live_cells =
                                    self.telemetry.current_live_cells.saturating_sub(1);
                                let old_slot = std::mem::replace(
                                    slot,
                                    CellSlot::Free {
                                        next_free: self.first_free,
                                    },
                                );
                                self.first_free = Some(curr_addr.0);
                                if let CellSlot::Occupied { fields, .. } = old_slot {
                                    for field in &fields {
                                        Self::push_value_children(field, &mut worklist);
                                    }
                                }
                            }
                        }
                        CellSlot::FreedReserved { .. } | CellSlot::Free { .. } => {
                            return Err(HeapError::UseAfterFree(curr_addr));
                        }
                    }
                }
                DropItem::Vec(handle) => {
                    let idx = handle.index as usize;
                    let Some(slot) = self.vec_slots.get_mut(idx) else {
                        return Err(HeapError::StaleVecHandle(handle));
                    };
                    if idx == 0 || slot.generation != handle.generation {
                        return Err(HeapError::StaleVecHandle(handle));
                    }
                    match &mut slot.state {
                        VecSlotState::Occupied { rc, .. } => {
                            self.telemetry.drop_count += 1;
                            if *rc > 1 {
                                *rc -= 1;
                            } else {
                                self.telemetry.current_live_cells =
                                    self.telemetry.current_live_cells.saturating_sub(1);
                                let next_gen = slot.generation.wrapping_add(1).max(1);
                                slot.generation = next_gen;
                                let old_state = std::mem::replace(
                                    &mut slot.state,
                                    VecSlotState::Free {
                                        next_free: self.vec_first_free,
                                    },
                                );
                                self.vec_first_free = Some(handle.index);
                                if let VecSlotState::Occupied { data, .. } = old_state {
                                    for elem in &data {
                                        Self::push_value_children(elem, &mut worklist);
                                    }
                                }
                            }
                        }
                        VecSlotState::Free { .. } => {
                            return Err(HeapError::StaleVecHandle(handle));
                        }
                    }
                }
                DropItem::Str(handle) => {
                    let idx = handle.index as usize;
                    let Some(slot) = self.str_slots.get_mut(idx) else {
                        return Err(HeapError::StaleStrHandle(handle));
                    };
                    if idx == 0 || slot.generation != handle.generation {
                        return Err(HeapError::StaleStrHandle(handle));
                    }
                    match &mut slot.state {
                        StrSlotState::Occupied { rc, .. } => {
                            self.telemetry.drop_count += 1;
                            if *rc > 1 {
                                *rc -= 1;
                            } else {
                                self.telemetry.current_live_cells =
                                    self.telemetry.current_live_cells.saturating_sub(1);
                                let next_gen = slot.generation.wrapping_add(1).max(1);
                                slot.generation = next_gen;
                                slot.state = StrSlotState::Free {
                                    next_free: self.str_first_free,
                                };
                                self.str_first_free = Some(handle.index);
                            }
                        }
                        StrSlotState::Free { .. } => {
                            return Err(HeapError::StaleStrHandle(handle));
                        }
                    }
                }
            }
        }
        Ok(())
    }

    /// Checked Rule E-Drop.
    pub fn try_drop(&mut self, addr: HeapAddr) -> Result<(), HeapError> {
        if addr.is_null() {
            return Ok(());
        }
        if addr.0 >= self.slots.len() {
            return Err(HeapError::InvalidAddress(addr.0));
        }
        if matches!(
            self.slots[addr.0],
            CellSlot::FreedReserved { .. } | CellSlot::Free { .. }
        ) {
            return Err(HeapError::UseAfterFree(addr));
        }
        self.drain_drop_worklist(vec![DropItem::Cell(addr)])
    }

    /// Rule E-Drop-Reuse: If `rc == 1`, transitions slot to FreedReserved,
    /// iteratively drops child `HeapAddr`s/`VecHandle`s/`StrHandle`s, and returns `Some(ReuseToken(addr))`;
    /// if `rc > 1`, decrements `rc -= 1` and returns `None` (triggering copy-on-write fallback).
    pub fn drop_reuse(&mut self, addr: HeapAddr) -> Option<ReuseToken> {
        self.try_drop_reuse(addr).ok().flatten()
    }

    /// Checked Rule E-Drop-Reuse.
    pub fn try_drop_reuse(&mut self, addr: HeapAddr) -> Result<Option<ReuseToken>, HeapError> {
        if addr.0 == 0 || addr.0 >= self.slots.len() {
            return Err(HeapError::InvalidAddress(addr.0));
        }
        let children_to_drop = {
            let slot = &mut self.slots[addr.0];
            match slot {
                CellSlot::Occupied { rc, ctor, fields } => {
                    self.telemetry.drop_count += 1;
                    if *rc > 1 {
                        // Shared cell: copy-on-write fallback
                        *rc -= 1;
                        return Ok(None);
                    }
                    // Unique cell (rc == 1): reserve exclusively for in-place reuse
                    self.telemetry.current_live_cells =
                        self.telemetry.current_live_cells.saturating_sub(1);
                    let prev_ctor = std::mem::take(ctor);
                    let prev_field_count = fields.len();
                    let old_fields = std::mem::take(fields);

                    *slot = CellSlot::FreedReserved {
                        prev_ctor,
                        prev_field_count,
                    };

                    let mut children = Vec::new();
                    for field in &old_fields {
                        Self::push_value_children(field, &mut children);
                    }
                    children
                }
                CellSlot::FreedReserved { .. } | CellSlot::Free { .. } => {
                    return Err(HeapError::UseAfterFree(addr));
                }
            }
        };

        // SWM-027: Iteratively drop child subtrees previously owned by the recycled cell
        if !children_to_drop.is_empty() {
            self.drain_drop_worklist(children_to_drop)?;
        }

        Ok(Some(ReuseToken(addr)))
    }

    /// Rule E-Reuse-Alloc: When `Some(ReuseToken(addr))`, overwrites slot `addr` in-place
    /// with zero heap allocations (`telemetry.in_place_reuses += 1`, returns `addr`, `E-Reuse-Alloc`);
    /// when `None` (shared tree with `RC > 1`), falls back cleanly to `alloc_ctor(ctor, fields)`.
    pub fn reuse(
        &mut self,
        token: Option<ReuseToken>,
        ctor: impl Into<String>,
        fields: Vec<RuntimeValue>,
    ) -> HeapAddr {
        let ctor = ctor.into();
        match token {
            Some(ReuseToken(addr)) => {
                if let Some(slot) = self.slots.get_mut(addr.0) {
                    if let CellSlot::FreedReserved { .. } = slot {
                        *slot = CellSlot::Occupied {
                            rc: 1,
                            ctor,
                            fields,
                        };
                        self.telemetry.in_place_reuses += 1;
                        self.telemetry.current_live_cells += 1;
                        self.telemetry.peak_live_cells =
                            self.telemetry.peak_live_cells.max(self.telemetry.current_live_cells);
                        return addr;
                    }
                }
                // Fallback if slot was corrupted or double-reused
                self.alloc_ctor(ctor, fields)
            }
            None => {
                // Copy-on-write fallback for shared reference trees
                self.alloc_ctor(ctor, fields)
            }
        }
    }

    /// Checked Rule E-Reuse-Alloc.
    pub fn try_reuse(
        &mut self,
        token: Option<ReuseToken>,
        ctor: impl Into<String>,
        fields: Vec<RuntimeValue>,
    ) -> Result<HeapAddr, HeapError> {
        let ctor = ctor.into();
        match token {
            Some(ReuseToken(addr)) => {
                let slot = self
                    .slots
                    .get_mut(addr.0)
                    .ok_or(HeapError::InvalidAddress(addr.0))?;
                match slot {
                    CellSlot::FreedReserved {
                        prev_field_count, ..
                    } => {
                        if fields.len() != *prev_field_count {
                            return Err(HeapError::LayoutMismatch {
                                addr,
                                ctor,
                                expected: *prev_field_count,
                                actual: fields.len(),
                            });
                        }

                        *slot = CellSlot::Occupied {
                            rc: 1,
                            ctor,
                            fields,
                        };

                        self.telemetry.in_place_reuses += 1;
                        self.telemetry.current_live_cells += 1;
                        self.telemetry.peak_live_cells =
                            self.telemetry.peak_live_cells.max(self.telemetry.current_live_cells);

                        Ok(addr)
                    }
                    CellSlot::Occupied { .. } => Err(HeapError::DoubleReuse(addr)),
                    CellSlot::Free { .. } => Err(HeapError::UseAfterFree(addr)),
                }
            }
            None => Ok(self.alloc_ctor(ctor, fields)),
        }
    }

    /// Accesses the raw slot reference for introspection.
    #[inline]
    pub fn get_cell(&self, addr: HeapAddr) -> Option<&CellSlot> {
        self.slots.get(addr.0)
    }

    /// Reads occupied cell constructor and fields by address.
    pub fn get_occupied(&self, addr: HeapAddr) -> Result<(&str, &[RuntimeValue]), HeapError> {
        let slot = self
            .slots
            .get(addr.0)
            .ok_or(HeapError::InvalidAddress(addr.0))?;
        match slot {
            CellSlot::Occupied { ctor, fields, .. } => Ok((ctor.as_str(), fields.as_slice())),
            CellSlot::FreedReserved { .. } | CellSlot::Free { .. } => {
                Err(HeapError::UseAfterFree(addr))
            }
        }
    }

    /// Reads a specific field value by index.
    pub fn get_field(&self, addr: HeapAddr, field_idx: usize) -> Result<&RuntimeValue, HeapError> {
        let (ctor, fields) = self.get_occupied(addr)?;
        fields.get(field_idx).ok_or_else(|| HeapError::FieldOutOfBounds {
            addr,
            ctor: ctor.to_string(),
            field_idx,
            field_count: fields.len(),
        })
    }

    /// Mutably accesses a field value in an occupied cell.
    pub fn get_field_mut(
        &mut self,
        addr: HeapAddr,
        field_idx: usize,
    ) -> Result<&mut RuntimeValue, HeapError> {
        let slot = self
            .slots
            .get_mut(addr.0)
            .ok_or(HeapError::InvalidAddress(addr.0))?;
        match slot {
            CellSlot::Occupied { ctor, fields, .. } => {
                let field_count = fields.len();
                let ctor_name = ctor.clone();
                fields
                    .get_mut(field_idx)
                    .ok_or(HeapError::FieldOutOfBounds {
                        addr,
                        ctor: ctor_name,
                        field_idx,
                        field_count,
                    })
            }
            CellSlot::FreedReserved { .. } | CellSlot::Free { .. } => {
                Err(HeapError::UseAfterFree(addr))
            }
        }
    }

    /// Returns the current reference count of a live cell (0 if freed or out of bounds).
    #[inline]
    pub fn get_rc(&self, addr: HeapAddr) -> usize {
        match self.slots.get(addr.0) {
            Some(CellSlot::Occupied { rc, .. }) => *rc,
            _ => 0,
        }
    }

    /// Checked reference count retrieval.
    pub fn try_get_rc(&self, addr: HeapAddr) -> Result<usize, HeapError> {
        let slot = self
            .slots
            .get(addr.0)
            .ok_or(HeapError::InvalidAddress(addr.0))?;
        match slot {
            CellSlot::Occupied { rc, .. } => Ok(*rc),
            CellSlot::FreedReserved { .. } | CellSlot::Free { .. } => {
                Err(HeapError::UseAfterFree(addr))
            }
        }
    }

    /// Checks if a cell is uniquely owned (rc == 1).
    #[inline]
    pub fn is_unique(&self, addr: HeapAddr) -> bool {
        self.get_rc(addr) == 1
    }

    /// Checks if a slot is currently in the FreedReserved state awaiting reuse.
    #[inline]
    pub fn is_reserved(&self, addr: HeapAddr) -> bool {
        matches!(self.slots.get(addr.0), Some(CellSlot::FreedReserved { .. }))
    }

    /// Returns a copy of current memory telemetry.
    #[inline]
    pub fn telemetry(&self) -> MemoryTelemetry {
        self.telemetry
    }

    /// Resets all cumulative telemetry counters to zero while preserving live count.
    pub fn reset_telemetry(&mut self) {
        self.telemetry = MemoryTelemetry {
            heap_allocations: 0,
            in_place_reuses: 0,
            dup_count: 0,
            drop_count: 0,
            current_live_cells: self.telemetry.current_live_cells,
            peak_live_cells: self.telemetry.current_live_cells,
        };
    }

    /// Total slot capacity in storage.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.slots.capacity()
    }

    /// Total allocated slot count in storage (excluding NULL sentinel).
    #[inline]
    pub fn total_slots(&self) -> usize {
        self.slots.len().saturating_sub(1)
    }

    /// Asserts that no live or reserved cells, `Vec`s, or `Str`s remain in the heap.
    pub fn assert_no_leaks(&self) -> Result<(), HeapError> {
        if self.telemetry.current_live_cells > 0 {
            return Err(HeapError::MemoryLeak {
                live_cells: self.telemetry.current_live_cells,
            });
        }
        for slot in self.slots.iter().skip(1) {
            if matches!(
                slot,
                CellSlot::Occupied { .. } | CellSlot::FreedReserved { .. }
            ) {
                return Err(HeapError::MemoryLeak {
                    live_cells: self.telemetry.current_live_cells.max(1),
                });
            }
        }
        for slot in self.vec_slots.iter().skip(1) {
            if matches!(slot.state, VecSlotState::Occupied { .. }) {
                return Err(HeapError::MemoryLeak {
                    live_cells: self.telemetry.current_live_cells.max(1),
                });
            }
        }
        for slot in self.str_slots.iter().skip(1) {
            if matches!(slot.state, StrSlotState::Occupied { .. }) {
                return Err(HeapError::MemoryLeak {
                    live_cells: self.telemetry.current_live_cells.max(1),
                });
            }
        }
        Ok(())
    }

    // =========================================================================
    // AXIOM v7.0: Generation-Checked FBIP `Vec<T>` & RFC-3629 `Str` Operations
    // =========================================================================

    /// Allocates a new owned `Vec<T>` with initial `RC = 1` and logical capacity `initial_cap`.
    pub fn alloc_vec(
        &mut self,
        elem_type: impl Into<String>,
        initial_cap: usize,
    ) -> Result<VecHandle, HeapError> {
        if initial_cap > self.max_vec_capacity {
            return Err(HeapError::CapacityExceeded {
                kind: "Vec",
                requested: initial_cap,
                max_allowed: self.max_vec_capacity,
            });
        }
        let elem_type = elem_type.into();
        let handle = if let Some(free_idx) = self.vec_first_free {
            let slot = &mut self.vec_slots[free_idx as usize];
            match slot.state {
                VecSlotState::Free { next_free } => {
                    self.vec_first_free = next_free;
                }
                VecSlotState::Occupied { .. } => {
                    panic!("Corrupted vec free list in FbipHeap at index {free_idx}");
                }
            }
            let gen = slot.generation.max(1);
            slot.generation = gen;
            slot.state = VecSlotState::Occupied {
                rc: 1,
                elem_type,
                data: Vec::with_capacity(initial_cap),
                logical_cap: initial_cap,
            };
            VecHandle {
                index: free_idx,
                generation: gen,
            }
        } else {
            let idx = u32::try_from(self.vec_slots.len()).map_err(|_| {
                HeapError::CapacityExceeded {
                    kind: "Vec",
                    requested: self.vec_slots.len(),
                    max_allowed: u32::MAX as usize,
                }
            })?;
            let gen = 1u32;
            self.vec_slots.push(VecSlot {
                generation: gen,
                state: VecSlotState::Occupied {
                    rc: 1,
                    elem_type,
                    data: Vec::with_capacity(initial_cap),
                    logical_cap: initial_cap,
                },
            });
            VecHandle {
                index: idx,
                generation: gen,
            }
        };

        self.telemetry.heap_allocations += 1;
        self.telemetry.current_live_cells += 1;
        self.telemetry.peak_live_cells = self
            .telemetry
            .peak_live_cells
            .max(self.telemetry.current_live_cells);
        Ok(handle)
    }

    fn get_vec_slot(&self, handle: VecHandle) -> Result<&VecSlot, HeapError> {
        let idx = handle.index as usize;
        let slot = self
            .vec_slots
            .get(idx)
            .ok_or(HeapError::StaleVecHandle(handle))?;
        if idx == 0 || slot.generation != handle.generation {
            return Err(HeapError::StaleVecHandle(handle));
        }
        if !matches!(slot.state, VecSlotState::Occupied { .. }) {
            return Err(HeapError::StaleVecHandle(handle));
        }
        Ok(slot)
    }

    fn get_vec_slot_mut(&mut self, handle: VecHandle) -> Result<&mut VecSlot, HeapError> {
        let idx = handle.index as usize;
        let slot = self
            .vec_slots
            .get_mut(idx)
            .ok_or(HeapError::StaleVecHandle(handle))?;
        if idx == 0 || slot.generation != handle.generation {
            return Err(HeapError::StaleVecHandle(handle));
        }
        if !matches!(slot.state, VecSlotState::Occupied { .. }) {
            return Err(HeapError::StaleVecHandle(handle));
        }
        Ok(slot)
    }

    pub fn try_dup_vec(&mut self, handle: VecHandle) -> Result<(), HeapError> {
        let slot = self.get_vec_slot_mut(handle)?;
        if let VecSlotState::Occupied { rc, .. } = &mut slot.state {
            *rc += 1;
            self.telemetry.dup_count += 1;
            Ok(())
        } else {
            Err(HeapError::StaleVecHandle(handle))
        }
    }

    pub fn try_drop_vec(&mut self, handle: VecHandle) -> Result<(), HeapError> {
        let _ = self.get_vec_slot(handle)?;
        self.drain_drop_worklist(vec![DropItem::Vec(handle)])
    }

    pub fn vec_rc(&self, handle: VecHandle) -> Result<usize, HeapError> {
        match &self.get_vec_slot(handle)?.state {
            VecSlotState::Occupied { rc, .. } => Ok(*rc),
            VecSlotState::Free { .. } => Err(HeapError::StaleVecHandle(handle)),
        }
    }

    pub fn vec_len(&self, handle: VecHandle) -> Result<usize, HeapError> {
        match &self.get_vec_slot(handle)?.state {
            VecSlotState::Occupied { data, .. } => Ok(data.len()),
            VecSlotState::Free { .. } => Err(HeapError::StaleVecHandle(handle)),
        }
    }

    pub fn vec_cap(&self, handle: VecHandle) -> Result<usize, HeapError> {
        match &self.get_vec_slot(handle)?.state {
            VecSlotState::Occupied { logical_cap, .. } => Ok(*logical_cap),
            VecSlotState::Free { .. } => Err(HeapError::StaleVecHandle(handle)),
        }
    }

    pub fn try_vec_get(&self, handle: VecHandle, idx: usize) -> Result<RuntimeValue, HeapError> {
        match &self.get_vec_slot(handle)?.state {
            VecSlotState::Occupied { data, .. } => {
                data.get(idx)
                    .cloned()
                    .ok_or(HeapError::IndexOutOfBounds {
                        kind: "Vec",
                        index: idx,
                        len: data.len(),
                    })
            }
            VecSlotState::Free { .. } => Err(HeapError::StaleVecHandle(handle)),
        }
    }

    /// FBIP in-place `vec_push`: requires `RC == 1`.
    /// When `len < logical_cap`, appends in-place with `0` extra `heap_allocations` (`in_place_reuses += 1`).
    /// When `len == logical_cap`, grows geometrically (`2x`, min `4`, bounded by `max_vec_capacity`).
    pub fn try_vec_push(&mut self, handle: VecHandle, val: RuntimeValue) -> Result<usize, HeapError> {
        let max_cap = self.max_vec_capacity;
        let (new_len, grew) = {
            let slot = self.get_vec_slot_mut(handle)?;
            match &mut slot.state {
                VecSlotState::Occupied {
                    rc,
                    data,
                    logical_cap,
                    ..
                } => {
                    if *rc != 1 {
                        return Err(HeapError::SharedMutation {
                            handle_kind: "Vec",
                            index: handle.index,
                            rc: *rc,
                        });
                    }
                    let grew = if data.len() < *logical_cap {
                        false
                    } else {
                        let requested = data.len().saturating_add(1);
                        if requested > max_cap {
                            return Err(HeapError::CapacityExceeded {
                                kind: "Vec",
                                requested,
                                max_allowed: max_cap,
                            });
                        }
                        let next_cap = if *logical_cap == 0 {
                            4.min(max_cap)
                        } else {
                            logical_cap.saturating_mul(2).min(max_cap)
                        };
                        if next_cap < requested {
                            return Err(HeapError::CapacityExceeded {
                                kind: "Vec",
                                requested,
                                max_allowed: max_cap,
                            });
                        }
                        data.reserve(next_cap.saturating_sub(data.len()));
                        *logical_cap = next_cap;
                        true
                    };
                    data.push(val);
                    (data.len(), grew)
                }
                VecSlotState::Free { .. } => return Err(HeapError::StaleVecHandle(handle)),
            }
        };
        if grew {
            self.telemetry.heap_allocations += 1;
        } else {
            self.telemetry.in_place_reuses += 1;
        }
        Ok(new_len)
    }

    /// Copy-on-write `vec_push`: reuses in-place when `RC == 1`, or clones into a fresh `VecHandle`
    /// (decrementing the shared handle's RC and duplicating child references) when `RC > 1`.
    pub fn try_vec_push_cow(
        &mut self,
        handle: VecHandle,
        val: RuntimeValue,
    ) -> Result<(VecHandle, usize), HeapError> {
        let rc = self.vec_rc(handle)?;
        if rc == 1 {
            let len = self.try_vec_push(handle, val)?;
            return Ok((handle, len));
        }
        let (elem_type, mut cloned_data, old_cap) = match &self.get_vec_slot(handle)?.state {
            VecSlotState::Occupied {
                elem_type,
                data,
                logical_cap,
                ..
            } => (elem_type.clone(), data.clone(), *logical_cap),
            VecSlotState::Free { .. } => return Err(HeapError::StaleVecHandle(handle)),
        };
        let requested = cloned_data.len().saturating_add(1);
        if requested > self.max_vec_capacity {
            return Err(HeapError::CapacityExceeded {
                kind: "Vec",
                requested,
                max_allowed: self.max_vec_capacity,
            });
        }
        for elem in &cloned_data {
            self.dup_value_children(elem)?;
        }
        let new_cap = old_cap.max(requested).min(self.max_vec_capacity);
        let new_handle = self.alloc_vec(elem_type, new_cap)?;
        cloned_data.push(val);
        let new_len = cloned_data.len();
        if let VecSlotState::Occupied { data, .. } = &mut self.get_vec_slot_mut(new_handle)?.state {
            *data = cloned_data;
        }
        self.try_drop_vec(handle)?;
        Ok((new_handle, new_len))
    }

    pub fn try_vec_pop(&mut self, handle: VecHandle) -> Result<Option<RuntimeValue>, HeapError> {
        let popped = {
            let slot = self.get_vec_slot_mut(handle)?;
            match &mut slot.state {
                VecSlotState::Occupied { rc, data, .. } => {
                    if *rc != 1 {
                        return Err(HeapError::SharedMutation {
                            handle_kind: "Vec",
                            index: handle.index,
                            rc: *rc,
                        });
                    }
                    data.pop()
                }
                VecSlotState::Free { .. } => return Err(HeapError::StaleVecHandle(handle)),
            }
        };
        if popped.is_some() {
            self.telemetry.in_place_reuses += 1;
        }
        Ok(popped)
    }

    pub fn try_vec_set(
        &mut self,
        handle: VecHandle,
        idx: usize,
        val: RuntimeValue,
    ) -> Result<usize, HeapError> {
        let (len, old_val) = {
            let slot = self.get_vec_slot_mut(handle)?;
            match &mut slot.state {
                VecSlotState::Occupied { rc, data, .. } => {
                    if *rc != 1 {
                        return Err(HeapError::SharedMutation {
                            handle_kind: "Vec",
                            index: handle.index,
                            rc: *rc,
                        });
                    }
                    let len = data.len();
                    if idx >= len {
                        return Err(HeapError::IndexOutOfBounds {
                            kind: "Vec",
                            index: idx,
                            len,
                        });
                    }
                    let old = std::mem::replace(&mut data[idx], val);
                    (len, old)
                }
                VecSlotState::Free { .. } => return Err(HeapError::StaleVecHandle(handle)),
            }
        };
        self.telemetry.in_place_reuses += 1;
        let mut children = Vec::new();
        Self::push_value_children(&old_val, &mut children);
        if !children.is_empty() {
            self.drain_drop_worklist(children)?;
        }
        Ok(len)
    }

    pub fn try_vec_clear(&mut self, handle: VecHandle) -> Result<usize, HeapError> {
        let mut children = Vec::new();
        {
            let slot = self.get_vec_slot_mut(handle)?;
            match &mut slot.state {
                VecSlotState::Occupied { rc, data, .. } => {
                    if *rc != 1 {
                        return Err(HeapError::SharedMutation {
                            handle_kind: "Vec",
                            index: handle.index,
                            rc: *rc,
                        });
                    }
                    for elem in data.drain(..) {
                        Self::push_value_children(&elem, &mut children);
                    }
                }
                VecSlotState::Free { .. } => return Err(HeapError::StaleVecHandle(handle)),
            }
        };
        self.telemetry.in_place_reuses += 1;
        if !children.is_empty() {
            self.drain_drop_worklist(children)?;
        }
        Ok(0)
    }

    pub fn try_vec_reserve(&mut self, handle: VecHandle, extra: usize) -> Result<usize, HeapError> {
        let max_cap = self.max_vec_capacity;
        let (new_cap, grew) = {
            let slot = self.get_vec_slot_mut(handle)?;
            match &mut slot.state {
                VecSlotState::Occupied {
                    rc,
                    data,
                    logical_cap,
                    ..
                } => {
                    if *rc != 1 {
                        return Err(HeapError::SharedMutation {
                            handle_kind: "Vec",
                            index: handle.index,
                            rc: *rc,
                        });
                    }
                    let needed =
                        data.len()
                            .checked_add(extra)
                            .ok_or(HeapError::CapacityExceeded {
                                kind: "Vec",
                                requested: usize::MAX,
                                max_allowed: max_cap,
                            })?;
                    if needed > max_cap {
                        return Err(HeapError::CapacityExceeded {
                            kind: "Vec",
                            requested: needed,
                            max_allowed: max_cap,
                        });
                    }
                    if needed <= *logical_cap {
                        (*logical_cap, false)
                    } else {
                        let mut next_cap = (*logical_cap).max(4).min(max_cap);
                        while next_cap < needed {
                            let doubled = next_cap.saturating_mul(2).min(max_cap);
                            if doubled == next_cap {
                                next_cap = needed;
                                break;
                            }
                            next_cap = doubled;
                        }
                        data.reserve(next_cap.saturating_sub(data.len()));
                        *logical_cap = next_cap;
                        (next_cap, true)
                    }
                }
                VecSlotState::Free { .. } => return Err(HeapError::StaleVecHandle(handle)),
            }
        };
        if grew {
            self.telemetry.heap_allocations += 1;
        } else {
            self.telemetry.in_place_reuses += 1;
        }
        Ok(new_cap)
    }

    pub fn try_vec_as_slice(&self, handle: VecHandle) -> Result<Vec<RuntimeValue>, HeapError> {
        match &self.get_vec_slot(handle)?.state {
            VecSlotState::Occupied { data, .. } => Ok(data.clone()),
            VecSlotState::Free { .. } => Err(HeapError::StaleVecHandle(handle)),
        }
    }

    // --- Owned RFC-3629 UTF-8 `Str` operations ---

    pub fn alloc_str(&mut self, text: &str) -> Result<StrHandle, HeapError> {
        self.alloc_str_with_capacity(text, text.len())
    }

    pub fn alloc_str_with_capacity(
        &mut self,
        text: &str,
        initial_cap: usize,
    ) -> Result<StrHandle, HeapError> {
        let cap = initial_cap.max(text.len());
        if cap > self.max_str_bytes {
            return Err(HeapError::CapacityExceeded {
                kind: "Str",
                requested: cap,
                max_allowed: self.max_str_bytes,
            });
        }
        let mut bytes = Vec::with_capacity(cap);
        bytes.extend_from_slice(text.as_bytes());

        let handle = if let Some(free_idx) = self.str_first_free {
            let slot = &mut self.str_slots[free_idx as usize];
            match slot.state {
                StrSlotState::Free { next_free } => {
                    self.str_first_free = next_free;
                }
                StrSlotState::Occupied { .. } => {
                    panic!("Corrupted str free list in FbipHeap at index {free_idx}");
                }
            }
            let gen = slot.generation.max(1);
            slot.generation = gen;
            slot.state = StrSlotState::Occupied {
                rc: 1,
                bytes,
                logical_cap: cap,
            };
            StrHandle {
                index: free_idx,
                generation: gen,
            }
        } else {
            let idx = u32::try_from(self.str_slots.len()).map_err(|_| {
                HeapError::CapacityExceeded {
                    kind: "Str",
                    requested: self.str_slots.len(),
                    max_allowed: u32::MAX as usize,
                }
            })?;
            let gen = 1u32;
            self.str_slots.push(StrSlot {
                generation: gen,
                state: StrSlotState::Occupied {
                    rc: 1,
                    bytes,
                    logical_cap: cap,
                },
            });
            StrHandle {
                index: idx,
                generation: gen,
            }
        };

        self.telemetry.heap_allocations += 1;
        self.telemetry.current_live_cells += 1;
        self.telemetry.peak_live_cells = self
            .telemetry
            .peak_live_cells
            .max(self.telemetry.current_live_cells);
        Ok(handle)
    }

    pub fn try_alloc_str_from_utf8(
        &mut self,
        bytes: &[u8],
    ) -> Result<Result<StrHandle, usize>, HeapError> {
        if bytes.len() > self.max_str_bytes {
            return Err(HeapError::CapacityExceeded {
                kind: "Str",
                requested: bytes.len(),
                max_allowed: self.max_str_bytes,
            });
        }
        match validate_utf8_rfc3629(bytes) {
            Ok(valid) => Ok(Ok(self.alloc_str(valid)?)),
            Err(offset) => Ok(Err(offset)),
        }
    }

    fn get_str_slot(&self, handle: StrHandle) -> Result<&StrSlot, HeapError> {
        let idx = handle.index as usize;
        let slot = self
            .str_slots
            .get(idx)
            .ok_or(HeapError::StaleStrHandle(handle))?;
        if idx == 0 || slot.generation != handle.generation {
            return Err(HeapError::StaleStrHandle(handle));
        }
        if !matches!(slot.state, StrSlotState::Occupied { .. }) {
            return Err(HeapError::StaleStrHandle(handle));
        }
        Ok(slot)
    }

    fn get_str_slot_mut(&mut self, handle: StrHandle) -> Result<&mut StrSlot, HeapError> {
        let idx = handle.index as usize;
        let slot = self
            .str_slots
            .get_mut(idx)
            .ok_or(HeapError::StaleStrHandle(handle))?;
        if idx == 0 || slot.generation != handle.generation {
            return Err(HeapError::StaleStrHandle(handle));
        }
        if !matches!(slot.state, StrSlotState::Occupied { .. }) {
            return Err(HeapError::StaleStrHandle(handle));
        }
        Ok(slot)
    }

    pub fn try_dup_str(&mut self, handle: StrHandle) -> Result<(), HeapError> {
        let slot = self.get_str_slot_mut(handle)?;
        if let StrSlotState::Occupied { rc, .. } = &mut slot.state {
            *rc += 1;
            self.telemetry.dup_count += 1;
            Ok(())
        } else {
            Err(HeapError::StaleStrHandle(handle))
        }
    }

    pub fn try_drop_str(&mut self, handle: StrHandle) -> Result<(), HeapError> {
        let _ = self.get_str_slot(handle)?;
        self.drain_drop_worklist(vec![DropItem::Str(handle)])
    }

    pub fn str_rc(&self, handle: StrHandle) -> Result<usize, HeapError> {
        match &self.get_str_slot(handle)?.state {
            StrSlotState::Occupied { rc, .. } => Ok(*rc),
            StrSlotState::Free { .. } => Err(HeapError::StaleStrHandle(handle)),
        }
    }

    pub fn str_len(&self, handle: StrHandle) -> Result<usize, HeapError> {
        match &self.get_str_slot(handle)?.state {
            StrSlotState::Occupied { bytes, .. } => Ok(bytes.len()),
            StrSlotState::Free { .. } => Err(HeapError::StaleStrHandle(handle)),
        }
    }

    pub fn str_cap(&self, handle: StrHandle) -> Result<usize, HeapError> {
        match &self.get_str_slot(handle)?.state {
            StrSlotState::Occupied { logical_cap, .. } => Ok(*logical_cap),
            StrSlotState::Free { .. } => Err(HeapError::StaleStrHandle(handle)),
        }
    }

    pub fn try_str_bytes(&self, handle: StrHandle) -> Result<&[u8], HeapError> {
        match &self.get_str_slot(handle)?.state {
            StrSlotState::Occupied { bytes, .. } => Ok(bytes.as_slice()),
            StrSlotState::Free { .. } => Err(HeapError::StaleStrHandle(handle)),
        }
    }

    pub fn try_str_as_str(&self, handle: StrHandle) -> Result<&str, HeapError> {
        let bytes = self.try_str_bytes(handle)?;
        std::str::from_utf8(bytes).map_err(|e| HeapError::InvalidUtf8Boundary {
            index: e.valid_up_to(),
            len: bytes.len(),
        })
    }

    pub fn try_str_byte_at(&self, handle: StrHandle, idx: usize) -> Result<u8, HeapError> {
        let bytes = self.try_str_bytes(handle)?;
        bytes
            .get(idx)
            .copied()
            .ok_or(HeapError::IndexOutOfBounds {
                kind: "Str",
                index: idx,
                len: bytes.len(),
            })
    }

    pub fn try_str_eq(&self, a: StrHandle, b: StrHandle) -> Result<bool, HeapError> {
        let ba = self.try_str_bytes(a)?;
        let bb = self.try_str_bytes(b)?;
        Ok(ba == bb)
    }

    /// FBIP `str_concat(a: Str, b: &Str) -> Str`:
    /// - When `RC(a) == 1` and `len(a) + len(b) <= cap(a)`: appends in-place with `0` extra allocs (`in_place_reuses += 1`).
    /// - When `RC(a) == 1` and capacity overflows: grows `a`'s buffer geometrically (`2x`) in-place (`heap_allocations += 1`).
    /// - When `RC(a) > 1`: copy-on-write fallback decrements `a.rc` and returns a fresh `StrHandle`, leaving `a` untouched.
    pub fn try_str_concat(&mut self, a: StrHandle, b: StrHandle) -> Result<StrHandle, HeapError> {
        let b_bytes = self.try_str_bytes(b)?.to_vec();
        self.try_str_concat_str(a, std::str::from_utf8(&b_bytes).map_err(|e| {
            HeapError::InvalidUtf8Boundary {
                index: e.valid_up_to(),
                len: b_bytes.len(),
            }
        })?)
    }

    /// FBIP `str_concat` appending a validated `&str` slice into an owned `StrHandle`.
    pub fn try_str_concat_str(&mut self, a: StrHandle, b: &str) -> Result<StrHandle, HeapError> {
        let b_bytes = b.as_bytes();
        let max_bytes = self.max_str_bytes;

        let (a_rc, a_len, a_cap) = match &self.get_str_slot(a)?.state {
            StrSlotState::Occupied {
                rc,
                bytes,
                logical_cap,
            } => (*rc, bytes.len(), *logical_cap),
            StrSlotState::Free { .. } => return Err(HeapError::StaleStrHandle(a)),
        };

        let total_len = a_len
            .checked_add(b_bytes.len())
            .ok_or(HeapError::CapacityExceeded {
                kind: "Str",
                requested: usize::MAX,
                max_allowed: max_bytes,
            })?;
        if total_len > max_bytes {
            return Err(HeapError::CapacityExceeded {
                kind: "Str",
                requested: total_len,
                max_allowed: max_bytes,
            });
        }

        if a_rc == 1 {
            let grew = total_len > a_cap;
            let slot = self.get_str_slot_mut(a)?;
            if let StrSlotState::Occupied {
                bytes, logical_cap, ..
            } = &mut slot.state
            {
                if grew {
                    let next_cap = logical_cap
                        .saturating_mul(2)
                        .max(total_len)
                        .min(max_bytes);
                    bytes.reserve(next_cap.saturating_sub(bytes.len()));
                    *logical_cap = next_cap;
                }
                bytes.extend_from_slice(b_bytes);
            }
            if grew {
                self.telemetry.heap_allocations += 1;
            } else {
                self.telemetry.in_place_reuses += 1;
            }
            Ok(a)
        } else {
            // COW fallback: consume one ref on `a` and allocate a fresh combined `Str`
            let mut combined = self.try_str_bytes(a)?.to_vec();
            combined.extend_from_slice(b_bytes);
            let combined_str = std::str::from_utf8(&combined).map_err(|e| {
                HeapError::InvalidUtf8Boundary {
                    index: e.valid_up_to(),
                    len: combined.len(),
                }
            })?;
            let new_handle = self.alloc_str(combined_str)?;
            self.try_drop_str(a)?;
            Ok(new_handle)
        }
    }

    pub fn try_str_slice(
        &mut self,
        handle: StrHandle,
        start: usize,
        end: usize,
    ) -> Result<StrHandle, HeapError> {
        let slice_owned = {
            let text = self.try_str_as_str(handle)?;
            let len = text.len();
            if start > end || end > len {
                return Err(HeapError::IndexOutOfBounds {
                    kind: "Str",
                    index: if start > end { start } else { end },
                    len,
                });
            }
            if !text.is_char_boundary(start) {
                return Err(HeapError::InvalidUtf8Boundary { index: start, len });
            }
            if !text.is_char_boundary(end) {
                return Err(HeapError::InvalidUtf8Boundary { index: end, len });
            }
            text[start..end].to_string()
        };
        self.alloc_str(&slice_owned)
    }

    pub fn try_str_find(
        &self,
        haystack: StrHandle,
        needle: StrHandle,
    ) -> Result<Option<usize>, HeapError> {
        let h = self.try_str_as_str(haystack)?;
        let n = self.try_str_as_str(needle)?;
        Ok(h.find(n))
    }

    pub fn try_str_starts_with(
        &self,
        handle: StrHandle,
        prefix: StrHandle,
    ) -> Result<bool, HeapError> {
        let s = self.try_str_bytes(handle)?;
        let p = self.try_str_bytes(prefix)?;
        Ok(s.starts_with(p))
    }

    pub fn try_str_parse_u64(&self, handle: StrHandle) -> Result<Result<u64, u64>, HeapError> {
        let s = self.try_str_as_str(handle)?;
        Ok(parse_strict_u64_str(s))
    }

    pub fn alloc_str_from_u64(&mut self, n: u64) -> Result<StrHandle, HeapError> {
        let formatted = n.to_string();
        self.alloc_str(&formatted)
    }

    /// Reclaims any abandoned FreedReserved slots into the general free list.
    pub fn reclaim_abandoned_reserved(&mut self) -> usize {
        let mut count = 0;
        for i in 1..self.slots.len() {
            if matches!(self.slots[i], CellSlot::FreedReserved { .. }) {
                self.slots[i] = CellSlot::Free {
                    next_free: self.first_free,
                };
                self.first_free = Some(i);
                count += 1;
            }
        }
        count
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_exact_perceus_rules_dup_drop() {
        let mut heap = FbipHeap::new();
        let node = heap.alloc_ctor("Node", vec![RuntimeValue::I64(10)]);
        assert_eq!(heap.get_rc(node), 1);
        assert_eq!(heap.telemetry().heap_allocations, 1);
        assert_eq!(heap.telemetry().current_live_cells, 1);

        // E-Dup
        heap.dup(node);
        assert_eq!(heap.get_rc(node), 2);
        assert_eq!(heap.telemetry().dup_count, 1);

        // E-Drop-Dec
        heap.drop(node);
        assert_eq!(heap.get_rc(node), 1);
        assert_eq!(heap.telemetry().drop_count, 1);

        // E-Drop-Free
        heap.drop(node);
        assert_eq!(heap.get_rc(node), 0);
        assert_eq!(heap.telemetry().drop_count, 2);
        assert_eq!(heap.telemetry().current_live_cells, 0);

        // Accessing dropped node fails
        assert_eq!(heap.try_dup(node), Err(HeapError::UseAfterFree(node)));
        assert!(heap.assert_no_leaks().is_ok());
    }

    #[test]
    fn test_in_place_reuse_identity() {
        let mut heap = FbipHeap::new();
        let x = heap.alloc_ctor("Pair", vec![RuntimeValue::I64(1), RuntimeValue::I64(2)]);
        assert_eq!(heap.telemetry().heap_allocations, 1);

        // E-Drop-Reuse on unique cell (RC == 1)
        let token = heap.drop_reuse(x);
        assert_eq!(token, Some(ReuseToken(x)));
        assert!(heap.is_reserved(x));

        // E-Reuse-Alloc
        let y = heap.reuse(
            token,
            "Pair",
            vec![RuntimeValue::I64(3), RuntimeValue::I64(4)],
        );
        // Address identity: Addr(res) == Addr(x)
        assert_eq!(x, y);
        // Zero OS/heap allocations: telemetry.heap_allocations is STILL 1
        assert_eq!(heap.telemetry().heap_allocations, 1);
        assert_eq!(heap.telemetry().in_place_reuses, 1);

        // Verify data in place
        let (ctor, fields) = heap.get_occupied(y).unwrap();
        assert_eq!(ctor, "Pair");
        assert_eq!(fields[0], RuntimeValue::I64(3));
        assert_eq!(fields[1], RuntimeValue::I64(4));
    }

    #[test]
    fn test_copy_on_write_fallback_on_shared_cell() {
        let mut heap = FbipHeap::new();
        let a = heap.alloc_ctor("Pair", vec![RuntimeValue::I64(1), RuntimeValue::I64(2)]);
        heap.dup(a); // Shared cell: RC = 2
        assert_eq!(heap.get_rc(a), 2);

        // drop_reuse on shared cell decrements RC and returns None
        let token = heap.drop_reuse(a);
        assert_eq!(token, None);
        assert_eq!(heap.get_rc(a), 1);

        // reuse with None falls back to alloc_ctor
        let b = heap.reuse(
            token,
            "Pair",
            vec![RuntimeValue::I64(5), RuntimeValue::I64(6)],
        );
        assert_ne!(a, b);
        assert_eq!(heap.telemetry().heap_allocations, 2);
        assert_eq!(heap.telemetry().in_place_reuses, 0);

        // Original cell a remains untouched
        let (ctor_a, fields_a) = heap.get_occupied(a).unwrap();
        assert_eq!(ctor_a, "Pair");
        assert_eq!(fields_a[0], RuntimeValue::I64(1));
        assert_eq!(fields_a[1], RuntimeValue::I64(2));
    }

    #[test]
    fn test_iterative_deep_list_reclamation() {
        let mut heap = FbipHeap::new();
        let count = 50_000;
        let mut head = HeapAddr::NULL;

        for i in 0..count {
            head = heap.alloc_ctor(
                "Cons",
                vec![RuntimeValue::I64(i), RuntimeValue::HeapPtr(head)],
            );
        }
        assert_eq!(heap.telemetry().current_live_cells, count as usize);

        // Iterative drop without stack overflow
        heap.drop(head);
        assert_eq!(heap.telemetry().current_live_cells, 0);
        assert!(heap.assert_no_leaks().is_ok());
    }

    #[test]
    fn test_double_reuse_and_layout_mismatch() {
        let mut heap = FbipHeap::new();
        let a = heap.alloc_ctor("Pair", vec![RuntimeValue::I64(1), RuntimeValue::I64(2)]);
        let token = heap.try_drop_reuse(a).unwrap();

        // Layout mismatch: 3 fields instead of 2
        let err_layout = heap.try_reuse(
            token,
            "Pair",
            vec![
                RuntimeValue::I64(1),
                RuntimeValue::I64(2),
                RuntimeValue::I64(3),
            ],
        );
        assert!(matches!(err_layout, Err(HeapError::LayoutMismatch { .. })));

        // Valid reuse
        let res = heap
            .try_reuse(
                token,
                "Pair",
                vec![RuntimeValue::I64(10), RuntimeValue::I64(20)],
            )
            .unwrap();
        assert_eq!(res, a);

        // Double reuse on already-consumed token fails
        let err_double = heap.try_reuse(
            token,
            "Pair",
            vec![RuntimeValue::I64(30), RuntimeValue::I64(40)],
        );
        assert!(matches!(err_double, Err(HeapError::DoubleReuse(_))));
    }

    #[test]
    fn test_reclaim_abandoned_reserved() {
        let mut heap = FbipHeap::new();
        let a = heap.alloc_ctor("Pair", vec![RuntimeValue::I64(1), RuntimeValue::I64(2)]);
        let _ = heap.drop_reuse(a);
        assert!(heap.is_reserved(a));

        let reclaimed = heap.reclaim_abandoned_reserved();
        assert_eq!(reclaimed, 1);
        assert!(!heap.is_reserved(a));
        assert!(heap.assert_no_leaks().is_ok());
    }
}

