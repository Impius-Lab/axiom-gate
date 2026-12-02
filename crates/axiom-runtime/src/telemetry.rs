#![forbid(unsafe_code)]

use serde::{Deserialize, Serialize};

/// High-resolution memory telemetry metrics recorded during runtime execution.
#[derive(Debug, Default, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct MemoryTelemetry {
    /// Total count of fresh allocations (minting new slots or recycling from free list).
    pub heap_allocations: usize,
    /// Total count of zero-allocation in-place constructor reuses (E-Reuse-Alloc).
    pub in_place_reuses: usize,
    /// Total count of reference duplicate operations (E-Dup).
    pub dup_count: usize,
    /// Total count of reference decrement / drop operations (E-Drop-Dec + E-Drop-Free).
    pub drop_count: usize,
    /// Current number of live occupied cells in the heap.
    pub current_live_cells: usize,
    /// Peak number of live occupied cells at any point in execution.
    pub peak_live_cells: usize,
}

impl MemoryTelemetry {
    pub fn new() -> Self {
        Self::default()
    }

    /// Computes telemetry delta between this snapshot and an earlier snapshot.
    pub fn delta(&self, earlier: &MemoryTelemetry) -> MemoryTelemetry {
        MemoryTelemetry {
            heap_allocations: self.heap_allocations.saturating_sub(earlier.heap_allocations),
            in_place_reuses: self.in_place_reuses.saturating_sub(earlier.in_place_reuses),
            dup_count: self.dup_count.saturating_sub(earlier.dup_count),
            drop_count: self.drop_count.saturating_sub(earlier.drop_count),
            current_live_cells: self.current_live_cells,
            peak_live_cells: self.peak_live_cells.max(earlier.peak_live_cells),
        }
    }

    /// Alias for `delta` to support diff semantics.
    pub fn diff(&self, earlier: &MemoryTelemetry) -> MemoryTelemetry {
        self.delta(earlier)
    }

    /// Returns true if all allocated cells have been completely reclaimed.
    pub fn is_leak_free(&self) -> bool {
        self.current_live_cells == 0
    }
}
