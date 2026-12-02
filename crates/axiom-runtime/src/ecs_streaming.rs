#![forbid(unsafe_code)]

//! AXIOM v3.0 Pillar 2: Zero-Stutter Per-Chunk Scoped Linear Region Open-World ECS Streamer.
//!
//! Eliminates open-world traversal frame-time spikes and dangling cross-chunk entity references
//! without tracing garbage collection or raw pointers:
//! 1. Fixed-capacity pool of cache-contiguous Structure-of-Arrays (`ChunkSlot`) sectors paired
//!    with dedicated `LinearRegion` bump-pointer arenas for variable-size chunk and entity blobs.
//! 2. `O(1)` bulk sector unload and recycle (`region.reset()`, high-watermark reset, epoch bump)
//!    performing zero OS heap allocations or `Vec` capacity growth across multi-hour streaming.
//! 3. Double-generational `ChunkEntityHandle` (`chunk_epoch` + `entity_generation`) trapping
//!    any stale cross-chunk reference with deterministic `EcsStreamError::StaleChunkEpoch` or
//!    `EcsStreamError::StaleEntityGeneration` verdicts.

use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

use serde::{Deserialize, Serialize};

use crate::region::{ArenaSlice, LinearRegion, OomError, StaleHandleError};

/// Errors emitted by the deterministic open-world ECS streamer.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum EcsStreamError {
    #[error("Invalid streamer configuration: {0}")]
    InvalidConfig(&'static str),

    #[error("Non-finite floating-point state rejected in {0}")]
    NonFiniteState(&'static str),

    #[error("Chunk {0:?} is not currently resident in the streaming window")]
    ChunkNotResident(ChunkCoord),

    #[error(
        "Stale chunk epoch for {chunk:?}: handle epoch {handle_epoch} != current epoch {current_epoch}"
    )]
    StaleChunkEpoch {
        chunk: ChunkCoord,
        handle_epoch: u32,
        current_epoch: u32,
    },

    #[error(
        "Stale entity generation in {chunk:?} (pool_slot {pool_slot}): handle generation {handle_generation} != current generation {current_generation}"
    )]
    StaleEntityGeneration {
        chunk: ChunkCoord,
        pool_slot: u32,
        handle_generation: u32,
        current_generation: u32,
    },

    #[error("Invalid entity pool_slot {pool_slot} for chunk {chunk:?}")]
    InvalidEntitySlot { chunk: ChunkCoord, pool_slot: u32 },

    #[error(
        "Chunk pool exhausted while binding {requested_chunk:?} (max_resident_chunks = {max_resident_chunks})"
    )]
    ChunkPoolExhausted {
        requested_chunk: ChunkCoord,
        max_resident_chunks: usize,
    },

    #[error(
        "Entity capacity exceeded in chunk {chunk:?} (max_entities_per_chunk = {max_entities_per_chunk})"
    )]
    ChunkEntityCapacityExceeded {
        chunk: ChunkCoord,
        max_entities_per_chunk: usize,
    },

    #[error("LinearRegion out of memory in chunk {chunk:?}: {source}")]
    RegionOutOfMemory {
        chunk: ChunkCoord,
        #[source]
        source: OomError,
    },

    #[error("Stale LinearRegion slice in chunk {chunk:?}: {source}")]
    StaleRegionHandle {
        chunk: ChunkCoord,
        #[source]
        source: StaleHandleError,
    },
}

/// 2D spatial sector coordinate on the `(X, Z)` ground plane.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub struct ChunkCoord {
    pub x: i32,
    pub z: i32,
}

impl ChunkCoord {
    #[inline]
    pub const fn new(x: i32, z: i32) -> Self {
        Self { x, z }
    }

    /// Maps a continuous `(x, z)` world position in meters into its owning half-open sector
    /// `[cx * chunk_size, (cx + 1) * chunk_size) x [cz * chunk_size, (cz + 1) * chunk_size)`.
    #[inline]
    pub fn from_world_pos(x: f32, z: f32, chunk_size: f32) -> Self {
        if !x.is_finite() || !z.is_finite() || !chunk_size.is_finite() || chunk_size <= 0.0 {
            return Self { x: 0, z: 0 };
        }
        let cx = ((x as f64) / (chunk_size as f64)).floor();
        let cz = ((z as f64) / (chunk_size as f64)).floor();
        Self {
            x: cx.clamp(i32::MIN as f64, i32::MAX as f64) as i32,
            z: cz.clamp(i32::MIN as f64, i32::MAX as f64) as i32,
        }
    }

    /// Fallible world-position conversion rejecting non-finite coordinates or non-positive sector sizes.
    #[inline]
    pub fn try_from_world_pos(x: f32, z: f32, chunk_size: f32) -> Result<Self, EcsStreamError> {
        if !chunk_size.is_finite() || chunk_size <= 0.0 {
            return Err(EcsStreamError::InvalidConfig(
                "chunk_size_meters must be finite and positive",
            ));
        }
        if !x.is_finite() || !z.is_finite() {
            return Err(EcsStreamError::NonFiniteState("world position (x, z)"));
        }
        Ok(Self::from_world_pos(x, z, chunk_size))
    }

    /// Exact overflow-safe `L_inf` (Chebyshev) grid distance in chunk units.
    #[inline]
    pub fn chebyshev_dist(self, other: Self) -> u32 {
        let dx = (self.x as i64 - other.x as i64).unsigned_abs();
        let dz = (self.z as i64 - other.z as i64).unsigned_abs();
        dx.max(dz).min(u32::MAX as u64) as u32
    }

    /// Squared Euclidean distance in chunk grid units.
    #[inline]
    pub fn euclidean_dist_chunks_sq(self, other: Self) -> f64 {
        let dx = (self.x as f64) - (other.x as f64);
        let dz = (self.z as f64) - (other.z as f64);
        dx * dx + dz * dz
    }

    /// Euclidean distance between chunk centers in chunk grid units.
    #[inline]
    pub fn euclidean_dist_chunks(self, other: Self) -> f32 {
        self.euclidean_dist_chunks_sq(other).sqrt() as f32
    }

    /// Euclidean distance between chunk centers in world meters.
    #[inline]
    pub fn euclidean_dist_meters(self, other: Self, chunk_size: f32) -> f32 {
        (self.euclidean_dist_chunks_sq(other).sqrt() * (chunk_size as f64)) as f32
    }

    /// Minimum `(x, z)` world corner of this sector in meters.
    #[inline]
    pub fn world_min(self, chunk_size: f32) -> (f32, f32) {
        (
            (self.x as f64 * chunk_size as f64) as f32,
            (self.z as f64 * chunk_size as f64) as f32,
        )
    }

    /// Maximum `(x, z)` world corner of this sector in meters.
    #[inline]
    pub fn world_max(self, chunk_size: f32) -> (f32, f32) {
        (
            ((self.x as i64 + 1) as f64 * chunk_size as f64) as f32,
            ((self.z as i64 + 1) as f64 * chunk_size as f64) as f32,
        )
    }

    /// Center `(x, z)` of this sector in world meters.
    #[inline]
    pub fn world_center(self, chunk_size: f32) -> (f32, f32) {
        (
            ((self.x as f64 + 0.5) * chunk_size as f64) as f32,
            ((self.z as f64 + 0.5) * chunk_size as f64) as f32,
        )
    }

    /// Shortest squared distance from world point `(px, pz)` to this chunk's AABB.
    #[inline]
    pub fn dist_sq_to_point(self, px: f32, pz: f32, chunk_size: f32) -> f32 {
        let (min_x, min_z) = self.world_min(chunk_size);
        let (max_x, max_z) = self.world_max(chunk_size);
        let clamped_x = px.clamp(min_x, max_x);
        let clamped_z = pz.clamp(min_z, max_z);
        let dx = px - clamped_x;
        let dz = pz - clamped_z;
        dx * dx + dz * dz
    }
}

/// 2D ground-plane view frustum (bounded circular cone) for sector visibility culling.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct Frustum2D {
    pub origin_x: f32,
    pub origin_z: f32,
    pub dir_x: f32,
    pub dir_z: f32,
    pub cos_half_fov: f32,
    pub max_dist: f32,
}

impl Frustum2D {
    #[inline]
    pub const fn new(
        origin_x: f32,
        origin_z: f32,
        dir_x: f32,
        dir_z: f32,
        cos_half_fov: f32,
        max_dist: f32,
    ) -> Self {
        Self {
            origin_x,
            origin_z,
            dir_x,
            dir_z,
            cos_half_fov,
            max_dist,
        }
    }

    /// Conservative-exact 2D cone-vs-AABB visibility test for `chunk` of side length `chunk_size`.
    ///
    /// Returns `true` iff the chunk AABB intersects the bounded 2D viewing sector.
    pub fn is_chunk_visible(&self, chunk: ChunkCoord, chunk_size: f32) -> bool {
        if !self.origin_x.is_finite()
            || !self.origin_z.is_finite()
            || !self.dir_x.is_finite()
            || !self.dir_z.is_finite()
            || !self.cos_half_fov.is_finite()
            || !self.max_dist.is_finite()
            || !chunk_size.is_finite()
            || chunk_size <= 0.0
            || self.max_dist < 0.0
        {
            return false;
        }

        let dir_norm_sq = self.dir_x * self.dir_x + self.dir_z * self.dir_z;
        if dir_norm_sq <= 1e-12 {
            return false;
        }
        let inv_len = 1.0 / dir_norm_sq.sqrt();
        let nx = self.dir_x * inv_len;
        let nz = self.dir_z * inv_len;

        // 1. Range gate against the closest point on the chunk AABB.
        let dist_sq_aabb = chunk.dist_sq_to_point(self.origin_x, self.origin_z, chunk_size);
        if dist_sq_aabb > self.max_dist * self.max_dist {
            return false;
        }

        // 2. If camera origin lies inside or on the boundary of the chunk AABB, it is visible.
        if dist_sq_aabb == 0.0 {
            return true;
        }

        // Full-circle FOV (`cos_half_fov <= -1.0`) sees everything within `max_dist`.
        if self.cos_half_fov <= -1.0 {
            return true;
        }
        // Empty cone (`cos_half_fov > 1.0`).
        if self.cos_half_fov > 1.0 {
            return false;
        }

        let (min_x, min_z) = chunk.world_min(chunk_size);
        let (max_x, max_z) = chunk.world_max(chunk_size);

        // 3. Test whether any of the 4 AABB corners falls inside the angular cone.
        let corners = [
            (min_x, min_z),
            (max_x, min_z),
            (min_x, max_z),
            (max_x, max_z),
        ];
        for (cx, cz) in corners {
            let vx = cx - self.origin_x;
            let vz = cz - self.origin_z;
            let v_len = (vx * vx + vz * vz).sqrt();
            if v_len <= 1e-12 || (vx * nx + vz * nz) >= self.cos_half_fov * v_len {
                return true;
            }
        }

        // 4. Test whether the forward axis or either cone boundary ray intersects the AABB
        //    within `[0, max_dist]` (handles large chunks straddling narrow FOV cones).
        let cos_a = self.cos_half_fov.clamp(-1.0, 1.0);
        let sin_a = (1.0 - cos_a * cos_a).max(0.0).sqrt();
        let rays = [
            (nx, nz),
            (nx * cos_a - nz * sin_a, nx * sin_a + nz * cos_a),
            (nx * cos_a + nz * sin_a, -nx * sin_a + nz * cos_a),
        ];
        for (rx, rz) in rays {
            if ray_intersects_aabb_2d(
                self.origin_x,
                self.origin_z,
                rx,
                rz,
                self.max_dist,
                min_x,
                min_z,
                max_x,
                max_z,
            ) {
                return true;
            }
        }

        false
    }
}

#[inline]
#[allow(clippy::too_many_arguments)]
fn ray_intersects_aabb_2d(
    ox: f32,
    oz: f32,
    dx: f32,
    dz: f32,
    max_t: f32,
    min_x: f32,
    min_z: f32,
    max_x: f32,
    max_z: f32,
) -> bool {
    let mut t_min = 0.0_f32;
    let mut t_max = max_t;

    if dx.abs() <= 1e-12 {
        if ox < min_x || ox > max_x {
            return false;
        }
    } else {
        let inv = 1.0 / dx;
        let mut t1 = (min_x - ox) * inv;
        let mut t2 = (max_x - ox) * inv;
        if t1 > t2 {
            std::mem::swap(&mut t1, &mut t2);
        }
        t_min = t_min.max(t1);
        t_max = t_max.min(t2);
        if t_min > t_max {
            return false;
        }
    }

    if dz.abs() <= 1e-12 {
        if oz < min_z || oz > max_z {
            return false;
        }
    } else {
        let inv = 1.0 / dz;
        let mut t1 = (min_z - oz) * inv;
        let mut t2 = (max_z - oz) * inv;
        if t1 > t2 {
            std::mem::swap(&mut t1, &mut t2);
        }
        t_min = t_min.max(t1);
        t_max = t_max.min(t2);
        if t_min > t_max {
            return false;
        }
    }

    t_max >= 0.0 && t_min <= max_t
}

/// Double-generational cross-chunk entity handle eliminating dangling pointers without GC.
///
/// Validation requires **both** `chunk_epoch` (sector load/recycle epoch) and
/// `entity_generation` (per-row spawn/despawn generation) to match the resident `ChunkSlot`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ChunkEntityHandle {
    pub chunk: ChunkCoord,
    pub pool_slot: u32,
    pub chunk_epoch: u32,
    pub entity_generation: u32,
}

/// Snapshot of an entity's spatial pose and scalar attributes.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct EntityPose {
    pub chunk: ChunkCoord,
    pub pos_x: f32,
    pub pos_y: f32,
    pub pos_z: f32,
    pub vel_x: f32,
    pub vel_y: f32,
    pub vel_z: f32,
    pub radius: f32,
    pub archetype_id: u32,
    pub health: f32,
}

impl EntityPose {
    #[inline]
    pub const fn position(&self) -> [f32; 3] {
        [self.pos_x, self.pos_y, self.pos_z]
    }

    #[inline]
    pub const fn velocity(&self) -> [f32; 3] {
        [self.vel_x, self.vel_y, self.vel_z]
    }
}

/// Descriptor for spawning a new entity (with optional variable-size `LinearRegion` payload).
#[derive(Debug, Clone, Copy, PartialEq)]
pub struct EntitySpawn<'a> {
    pub pos_x: f32,
    pub pos_y: f32,
    pub pos_z: f32,
    pub vel_x: f32,
    pub vel_y: f32,
    pub vel_z: f32,
    pub radius: f32,
    pub archetype_id: u32,
    pub health: f32,
    pub payload: Option<&'a [u8]>,
}

impl<'a> EntitySpawn<'a> {
    #[inline]
    pub const fn new(pos: [f32; 3], vel: [f32; 3], archetype_id: u32) -> Self {
        Self {
            pos_x: pos[0],
            pos_y: pos[1],
            pos_z: pos[2],
            vel_x: vel[0],
            vel_y: vel[1],
            vel_z: vel[2],
            radius: 0.5,
            archetype_id,
            health: 100.0,
            payload: None,
        }
    }

    #[inline]
    pub const fn with_payload(mut self, payload: &'a [u8]) -> Self {
        self.payload = Some(payload);
        self
    }

    #[inline]
    pub const fn with_radius_and_health(mut self, radius: f32, health: f32) -> Self {
        self.radius = radius;
        self.health = health;
        self
    }

    fn validate_finite(&self) -> Result<(), EcsStreamError> {
        if !self.pos_x.is_finite() || !self.pos_y.is_finite() || !self.pos_z.is_finite() {
            return Err(EcsStreamError::NonFiniteState("entity spawn position"));
        }
        if !self.vel_x.is_finite() || !self.vel_y.is_finite() || !self.vel_z.is_finite() {
            return Err(EcsStreamError::NonFiniteState("entity spawn velocity"));
        }
        if !self.radius.is_finite() || self.radius < 0.0 {
            return Err(EcsStreamError::NonFiniteState("entity spawn radius"));
        }
        if !self.health.is_finite() {
            return Err(EcsStreamError::NonFiniteState("entity spawn health"));
        }
        Ok(())
    }
}

/// Cache-contiguous Structure-of-Arrays (`SoA`) sector slot paired with a dedicated `LinearRegion`.
///
/// Pre-allocates all component columns and free-slot stack at startup so `reset_for_chunk`
/// reclaims the entire sector in strictly `O(1)` time with zero OS heap allocations.
#[derive(Debug)]
pub struct ChunkSlot {
    pool_index: usize,
    max_entities: usize,
    coord: ChunkCoord,
    chunk_epoch: u32,
    is_resident: bool,
    active_len: usize,
    high_water: usize,

    pub pos_x: Vec<f32>,
    pub pos_y: Vec<f32>,
    pub pos_z: Vec<f32>,
    pub vel_x: Vec<f32>,
    pub vel_y: Vec<f32>,
    pub vel_z: Vec<f32>,
    pub radius: Vec<f32>,
    pub archetype_id: Vec<u32>,
    pub health: Vec<f32>,
    pub alive: Vec<bool>,
    pub entity_gen: Vec<u32>,
    pub payload_slice: Vec<Option<ArenaSlice>>,

    free_slots: Vec<u32>,
    region: LinearRegion,
    initial_capacities: [usize; 14],
}

impl ChunkSlot {
    /// Pre-allocates a fixed-capacity `ChunkSlot` and its scoped `LinearRegion` slab.
    pub fn new(pool_index: usize, max_entities: usize, region_capacity_bytes: usize) -> Self {
        let pos_x = vec![0.0_f32; max_entities];
        let pos_y = vec![0.0_f32; max_entities];
        let pos_z = vec![0.0_f32; max_entities];
        let vel_x = vec![0.0_f32; max_entities];
        let vel_y = vec![0.0_f32; max_entities];
        let vel_z = vec![0.0_f32; max_entities];
        let radius = vec![0.0_f32; max_entities];
        let archetype_id = vec![0_u32; max_entities];
        let health = vec![0.0_f32; max_entities];
        let alive = vec![false; max_entities];
        let entity_gen = vec![1_u32; max_entities];
        let payload_slice = vec![None; max_entities];
        let free_slots = Vec::with_capacity(max_entities);
        let region = LinearRegion::new(region_capacity_bytes);

        let initial_capacities = [
            pos_x.capacity(),
            pos_y.capacity(),
            pos_z.capacity(),
            vel_x.capacity(),
            vel_y.capacity(),
            vel_z.capacity(),
            radius.capacity(),
            archetype_id.capacity(),
            health.capacity(),
            alive.capacity(),
            entity_gen.capacity(),
            payload_slice.capacity(),
            free_slots.capacity(),
            region.capacity(),
        ];

        Self {
            pool_index,
            max_entities,
            coord: ChunkCoord::new(0, 0),
            chunk_epoch: 0,
            is_resident: false,
            active_len: 0,
            high_water: 0,
            pos_x,
            pos_y,
            pos_z,
            vel_x,
            vel_y,
            vel_z,
            radius,
            archetype_id,
            health,
            alive,
            entity_gen,
            payload_slice,
            free_slots,
            region,
            initial_capacities,
        }
    }

    /// `O(1)` bulk reset binding this pooled slot to `new_coord` without dropping or
    /// reallocating any `Vec` or `LinearRegion` backing capacity.
    #[inline]
    pub fn reset_for_chunk(&mut self, new_coord: ChunkCoord, next_epoch: u32) {
        let min_next = self.chunk_epoch.wrapping_add(1).max(1);
        self.coord = new_coord;
        self.chunk_epoch = next_epoch.max(min_next);
        self.is_resident = true;
        self.active_len = 0;
        self.high_water = 0;
        self.free_slots.clear();
        self.region.reset();
    }

    /// `O(1)` bulk unload invalidating all extant handles and region slices in place.
    #[inline]
    pub fn unload_in_o1(&mut self, next_epoch: u32) {
        let min_next = self.chunk_epoch.wrapping_add(1).max(1);
        self.chunk_epoch = next_epoch.max(min_next);
        self.is_resident = false;
        self.active_len = 0;
        self.high_water = 0;
        self.free_slots.clear();
        self.region.reset();
    }

    #[inline]
    pub fn pool_index(&self) -> usize {
        self.pool_index
    }

    #[inline]
    pub fn max_entities(&self) -> usize {
        self.max_entities
    }

    #[inline]
    pub fn coord(&self) -> ChunkCoord {
        self.coord
    }

    #[inline]
    pub fn chunk_epoch(&self) -> u32 {
        self.chunk_epoch
    }

    #[inline]
    pub fn is_resident(&self) -> bool {
        self.is_resident
    }

    #[inline]
    pub fn active_len(&self) -> usize {
        self.active_len
    }

    #[inline]
    pub fn high_water(&self) -> usize {
        self.high_water
    }

    #[inline]
    pub fn free_slot_count(&self) -> usize {
        self.free_slots.len()
    }

    #[inline]
    pub fn region(&self) -> &LinearRegion {
        &self.region
    }

    #[inline]
    pub fn region_mut(&mut self) -> &mut LinearRegion {
        &mut self.region
    }

    /// Verifies that every pre-allocated `Vec` and the `LinearRegion` slab retained its exact
    /// startup capacity (`0` heap growth or reallocation).
    #[inline]
    pub fn capacity_invariant_ok(&self) -> bool {
        let current = [
            self.pos_x.capacity(),
            self.pos_y.capacity(),
            self.pos_z.capacity(),
            self.vel_x.capacity(),
            self.vel_y.capacity(),
            self.vel_z.capacity(),
            self.radius.capacity(),
            self.archetype_id.capacity(),
            self.health.capacity(),
            self.alive.capacity(),
            self.entity_gen.capacity(),
            self.payload_slice.capacity(),
            self.free_slots.capacity(),
            self.region.capacity(),
        ];
        current == self.initial_capacities
    }

    #[inline]
    fn has_free_entity_row(&self) -> bool {
        !self.free_slots.is_empty() || self.high_water < self.max_entities
    }

    fn insert_entity(
        &mut self,
        desc: &EntitySpawn<'_>,
    ) -> Result<(usize, u32, usize), EcsStreamError> {
        if !self.has_free_entity_row() {
            return Err(EcsStreamError::ChunkEntityCapacityExceeded {
                chunk: self.coord,
                max_entities_per_chunk: self.max_entities,
            });
        }

        let (slice, alloc_bytes) = if let Some(bytes) = desc.payload {
            let s = self
                .region
                .alloc_bytes(bytes, 8)
                .map_err(|source| EcsStreamError::RegionOutOfMemory {
                    chunk: self.coord,
                    source,
                })?;
            (Some(s), bytes.len())
        } else {
            (None, 0)
        };

        let row = if let Some(recycled) = self.free_slots.pop() {
            recycled as usize
        } else {
            let fresh = self.high_water;
            self.high_water += 1;
            fresh
        };

        let gen = self.entity_gen[row].max(1);
        self.entity_gen[row] = gen;
        self.pos_x[row] = desc.pos_x;
        self.pos_y[row] = desc.pos_y;
        self.pos_z[row] = desc.pos_z;
        self.vel_x[row] = desc.vel_x;
        self.vel_y[row] = desc.vel_y;
        self.vel_z[row] = desc.vel_z;
        self.radius[row] = desc.radius;
        self.archetype_id[row] = desc.archetype_id;
        self.health[row] = desc.health;
        self.alive[row] = true;
        self.payload_slice[row] = slice;
        self.active_len += 1;

        Ok((row, gen, alloc_bytes))
    }

    #[inline]
    fn remove_row(&mut self, row: usize) {
        self.alive[row] = false;
        self.payload_slice[row] = None;
        self.entity_gen[row] = self.entity_gen[row].wrapping_add(1).max(1);
        self.free_slots.push(row as u32);
        self.active_len = self.active_len.saturating_sub(1);
    }
}

/// Zero-allocation fixed-capacity open-addressing map `ChunkCoord -> usize` with
/// Knuth Algorithm R backward-shift deletion (zero tombstones, zero rehashing).
#[derive(Debug)]
struct FixedChunkMap {
    buckets: Vec<Option<(ChunkCoord, usize)>>,
    mask: usize,
    len: usize,
    initial_cap: usize,
}

impl FixedChunkMap {
    fn with_max_entries(max_entries: usize) -> Self {
        let cap = max_entries
            .saturating_mul(4)
            .next_power_of_two()
            .max(16);
        let buckets = vec![None; cap];
        let initial_cap = buckets.capacity();
        Self {
            buckets,
            mask: cap - 1,
            len: 0,
            initial_cap,
        }
    }

    #[inline]
    fn hash_coord(coord: ChunkCoord) -> usize {
        let packed = ((coord.x as u32 as u64) << 32) | (coord.z as u32 as u64);
        let mut z = packed.wrapping_add(0x9E37_79B9_7F4A_7C15);
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        (z ^ (z >> 31)) as usize
    }

    #[inline]
    fn get(&self, coord: ChunkCoord) -> Option<usize> {
        let mut idx = Self::hash_coord(coord) & self.mask;
        loop {
            match self.buckets[idx] {
                Some((k, v)) if k == coord => return Some(v),
                Some(_) => idx = (idx + 1) & self.mask,
                None => return None,
            }
        }
    }

    #[inline]
    fn insert(&mut self, coord: ChunkCoord, val: usize) {
        let mut idx = Self::hash_coord(coord) & self.mask;
        loop {
            match self.buckets[idx] {
                Some((k, _)) if k == coord => {
                    self.buckets[idx] = Some((coord, val));
                    return;
                }
                Some(_) => idx = (idx + 1) & self.mask,
                None => {
                    self.buckets[idx] = Some((coord, val));
                    self.len += 1;
                    return;
                }
            }
        }
    }

    #[inline]
    fn remove(&mut self, coord: ChunkCoord) -> Option<usize> {
        let mut i = Self::hash_coord(coord) & self.mask;
        let removed_val = loop {
            match self.buckets[i] {
                Some((k, v)) if k == coord => break v,
                Some(_) => i = (i + 1) & self.mask,
                None => return None,
            }
        };

        self.len = self.len.saturating_sub(1);
        let mut j = i;
        loop {
            j = (j + 1) & self.mask;
            let Some(entry) = self.buckets[j] else {
                self.buckets[i] = None;
                break;
            };
            let home = Self::hash_coord(entry.0) & self.mask;
            let dist_home_to_i = i.wrapping_sub(home) & self.mask;
            let dist_home_to_j = j.wrapping_sub(home) & self.mask;
            if dist_home_to_i < dist_home_to_j {
                self.buckets[i] = Some(entry);
                i = j;
            }
        }

        Some(removed_val)
    }

    #[inline]
    fn len(&self) -> usize {
        self.len
    }

    #[inline]
    fn capacity_invariant_ok(&self) -> bool {
        self.buckets.capacity() == self.initial_cap
    }
}

/// Configuration for `WorldChunkStreamer`.
#[derive(Debug, Clone, Copy, PartialEq, Serialize, Deserialize)]
pub struct StreamerConfig {
    pub chunk_size_meters: f32,
    pub max_resident_chunks: usize,
    pub max_entities_per_chunk: usize,
    pub region_bytes_per_chunk: usize,
    pub load_radius_chunks: u32,
    pub unload_radius_chunks: u32,
}

impl Default for StreamerConfig {
    fn default() -> Self {
        Self {
            chunk_size_meters: 1000.0,
            max_resident_chunks: 64,
            max_entities_per_chunk: 256,
            region_bytes_per_chunk: LinearRegion::DEFAULT_CAPACITY,
            load_radius_chunks: 2,
            unload_radius_chunks: 3,
        }
    }
}

impl StreamerConfig {
    pub fn validate(&self) -> Result<(), EcsStreamError> {
        if !self.chunk_size_meters.is_finite() || self.chunk_size_meters <= 0.0 {
            return Err(EcsStreamError::InvalidConfig(
                "chunk_size_meters must be finite and positive",
            ));
        }
        if self.max_resident_chunks == 0 {
            return Err(EcsStreamError::InvalidConfig(
                "max_resident_chunks must be > 0",
            ));
        }
        if self.max_entities_per_chunk == 0 {
            return Err(EcsStreamError::InvalidConfig(
                "max_entities_per_chunk must be > 0",
            ));
        }
        if self.region_bytes_per_chunk == 0 {
            return Err(EcsStreamError::InvalidConfig(
                "region_bytes_per_chunk must be > 0",
            ));
        }
        if self.unload_radius_chunks < self.load_radius_chunks {
            return Err(EcsStreamError::InvalidConfig(
                "unload_radius_chunks must be >= load_radius_chunks for streaming hysteresis",
            ));
        }
        let total_entity_slots = self
            .max_resident_chunks
            .checked_mul(self.max_entities_per_chunk)
            .ok_or(EcsStreamError::InvalidConfig(
                "max_resident_chunks * max_entities_per_chunk overflows usize",
            ))?;
        if total_entity_slots > u32::MAX as usize {
            return Err(EcsStreamError::InvalidConfig(
                "max_resident_chunks * max_entities_per_chunk must fit in u32 pool_slot",
            ));
        }
        if self.load_radius_chunks > 1024 {
            return Err(EcsStreamError::InvalidConfig(
                "load_radius_chunks exceeds maximum 1024-sector window bound",
            ));
        }
        Ok(())
    }
}

/// Summary of sector loads and unloads performed by `update_streaming_window`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StreamWindowDiff {
    pub camera_chunk: ChunkCoord,
    pub loaded: Vec<ChunkCoord>,
    pub unloaded: Vec<ChunkCoord>,
    pub resident_count: usize,
}

/// Record of an entity migrating across a sector boundary during `step_world_kinematics`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub struct EntityMigration {
    pub old_handle: ChunkEntityHandle,
    pub new_handle: ChunkEntityHandle,
    pub from_chunk: ChunkCoord,
    pub to_chunk: ChunkCoord,
}

/// Summary of a world kinematics integration step.
#[derive(Debug, Clone, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct KinematicsReport {
    pub entities_integrated: usize,
    pub cross_chunk_migrations: usize,
    pub horizon_despawns: usize,
    pub migrations: Vec<EntityMigration>,
    pub despawned_handles: Vec<ChunkEntityHandle>,
}

/// High-resolution streaming, region reclamation, and zero-reallocation telemetry.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct StreamingTelemetry {
    pub chunks_loaded_total: u64,
    pub chunks_unloaded_total: u64,
    pub resident_chunks: usize,
    pub active_entities: usize,
    pub region_o1_resets: u64,
    pub cross_chunk_migrations: u64,
    pub stale_handle_traps: u64,
    pub max_unload_ns: u64,
    pub pool_capacity_invariant_ok: bool,
    pub entities_spawned_total: u64,
    pub entities_despawned_total: u64,
    pub horizon_despawns_total: u64,
    pub region_bytes_allocated_total: u64,
}

#[derive(Debug, Clone, Copy)]
struct PendingMigration {
    src_pool_idx: u32,
    src_row: u32,
    dst_coord: ChunkCoord,
}

/// Deterministic zero-stutter open-world ECS streamer backed by pooled `ChunkSlot`s
/// and per-sector scoped `LinearRegion` arenas.
#[derive(Debug)]
pub struct WorldChunkStreamer {
    config: StreamerConfig,
    pool: Vec<ChunkSlot>,
    free_chunk_slots: Vec<usize>,
    resident_map: FixedChunkMap,
    next_epoch: u32,

    unload_scratch: Vec<usize>,
    candidate_scratch: Vec<(f64, ChunkCoord)>,
    migration_scratch: Vec<PendingMigration>,
    initial_streamer_caps: [usize; 5],

    stale_handle_traps: AtomicU64,
    telemetry: StreamingTelemetry,
}

impl WorldChunkStreamer {
    /// Pre-allocates the entire `ChunkSlot` pool, `LinearRegion` arenas, and internal scratch
    /// buffers up front so runtime streaming performs zero pooled heap reallocations.
    pub fn new(config: StreamerConfig) -> Result<Self, EcsStreamError> {
        config.validate()?;

        let mut pool = Vec::with_capacity(config.max_resident_chunks);
        for idx in 0..config.max_resident_chunks {
            pool.push(ChunkSlot::new(
                idx,
                config.max_entities_per_chunk,
                config.region_bytes_per_chunk,
            ));
        }

        let mut free_chunk_slots = Vec::with_capacity(config.max_resident_chunks);
        for idx in (0..config.max_resident_chunks).rev() {
            free_chunk_slots.push(idx);
        }

        let resident_map = FixedChunkMap::with_max_entries(config.max_resident_chunks);
        let unload_scratch = Vec::with_capacity(config.max_resident_chunks);
        let window_side = (config.load_radius_chunks as usize)
            .saturating_mul(2)
            .saturating_add(1);
        let candidate_scratch = Vec::with_capacity(window_side.saturating_mul(window_side));
        let migration_scratch = Vec::with_capacity(
            config
                .max_resident_chunks
                .saturating_mul(config.max_entities_per_chunk),
        );

        let initial_streamer_caps = [
            pool.capacity(),
            free_chunk_slots.capacity(),
            unload_scratch.capacity(),
            candidate_scratch.capacity(),
            migration_scratch.capacity(),
        ];

        Ok(Self {
            config,
            pool,
            free_chunk_slots,
            resident_map,
            next_epoch: 1,
            unload_scratch,
            candidate_scratch,
            migration_scratch,
            initial_streamer_caps,
            stale_handle_traps: AtomicU64::new(0),
            telemetry: StreamingTelemetry {
                pool_capacity_invariant_ok: true,
                ..StreamingTelemetry::default()
            },
        })
    }

    #[inline]
    pub fn config(&self) -> &StreamerConfig {
        &self.config
    }

    #[inline]
    pub fn resident_chunk_count(&self) -> usize {
        self.resident_map.len()
    }

    #[inline]
    pub fn is_chunk_resident(&self, chunk: ChunkCoord) -> bool {
        self.resident_map.get(chunk).is_some()
    }

    /// Borrows a resident `ChunkSlot` by spatial coordinate.
    #[inline]
    pub fn chunk_slot(&self, chunk: ChunkCoord) -> Option<&ChunkSlot> {
        let idx = self.resident_map.get(chunk)?;
        self.pool.get(idx)
    }

    /// Borrows any pooled `ChunkSlot` by its pool index (`0..max_resident_chunks`).
    #[inline]
    pub fn pool_slot(&self, pool_index: usize) -> Option<&ChunkSlot> {
        self.pool.get(pool_index)
    }

    /// Mutably borrows any pooled `ChunkSlot` by its pool index (`0..max_resident_chunks`).
    #[inline]
    pub fn pool_slot_mut(&mut self, pool_index: usize) -> Option<&mut ChunkSlot> {
        self.pool.get_mut(pool_index)
    }

    /// Allocates a variable-size sector-level blob (e.g., voxel heightmap patch or navmesh)
    /// inside a resident chunk's `LinearRegion`, returning `(chunk_epoch, ArenaSlice)`.
    pub fn alloc_chunk_payload(
        &mut self,
        chunk: ChunkCoord,
        data: &[u8],
        align: usize,
    ) -> Result<(u32, ArenaSlice), EcsStreamError> {
        let Some(pool_idx) = self.resident_map.get(chunk) else {
            return Err(EcsStreamError::ChunkNotResident(chunk));
        };
        let slot = &mut self.pool[pool_idx];
        let epoch = slot.chunk_epoch;
        let slice = slot.region.alloc_bytes(data, align).map_err(|source| {
            EcsStreamError::RegionOutOfMemory {
                chunk,
                source,
            }
        })?;
        self.telemetry.region_bytes_allocated_total = self
            .telemetry
            .region_bytes_allocated_total
            .saturating_add(data.len() as u64);
        Ok((epoch, slice))
    }

    /// Reads a sector-level `ArenaSlice` after verifying both chunk residency/epoch and
    /// `LinearRegion` generation safety.
    pub fn read_chunk_payload(
        &self,
        chunk: ChunkCoord,
        expected_epoch: u32,
        slice: &ArenaSlice,
    ) -> Result<&[u8], EcsStreamError> {
        let Some(pool_idx) = self.resident_map.get(chunk) else {
            self.stale_handle_traps.fetch_add(1, Ordering::Relaxed);
            return Err(EcsStreamError::ChunkNotResident(chunk));
        };
        let slot = &self.pool[pool_idx];
        if slot.chunk_epoch != expected_epoch {
            self.stale_handle_traps.fetch_add(1, Ordering::Relaxed);
            return Err(EcsStreamError::StaleChunkEpoch {
                chunk,
                handle_epoch: expected_epoch,
                current_epoch: slot.chunk_epoch,
            });
        }
        slot.region.get(slice).map_err(|source| {
            self.stale_handle_traps.fetch_add(1, Ordering::Relaxed);
            EcsStreamError::StaleRegionHandle { chunk, source }
        })
    }

    /// Collects all currently resident chunks visible inside `frustum`, sorted deterministically.
    pub fn visible_resident_chunks(&self, frustum: &Frustum2D) -> Vec<ChunkCoord> {
        let mut visible = Vec::new();
        for slot in &self.pool {
            if slot.is_resident && frustum.is_chunk_visible(slot.coord, self.config.chunk_size_meters)
            {
                visible.push(slot.coord);
            }
        }
        visible.sort_unstable();
        visible
    }

    /// Verifies that every pooled `ChunkSlot`, `LinearRegion`, and internal streamer buffer
    /// retained its exact initial startup capacity (`0` heap reallocations).
    pub fn check_pool_capacity_invariant(&self) -> bool {
        let streamer_caps = [
            self.pool.capacity(),
            self.free_chunk_slots.capacity(),
            self.unload_scratch.capacity(),
            self.candidate_scratch.capacity(),
            self.migration_scratch.capacity(),
        ];
        if streamer_caps != self.initial_streamer_caps || !self.resident_map.capacity_invariant_ok()
        {
            return false;
        }
        self.pool.iter().all(ChunkSlot::capacity_invariant_ok)
    }

    /// Snapshot of current streaming, entity, and memory invariance telemetry.
    pub fn telemetry(&self) -> StreamingTelemetry {
        let mut snap = self.telemetry;
        snap.resident_chunks = self.resident_map.len();
        snap.active_entities = self
            .pool
            .iter()
            .filter(|s| s.is_resident)
            .map(|s| s.active_len)
            .sum();
        snap.stale_handle_traps = self.stale_handle_traps.load(Ordering::Relaxed);
        snap.pool_capacity_invariant_ok = self.check_pool_capacity_invariant();
        snap
    }

    #[inline]
    fn alloc_epoch(&mut self) -> u32 {
        let epoch = self.next_epoch;
        self.next_epoch = self.next_epoch.wrapping_add(1).max(1);
        epoch
    }

    #[inline]
    fn encode_pool_slot(&self, chunk_pool_idx: usize, entity_row: usize) -> u32 {
        (chunk_pool_idx * self.config.max_entities_per_chunk + entity_row) as u32
    }

    #[inline]
    fn decode_pool_slot(&self, pool_slot: u32) -> (usize, usize) {
        let idx = pool_slot as usize;
        (
            idx / self.config.max_entities_per_chunk,
            idx % self.config.max_entities_per_chunk,
        )
    }

    /// Updates the resident sector window around `(camera_x, camera_z)`:
    /// 1. Unloads resident chunks outside `unload_radius_chunks` in `O(1)` per chunk.
    /// 2. Binds newly entered chunks inside `load_radius_chunks` sorted deterministically
    ///    by distance to `(camera_x, camera_z)`, breaking ties by `(x, z)`.
    pub fn update_streaming_window(
        &mut self,
        camera_x: f32,
        camera_z: f32,
    ) -> Result<StreamWindowDiff, EcsStreamError> {
        let camera_chunk =
            ChunkCoord::try_from_world_pos(camera_x, camera_z, self.config.chunk_size_meters)?;

        // Phase 1: Collect resident chunks outside `unload_radius_chunks`.
        self.unload_scratch.clear();
        for (idx, slot) in self.pool.iter().enumerate() {
            if slot.is_resident
                && slot.coord.chebyshev_dist(camera_chunk) > self.config.unload_radius_chunks
            {
                self.unload_scratch.push(idx);
            }
        }

        let mut unloaded = Vec::new();
        if !self.unload_scratch.is_empty() {
            unloaded.reserve(self.unload_scratch.len());
            for i in 0..self.unload_scratch.len() {
                let pool_idx = self.unload_scratch[i];
                let old_coord = self.pool[pool_idx].coord;
                let dropped_entities = self.pool[pool_idx].active_len;
                let unload_epoch = self.alloc_epoch();

                let t0 = Instant::now();
                self.pool[pool_idx].unload_in_o1(unload_epoch);
                let _ = self.resident_map.remove(old_coord);
                self.free_chunk_slots.push(pool_idx);
                let elapsed_ns = t0.elapsed().as_nanos().min(u64::MAX as u128) as u64;

                if elapsed_ns > self.telemetry.max_unload_ns {
                    self.telemetry.max_unload_ns = elapsed_ns;
                }
                self.telemetry.chunks_unloaded_total += 1;
                self.telemetry.region_o1_resets += 1;
                self.telemetry.active_entities =
                    self.telemetry.active_entities.saturating_sub(dropped_entities);
                unloaded.push(old_coord);
            }
            unloaded.sort_unstable();
        }

        // Phase 2: Gather newly entered chunks inside `load_radius_chunks`.
        self.candidate_scratch.clear();
        let r = self.config.load_radius_chunks as i64;
        let min_cx = (camera_chunk.x as i64 - r).max(i32::MIN as i64) as i32;
        let max_cx = (camera_chunk.x as i64 + r).min(i32::MAX as i64) as i32;
        let min_cz = (camera_chunk.z as i64 - r).max(i32::MIN as i64) as i32;
        let max_cz = (camera_chunk.z as i64 + r).min(i32::MAX as i64) as i32;

        for cx in min_cx..=max_cx {
            for cz in min_cz..=max_cz {
                let coord = ChunkCoord::new(cx, cz);
                if self.resident_map.get(coord).is_none() {
                    let (center_x, center_z) = coord.world_center(self.config.chunk_size_meters);
                    let dx = (center_x as f64) - (camera_x as f64);
                    let dz = (center_z as f64) - (camera_z as f64);
                    let dist_sq = dx * dx + dz * dz;
                    self.candidate_scratch.push((dist_sq, coord));
                }
            }
        }

        self.candidate_scratch
            .sort_unstable_by(|(da, ca), (db, cb)| da.total_cmp(db).then_with(|| ca.cmp(cb)));

        let mut loaded = Vec::new();
        if !self.candidate_scratch.is_empty() {
            loaded.reserve(self.candidate_scratch.len());
            for i in 0..self.candidate_scratch.len() {
                let (_, coord) = self.candidate_scratch[i];
                let Some(pool_idx) = self.free_chunk_slots.pop() else {
                    self.telemetry.resident_chunks = self.resident_map.len();
                    self.telemetry.pool_capacity_invariant_ok =
                        self.check_pool_capacity_invariant();
                    return Err(EcsStreamError::ChunkPoolExhausted {
                        requested_chunk: coord,
                        max_resident_chunks: self.config.max_resident_chunks,
                    });
                };

                let load_epoch = self.alloc_epoch();
                self.pool[pool_idx].reset_for_chunk(coord, load_epoch);
                self.resident_map.insert(coord, pool_idx);
                self.telemetry.chunks_loaded_total += 1;
                loaded.push(coord);
            }
        }

        let resident_count = self.resident_map.len();
        self.telemetry.resident_chunks = resident_count;
        self.telemetry.pool_capacity_invariant_ok = self.check_pool_capacity_invariant();

        Ok(StreamWindowDiff {
            camera_chunk,
            loaded,
            unloaded,
            resident_count,
        })
    }

    /// Resolves and validates a `ChunkEntityHandle` to `(chunk_pool_idx, entity_row)`.
    ///
    /// Fails closed with `StaleChunkEpoch`, `StaleEntityGeneration`, `InvalidEntitySlot`,
    /// or `ChunkNotResident` and records `stale_handle_traps` on any stale access.
    fn resolve_live_handle(
        &self,
        handle: ChunkEntityHandle,
    ) -> Result<(usize, usize), EcsStreamError> {
        let res = self.resolve_live_handle_ref(handle);
        if res.is_err() {
            self.stale_handle_traps.fetch_add(1, Ordering::Relaxed);
        }
        res
    }

    fn resolve_live_handle_ref(
        &self,
        handle: ChunkEntityHandle,
    ) -> Result<(usize, usize), EcsStreamError> {
        let (slot_idx_from_handle, entity_row) = self.decode_pool_slot(handle.pool_slot);

        if let Some(res_pool_idx) = self.resident_map.get(handle.chunk) {
            let slot = &self.pool[res_pool_idx];
            if handle.chunk_epoch != slot.chunk_epoch {
                return Err(EcsStreamError::StaleChunkEpoch {
                    chunk: handle.chunk,
                    handle_epoch: handle.chunk_epoch,
                    current_epoch: slot.chunk_epoch,
                });
            }
            if slot_idx_from_handle != res_pool_idx || entity_row >= self.config.max_entities_per_chunk
            {
                return Err(EcsStreamError::InvalidEntitySlot {
                    chunk: handle.chunk,
                    pool_slot: handle.pool_slot,
                });
            }
            if entity_row >= slot.high_water
                || !slot.alive[entity_row]
                || slot.entity_gen[entity_row] != handle.entity_generation
            {
                return Err(EcsStreamError::StaleEntityGeneration {
                    chunk: handle.chunk,
                    pool_slot: handle.pool_slot,
                    handle_generation: handle.entity_generation,
                    current_generation: slot.entity_gen[entity_row],
                });
            }
            Ok((res_pool_idx, entity_row))
        } else {
            if let Some(slot) = self.pool.get(slot_idx_from_handle) {
                if handle.chunk_epoch != 0
                    && slot.chunk_epoch != 0
                    && handle.chunk_epoch != slot.chunk_epoch
                {
                    return Err(EcsStreamError::StaleChunkEpoch {
                        chunk: handle.chunk,
                        handle_epoch: handle.chunk_epoch,
                        current_epoch: slot.chunk_epoch,
                    });
                }
            }
            Err(EcsStreamError::ChunkNotResident(handle.chunk))
        }
    }

    /// Spawns a new entity into the resident sector owning `(desc.pos_x, desc.pos_z)`.
    pub fn spawn_entity(
        &mut self,
        desc: EntitySpawn<'_>,
    ) -> Result<ChunkEntityHandle, EcsStreamError> {
        desc.validate_finite()?;
        let chunk = ChunkCoord::try_from_world_pos(
            desc.pos_x,
            desc.pos_z,
            self.config.chunk_size_meters,
        )?;
        let Some(pool_idx) = self.resident_map.get(chunk) else {
            return Err(EcsStreamError::ChunkNotResident(chunk));
        };

        let (row, entity_generation, alloc_bytes) = self.pool[pool_idx].insert_entity(&desc)?;
        let chunk_epoch = self.pool[pool_idx].chunk_epoch;
        let pool_slot = self.encode_pool_slot(pool_idx, row);

        self.telemetry.entities_spawned_total += 1;
        self.telemetry.active_entities += 1;
        self.telemetry.region_bytes_allocated_total = self
            .telemetry
            .region_bytes_allocated_total
            .saturating_add(alloc_bytes as u64);

        Ok(ChunkEntityHandle {
            chunk,
            pool_slot,
            chunk_epoch,
            entity_generation,
        })
    }

    /// Despawns a live entity, recycling its SoA row onto the owning chunk's free-slot stack
    /// and bumping `entity_generation`.
    pub fn despawn_entity(&mut self, handle: ChunkEntityHandle) -> Result<(), EcsStreamError> {
        let (pool_idx, row) = self.resolve_live_handle(handle)?;
        self.pool[pool_idx].remove_row(row);
        self.telemetry.entities_despawned_total += 1;
        self.telemetry.active_entities = self.telemetry.active_entities.saturating_sub(1);
        Ok(())
    }

    /// Updates a live entity's velocity vector after verifying finiteness.
    pub fn set_entity_velocity(
        &mut self,
        handle: ChunkEntityHandle,
        vel_x: f32,
        vel_y: f32,
        vel_z: f32,
    ) -> Result<(), EcsStreamError> {
        if !vel_x.is_finite() || !vel_y.is_finite() || !vel_z.is_finite() {
            return Err(EcsStreamError::NonFiniteState("entity velocity update"));
        }
        let (pool_idx, row) = self.resolve_live_handle(handle)?;
        let slot = &mut self.pool[pool_idx];
        slot.vel_x[row] = vel_x;
        slot.vel_y[row] = vel_y;
        slot.vel_z[row] = vel_z;
        Ok(())
    }

    /// Reads an entity's spatial pose and scalar attributes, trapping stale handles.
    pub fn get_entity_pose(&self, handle: ChunkEntityHandle) -> Result<EntityPose, EcsStreamError> {
        let (pool_idx, row) = self.resolve_live_handle(handle)?;
        let slot = &self.pool[pool_idx];
        Ok(EntityPose {
            chunk: slot.coord,
            pos_x: slot.pos_x[row],
            pos_y: slot.pos_y[row],
            pos_z: slot.pos_z[row],
            vel_x: slot.vel_x[row],
            vel_y: slot.vel_y[row],
            vel_z: slot.vel_z[row],
            radius: slot.radius[row],
            archetype_id: slot.archetype_id[row],
            health: slot.health[row],
        })
    }

    /// Immutable pose inspection (`&self`) without mutating trap telemetry.
    pub fn peek_entity_pose(&self, handle: ChunkEntityHandle) -> Result<EntityPose, EcsStreamError> {
        let (pool_idx, row) = self.resolve_live_handle_ref(handle)?;
        let slot = &self.pool[pool_idx];
        Ok(EntityPose {
            chunk: slot.coord,
            pos_x: slot.pos_x[row],
            pos_y: slot.pos_y[row],
            pos_z: slot.pos_z[row],
            vel_x: slot.vel_x[row],
            vel_y: slot.vel_y[row],
            vel_z: slot.vel_z[row],
            radius: slot.radius[row],
            archetype_id: slot.archetype_id[row],
            health: slot.health[row],
        })
    }

    /// Borrows an entity's variable-size `LinearRegion` payload bytes (`&[]` if none attached),
    /// validating both the double-generational entity handle and the underlying `ArenaSlice`.
    pub fn read_entity_payload(&self, handle: ChunkEntityHandle) -> Result<&[u8], EcsStreamError> {
        let (pool_idx, row) = self.resolve_live_handle(handle)?;
        let slot = &self.pool[pool_idx];
        let Some(slice) = slot.payload_slice[row] else {
            return Ok(&[]);
        };
        slot.region.get(&slice).map_err(|source| {
            self.stale_handle_traps.fetch_add(1, Ordering::Relaxed);
            EcsStreamError::StaleRegionHandle {
                chunk: slot.coord,
                source,
            }
        })
    }

    /// Integrates SoA positions across all resident chunks by `dt` seconds and migrates
    /// entities crossing `chunk_size_meters` boundaries into destination resident chunks
    /// (copying variable-size `LinearRegion` payloads into the destination chunk's arena,
    /// or cleanly despawning entities that exit the streamed horizon).
    pub fn step_world_kinematics(&mut self, dt: f32) -> Result<KinematicsReport, EcsStreamError> {
        if !dt.is_finite() || dt < 0.0 {
            return Err(EcsStreamError::NonFiniteState(
                "dt must be finite and non-negative",
            ));
        }

        // Pass 1: Atomic finiteness validation across all resident SoA columns before mutating state.
        for slot in &self.pool {
            if !slot.is_resident {
                continue;
            }
            for row in 0..slot.high_water {
                if !slot.alive[row] {
                    continue;
                }
                let px = slot.pos_x[row];
                let py = slot.pos_y[row];
                let pz = slot.pos_z[row];
                let vx = slot.vel_x[row];
                let vy = slot.vel_y[row];
                let vz = slot.vel_z[row];
                if !px.is_finite()
                    || !py.is_finite()
                    || !pz.is_finite()
                    || !vx.is_finite()
                    || !vy.is_finite()
                    || !vz.is_finite()
                {
                    return Err(EcsStreamError::NonFiniteState(
                        "non-finite entity position or velocity in SoA column",
                    ));
                }
                let nx = px + vx * dt;
                let ny = py + vy * dt;
                let nz = pz + vz * dt;
                if !nx.is_finite() || !ny.is_finite() || !nz.is_finite() {
                    return Err(EcsStreamError::NonFiniteState(
                        "integrated entity position overflowed to non-finite",
                    ));
                }
            }
        }

        // Pass 2: Contiguous SoA integration and boundary-crossing detection.
        self.migration_scratch.clear();
        let mut entities_integrated = 0_usize;
        let chunk_size = self.config.chunk_size_meters;

        for (pool_idx, slot) in self.pool.iter_mut().enumerate() {
            if !slot.is_resident {
                continue;
            }
            let src_coord = slot.coord;
            for row in 0..slot.high_water {
                if !slot.alive[row] {
                    continue;
                }
                let nx = slot.pos_x[row] + slot.vel_x[row] * dt;
                let ny = slot.pos_y[row] + slot.vel_y[row] * dt;
                let nz = slot.pos_z[row] + slot.vel_z[row] * dt;
                slot.pos_x[row] = nx;
                slot.pos_y[row] = ny;
                slot.pos_z[row] = nz;
                entities_integrated += 1;

                let dst_coord = ChunkCoord::from_world_pos(nx, nz, chunk_size);
                if dst_coord != src_coord {
                    self.migration_scratch.push(PendingMigration {
                        src_pool_idx: pool_idx as u32,
                        src_row: row as u32,
                        dst_coord,
                    });
                }
            }
        }

        // Pass 3: Execute cross-chunk migrations and horizon despawns without double-stepping.
        let mut report = KinematicsReport {
            entities_integrated,
            ..KinematicsReport::default()
        };

        for m_idx in 0..self.migration_scratch.len() {
            let pending = self.migration_scratch[m_idx];
            let src_idx = pending.src_pool_idx as usize;
            let src_row = pending.src_row as usize;
            let from_chunk = self.pool[src_idx].coord;
            let old_handle = ChunkEntityHandle {
                chunk: from_chunk,
                pool_slot: self.encode_pool_slot(src_idx, src_row),
                chunk_epoch: self.pool[src_idx].chunk_epoch,
                entity_generation: self.pool[src_idx].entity_gen[src_row],
            };

            if let Some(dst_idx) = self.resident_map.get(pending.dst_coord) {
                debug_assert_ne!(src_idx, dst_idx);
                let (src_slot, dst_slot) = borrow_two_mut(&mut self.pool, src_idx, dst_idx);

                let payload_bytes = if let Some(slice) = src_slot.payload_slice[src_row] {
                    Some(src_slot.region.get(&slice).map_err(|source| {
                        EcsStreamError::StaleRegionHandle {
                            chunk: from_chunk,
                            source,
                        }
                    })?)
                } else {
                    None
                };

                let spawn_desc = EntitySpawn {
                    pos_x: src_slot.pos_x[src_row],
                    pos_y: src_slot.pos_y[src_row],
                    pos_z: src_slot.pos_z[src_row],
                    vel_x: src_slot.vel_x[src_row],
                    vel_y: src_slot.vel_y[src_row],
                    vel_z: src_slot.vel_z[src_row],
                    radius: src_slot.radius[src_row],
                    archetype_id: src_slot.archetype_id[src_row],
                    health: src_slot.health[src_row],
                    payload: payload_bytes,
                };

                let (dst_row, dst_gen, alloc_bytes) = dst_slot.insert_entity(&spawn_desc)?;
                let dst_epoch = dst_slot.chunk_epoch;
                src_slot.remove_row(src_row);

                let new_handle = ChunkEntityHandle {
                    chunk: pending.dst_coord,
                    pool_slot: self.encode_pool_slot(dst_idx, dst_row),
                    chunk_epoch: dst_epoch,
                    entity_generation: dst_gen,
                };

                self.telemetry.cross_chunk_migrations += 1;
                self.telemetry.region_bytes_allocated_total = self
                    .telemetry
                    .region_bytes_allocated_total
                    .saturating_add(alloc_bytes as u64);
                report.cross_chunk_migrations += 1;
                report.migrations.push(EntityMigration {
                    old_handle,
                    new_handle,
                    from_chunk,
                    to_chunk: pending.dst_coord,
                });
            } else {
                // Entity crossed outside the resident streaming horizon: despawn cleanly.
                self.pool[src_idx].remove_row(src_row);
                self.telemetry.horizon_despawns_total += 1;
                self.telemetry.entities_despawned_total += 1;
                self.telemetry.active_entities = self.telemetry.active_entities.saturating_sub(1);
                report.horizon_despawns += 1;
                report.despawned_handles.push(old_handle);
            }
        }

        self.telemetry.pool_capacity_invariant_ok = self.check_pool_capacity_invariant();
        Ok(report)
    }
}

#[inline]
fn borrow_two_mut<T>(slice: &mut [T], a: usize, b: usize) -> (&mut T, &mut T) {
    assert_ne!(a, b, "borrow_two_mut indices must be distinct");
    if a < b {
        let (left, right) = slice.split_at_mut(b);
        (&mut left[a], &mut right[0])
    } else {
        let (left, right) = slice.split_at_mut(a);
        (&mut right[0], &mut left[b])
    }
}
