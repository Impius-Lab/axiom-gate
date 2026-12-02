#![forbid(unsafe_code)]

pub mod ecs_streaming;
pub mod eval;
pub mod heap;
pub mod region;
pub mod telemetry;
pub mod value;

pub use ecs_streaming::{
    ChunkCoord, ChunkEntityHandle, ChunkSlot, EcsStreamError, EntityMigration, EntityPose,
    EntitySpawn, Frustum2D, KinematicsReport, StreamWindowDiff, StreamerConfig,
    StreamingTelemetry, WorldChunkStreamer,
};
pub use eval::{EvalError, Frame, WasiRuntimeHooks, WireInterpreter};
pub use heap::{
    parse_strict_u64_str, validate_utf8_rfc3629, CellSlot, FbipHeap, HeapAddr, HeapError,
    ReuseToken, StrHandle, StrSlot, StrSlotState, VecHandle, VecSlot, VecSlotState,
    DEFAULT_MAX_STR_BYTES, DEFAULT_MAX_VEC_CAPACITY,
};
pub use region::{
    ArenaSlice, LinearRegion, OomError, RegionError, RegionMark, StaleHandleError,
};
pub use telemetry::MemoryTelemetry;
pub use value::RuntimeValue;
