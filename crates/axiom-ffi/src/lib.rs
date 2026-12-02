#![forbid(unsafe_code)]

//! WASI 0.2 / WIT Sandboxed Foreign Function Interface for AXIOM (`crates/axiom-ffi`).
//!
//! Enforces:
//! - Pure-Rust WebAssembly linear-memory isolation via `wasmi 2.0.0`.
//! - Unforgeable capability gating via `CapFFI<interface>` (`CapFfiToken`).
//! - Tier 0 effect row authorization (`[ffi]` or `[ffi.<interface>]`).
//! - Dynamic ingress/egress slice bounds, memory alignment, and shape sanitization.
//! - Deterministic fuel metering and clean guest trap containment without host crash.

pub mod capability;
pub mod error;
pub mod sanitizer;
pub mod sandbox;
pub mod value;
pub mod wasi_policy;
pub mod wit;

pub use capability::{CapFfi, CapFfiToken, FfiCapabilityGate};
pub use error::FfiError;
pub use sanitizer::{
    EgressSanitizer, IngressSanitizer, MatrixSanitizer, MemorySanitizer, SanitizerError,
    DEFAULT_MAX_BUFFER_BYTES,
};
pub use sandbox::{
    LinkedModuleSpec, SandboxedInstance, SandboxConfig, SandboxExecutionStats, SandboxStoreData,
    WasmMemory32, WitHost, ERR_GUEST_OUTPUT_BUFFER_TOO_SMALL,
};
pub use value::FfiValue;
pub use wasi_policy::{
    is_private_or_internal_ip, AllowedHttpRoute, CapabilitySandboxPolicy, HttpResponse,
    SandboxPolicyError, SecretHeaderBinding, WasiCapabilityHost, CAP_CLOCK, CAP_FS_READ,
    CAP_FS_WRITE, CAP_IO, CAP_NET_HTTP, DEFAULT_HTTP_TIMEOUT_MS, DEFAULT_MAX_FILE_BYTES,
    DEFAULT_MAX_FS_OPS, DEFAULT_MAX_HTTP_REDIRECTS, DEFAULT_MAX_HTTP_REQUESTS,
    DEFAULT_MAX_HTTP_RESPONSE_BYTES, DEFAULT_MAX_STDIO_BYTES, DEFAULT_MAX_TOTAL_WRITTEN_BYTES,
    HARD_MAX_FILE_BYTES, HARD_MAX_HTTP_RESPONSE_BYTES, HARD_MAX_HTTP_TIMEOUT_MS,
};
pub use wasmi::{Val as WasmVal, ValType as WasmValType};
pub use wit::{
    WitEnum, WitField, WitFlags, WitFunction, WitInterface, WitPackage, WitParam, WitParser,
    WitRecord, WitResult, WitType, WitTypeDef, WitVariant, WitVariantCase, WitWorld, WitWorldItem,
};
