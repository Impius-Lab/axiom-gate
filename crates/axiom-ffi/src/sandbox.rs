#![forbid(unsafe_code)]

//! Pure-Rust WebAssembly linear-memory sandbox and deterministic fuel metering engine.
//!
//! Enforces:
//! - Strict `#![forbid(unsafe_code)]` with 100% safe-Rust memory isolation.
//! - Bounds-checked linear memory (`WasmMemory32`) with zero host pointer sharing.
//! - Deterministic fuel metering and clean trap containment via `wasmi 2.0.0`.
//! - Fault containment: out-of-bounds, divide-by-zero, unreachable, and gas exhaustion
//!   never crash or panic the host process.

use std::time::{Duration, Instant};
use wasmi::{
    AsContext, AsContextMut, Caller, Config, Engine, Instance, Linker, Memory, Module, Store,
    StoreLimits, StoreLimitsBuilder, TrapCode, Val,
};

use crate::capability::CapFfiToken;
use crate::error::FfiError;
use crate::sanitizer::{MemorySanitizer, SanitizerError, DEFAULT_MAX_BUFFER_BYTES};
pub use crate::wasi_policy::{
    CapabilitySandboxPolicy, HttpResponse, SandboxPolicyError, WasiCapabilityHost,
};

/// Default base offset for host-managed fallback bump allocations (page 1 = 64 KiB).
pub const DEFAULT_BUMP_ALLOC_BASE: u32 = 65536;

/// Upper bound on fuel allocated to a single untrusted `axiom_guest_alloc` call (`SWM-039`).
pub const MAX_GUEST_ALLOC_FUEL: u64 = 100_000;

/// Bounded Windows execution stack for `wasmi` calls: `16 MiB` in release
/// builds, `64 MiB` in unoptimized debug builds (where `wasmi 2.0` interpreter
/// frames are larger on long loops).
#[cfg(windows)]
const WINDOWS_WASM_EXEC_STACK_BYTES: usize = if cfg!(debug_assertions) {
    64 * 1024 * 1024
} else {
    16 * 1024 * 1024
};

fn with_wasm_exec_stack<R: Send>(f: impl FnOnce() -> R + Send) -> R {
    #[cfg(windows)]
    {
        use std::cell::Cell;
        thread_local! {
            static ON_WASM_STACK: Cell<bool> = const { Cell::new(false) };
        }
        if ON_WASM_STACK.with(Cell::get)
            || matches!(
                std::thread::current().name(),
                Some("axiom-selfhost-wasmi" | "axiom-ffi-wasm")
            )
        {
            return f();
        }
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .name("axiom-ffi-wasm".to_string())
                .stack_size(WINDOWS_WASM_EXEC_STACK_BYTES)
                .spawn_scoped(s, || {
                    ON_WASM_STACK.with(|flag| flag.set(true));
                    f()
                })
                .expect("Failed to spawn bounded Wasm execution thread")
                .join()
                .expect("Wasm execution thread panicked")
        })
    }
    #[cfg(not(windows))]
    {
        f()
    }
}

/// Configuration parameters for the WebAssembly sandbox.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SandboxConfig {
    /// Initial linear memory pages allocated (1 page = 64 KiB).
    pub min_memory_pages: u32,
    /// Maximum linear memory pages permitted (e.g. 64 pages = 4 MiB).
    pub max_memory_pages: u32,
    /// Default fuel allocated per invocation if unspecified.
    pub default_fuel: u64,
    /// Hard cap on fuel allocated per invocation.
    pub max_fuel: u64,
    /// Maximum buffer size for ingress/egress copies (default 16 MiB).
    pub max_buffer_bytes: usize,
}

impl Default for SandboxConfig {
    fn default() -> Self {
        Self {
            min_memory_pages: 1,      // 64 KiB
            max_memory_pages: 64,     // 4 MiB
            default_fuel: 1_000_000,  // 1M fuel units
            max_fuel: 100_000_000,    // 100M fuel units
            max_buffer_bytes: DEFAULT_MAX_BUFFER_BYTES,
        }
    }
}

/// Telemetry and resource accounting recorded for a sandboxed execution.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SandboxExecutionStats {
    /// Fuel units allocated at invocation start.
    pub fuel_allocated: u64,
    /// Fuel units consumed during execution.
    pub fuel_consumed: u64,
    /// Fuel units remaining upon return.
    pub fuel_remaining: u64,
    /// Number of 64 KiB linear memory pages currently allocated.
    pub memory_pages_used: u64,
    /// Wall-clock elapsed duration.
    pub elapsed_duration: Duration,
}

#[derive(Debug, Clone)]
struct PendingHostOutput {
    op: &'static str,
    key: String,
    payload: String,
}

/// Host state stored inside `wasmi::Store`.
#[derive(Debug)]
pub struct SandboxStoreData {
    pub limits: StoreLimits,
    pub bump_alloc_base: u32,
    pub bump_alloc_offset: u32,
    pub wasi_host: WasiCapabilityHost,
    pending_output: Option<PendingHostOutput>,
}

const AXIOM_WASI_HOST_MODULE: &str = "axiom_wasi";
/// Sentinel negative status code returned by `axiom_wasi` host imports when a host
/// response exceeds the guest-supplied output buffer capacity (`AG-24`).
/// Distinct from `SandboxPolicyError::PrivateIpBlocked` (`16`).
pub const ERR_GUEST_OUTPUT_BUFFER_TOO_SMALL: i64 = -100;

const HOST_FUEL_CLOCK: u64 = 100;
const HOST_FUEL_IO_BASE: u64 = 200;
const HOST_FUEL_FS_READ_BASE: u64 = 1_000;
const HOST_FUEL_FS_WRITE_BASE: u64 = 2_000;
const HOST_FUEL_HTTP_BASE: u64 = 10_000;

fn consume_host_fuel(
    caller: &mut Caller<'_, SandboxStoreData>,
    units: u64,
) -> Result<(), wasmi::Error> {
    let cost = units.max(1);
    let remaining = caller.as_context().get_fuel().unwrap_or(0);
    if remaining < cost {
        let _ = caller.as_context_mut().set_fuel(0);
        return Err(wasmi::Error::from(TrapCode::OutOfFuel));
    }
    caller
        .as_context_mut()
        .set_fuel(remaining - cost)
        .map_err(|_| wasmi::Error::from(TrapCode::OutOfFuel))
}

fn try_serve_pending_output(
    caller: &mut Caller<'_, SandboxStoreData>,
    op: &'static str,
    key: &str,
    out_ptr: i32,
    out_cap: i32,
) -> Result<Option<i64>, wasmi::Error> {
    let matches = caller
        .data()
        .pending_output
        .as_ref()
        .is_some_and(|p| p.op == op && p.key == key);
    if !matches {
        caller.data_mut().pending_output = None;
        return Ok(None);
    }
    if out_ptr < 0 || out_cap < 0 {
        return Err(wasmi::Error::new(
            "axiom_wasi: negative guest output pointer or capacity",
        ));
    }
    let payload_len = caller
        .data()
        .pending_output
        .as_ref()
        .map(|p| p.payload.len())
        .unwrap_or(0);
    if payload_len > out_cap as usize {
        return Ok(Some(ERR_GUEST_OUTPUT_BUFFER_TOO_SMALL));
    }
    let pending = caller.data_mut().pending_output.take().unwrap();
    let written = write_guest_utf8(caller, out_ptr, out_cap, &pending.payload)?;
    Ok(Some(written))
}

fn write_or_cache_guest_output(
    caller: &mut Caller<'_, SandboxStoreData>,
    op: &'static str,
    key: String,
    out_ptr: i32,
    out_cap: i32,
    text: String,
) -> Result<i64, wasmi::Error> {
    consume_host_fuel(caller, text.len() as u64)?;
    let res = write_guest_utf8(caller, out_ptr, out_cap, &text)?;
    if res == ERR_GUEST_OUTPUT_BUFFER_TOO_SMALL {
        caller.data_mut().pending_output = Some(PendingHostOutput {
            op,
            key,
            payload: text,
        });
    }
    Ok(res)
}

fn read_guest_utf8(
    caller: &Caller<'_, SandboxStoreData>,
    ptr: i32,
    len: i32,
) -> Result<String, wasmi::Error> {
    if ptr < 0 || len < 0 {
        return Err(wasmi::Error::new("axiom_wasi: negative guest pointer or length"));
    }
    let Some(mem) = caller.get_export("memory").and_then(|e| e.into_memory()) else {
        return Err(wasmi::Error::new("axiom_wasi: guest does not export 'memory'"));
    };
    let start = ptr as usize;
    let byte_len = len as usize;
    let end = start
        .checked_add(byte_len)
        .ok_or_else(|| wasmi::Error::new("axiom_wasi: guest slice overflow"))?;
    let data = mem.data(caller);
    if end > data.len() {
        return Err(wasmi::Error::new("axiom_wasi: guest read out of bounds"));
    }
    std::str::from_utf8(&data[start..end])
        .map(str::to_string)
        .map_err(|_| wasmi::Error::new("axiom_wasi: invalid UTF-8 in guest string"))
}

fn write_guest_utf8(
    caller: &mut Caller<'_, SandboxStoreData>,
    out_ptr: i32,
    out_cap: i32,
    text: &str,
) -> Result<i64, wasmi::Error> {
    if out_ptr < 0 || out_cap < 0 {
        return Err(wasmi::Error::new("axiom_wasi: negative guest output pointer or capacity"));
    }
    let bytes = text.as_bytes();
    if bytes.len() > out_cap as usize {
        return Ok(ERR_GUEST_OUTPUT_BUFFER_TOO_SMALL);
    }
    let Some(mem) = caller.get_export("memory").and_then(|e| e.into_memory()) else {
        return Err(wasmi::Error::new("axiom_wasi: guest does not export 'memory'"));
    };
    let start = out_ptr as usize;
    let end = start
        .checked_add(bytes.len())
        .ok_or_else(|| wasmi::Error::new("axiom_wasi: guest write slice overflow"))?;
    let data = mem.data_mut(caller);
    if end > data.len() {
        return Err(wasmi::Error::new("axiom_wasi: guest write out of bounds"));
    }
    data[start..end].copy_from_slice(bytes);
    Ok(bytes.len() as i64)
}

fn map_wasi_policy_result_i64(res: Result<u64, SandboxPolicyError>) -> Result<i64, wasmi::Error> {
    match res {
        Ok(val) => Ok(val as i64),
        Err(SandboxPolicyError::UnauthorizedCapability { capability }) => Err(wasmi::Error::new(
            format!("E0302_UNAUTHORIZED_CAPABILITY:{capability}"),
        )),
        Err(err) => Ok(-(err.error_code() as i64)),
    }
}

fn register_axiom_wasi_host_imports(
    linker: &mut Linker<SandboxStoreData>,
) -> Result<(), FfiError> {
    linker
        .func_wrap(
            AXIOM_WASI_HOST_MODULE,
            "clock_now_ms",
            |mut caller: Caller<'_, SandboxStoreData>| -> Result<i64, wasmi::Error> {
                consume_host_fuel(&mut caller, HOST_FUEL_CLOCK)?;
                map_wasi_policy_result_i64(caller.data_mut().wasi_host.clock_now_ms())
            },
        )
        .map_err(|e| FfiError::InstantiationError {
            message: format!("Failed to link axiom_wasi::clock_now_ms: {e}"),
        })?;

    linker
        .func_wrap(
            AXIOM_WASI_HOST_MODULE,
            "io_print",
            |mut caller: Caller<'_, SandboxStoreData>,
             ptr: i32,
             len: i32|
             -> Result<i64, wasmi::Error> {
                let msg = read_guest_utf8(&caller, ptr, len)?;
                consume_host_fuel(&mut caller, HOST_FUEL_IO_BASE.saturating_add(msg.len() as u64))?;
                map_wasi_policy_result_i64(caller.data_mut().wasi_host.io_print(&msg))
            },
        )
        .map_err(|e| FfiError::InstantiationError {
            message: format!("Failed to link axiom_wasi::io_print: {e}"),
        })?;

    linker
        .func_wrap(
            AXIOM_WASI_HOST_MODULE,
            "io_read_line",
            |mut caller: Caller<'_, SandboxStoreData>,
             out_ptr: i32,
             out_cap: i32|
             -> Result<i64, wasmi::Error> {
                if let Some(cached) =
                    try_serve_pending_output(&mut caller, "io_read_line", "", out_ptr, out_cap)?
                {
                    return Ok(cached);
                }
                consume_host_fuel(&mut caller, HOST_FUEL_IO_BASE)?;
                match caller.data_mut().wasi_host.io_read_line() {
                    Ok(line) => write_or_cache_guest_output(
                        &mut caller,
                        "io_read_line",
                        String::new(),
                        out_ptr,
                        out_cap,
                        line,
                    ),
                    Err(SandboxPolicyError::UnauthorizedCapability { capability }) => {
                        Err(wasmi::Error::new(format!(
                            "E0302_UNAUTHORIZED_CAPABILITY:{capability}"
                        )))
                    }
                    Err(err) => Ok(-(err.error_code() as i64)),
                }
            },
        )
        .map_err(|e| FfiError::InstantiationError {
            message: format!("Failed to link axiom_wasi::io_read_line: {e}"),
        })?;

    linker
        .func_wrap(
            AXIOM_WASI_HOST_MODULE,
            "fs_read_str",
            |mut caller: Caller<'_, SandboxStoreData>,
             path_ptr: i32,
             path_len: i32,
             out_ptr: i32,
             out_cap: i32|
             -> Result<i64, wasmi::Error> {
                let path = read_guest_utf8(&caller, path_ptr, path_len)?;
                if let Some(cached) =
                    try_serve_pending_output(&mut caller, "fs_read_str", &path, out_ptr, out_cap)?
                {
                    return Ok(cached);
                }
                consume_host_fuel(
                    &mut caller,
                    HOST_FUEL_FS_READ_BASE.saturating_add(path.len() as u64),
                )?;
                match caller.data_mut().wasi_host.fs_read_str(&path) {
                    Ok(content) => write_or_cache_guest_output(
                        &mut caller,
                        "fs_read_str",
                        path,
                        out_ptr,
                        out_cap,
                        content,
                    ),
                    Err(SandboxPolicyError::UnauthorizedCapability { capability }) => {
                        Err(wasmi::Error::new(format!(
                            "E0302_UNAUTHORIZED_CAPABILITY:{capability}"
                        )))
                    }
                    Err(err) => Ok(-(err.error_code() as i64)),
                }
            },
        )
        .map_err(|e| FfiError::InstantiationError {
            message: format!("Failed to link axiom_wasi::fs_read_str: {e}"),
        })?;

    linker
        .func_wrap(
            AXIOM_WASI_HOST_MODULE,
            "fs_write_str",
            |mut caller: Caller<'_, SandboxStoreData>,
             path_ptr: i32,
             path_len: i32,
             data_ptr: i32,
             data_len: i32|
             -> Result<i64, wasmi::Error> {
                caller.data_mut().pending_output = None;
                let path = read_guest_utf8(&caller, path_ptr, path_len)?;
                let payload = read_guest_utf8(&caller, data_ptr, data_len)?;
                consume_host_fuel(
                    &mut caller,
                    HOST_FUEL_FS_WRITE_BASE
                        .saturating_add(path.len() as u64)
                        .saturating_add(payload.len() as u64),
                )?;
                map_wasi_policy_result_i64(caller.data_mut().wasi_host.fs_write_str(&path, &payload))
            },
        )
        .map_err(|e| FfiError::InstantiationError {
            message: format!("Failed to link axiom_wasi::fs_write_str: {e}"),
        })?;

    linker
        .func_wrap(
            AXIOM_WASI_HOST_MODULE,
            "http_get",
            |mut caller: Caller<'_, SandboxStoreData>,
             url_ptr: i32,
             url_len: i32,
             out_ptr: i32,
             out_cap: i32|
             -> Result<i64, wasmi::Error> {
                let url = read_guest_utf8(&caller, url_ptr, url_len)?;
                if let Some(cached) =
                    try_serve_pending_output(&mut caller, "http_get", &url, out_ptr, out_cap)?
                {
                    return Ok(cached);
                }
                consume_host_fuel(
                    &mut caller,
                    HOST_FUEL_HTTP_BASE.saturating_add(url.len() as u64),
                )?;
                match caller.data_mut().wasi_host.http_get(&url) {
                    Ok(body) => write_or_cache_guest_output(
                        &mut caller,
                        "http_get",
                        url,
                        out_ptr,
                        out_cap,
                        body,
                    ),
                    Err(SandboxPolicyError::UnauthorizedCapability { capability }) => {
                        Err(wasmi::Error::new(format!(
                            "E0302_UNAUTHORIZED_CAPABILITY:{capability}"
                        )))
                    }
                    Err(err) => Ok(-(err.error_code() as i64)),
                }
            },
        )
        .map_err(|e| FfiError::InstantiationError {
            message: format!("Failed to link axiom_wasi::http_get: {e}"),
        })?;

    linker
        .func_wrap(
            AXIOM_WASI_HOST_MODULE,
            "http_post",
            |mut caller: Caller<'_, SandboxStoreData>,
             url_ptr: i32,
             url_len: i32,
             body_ptr: i32,
             body_len: i32,
             out_ptr: i32,
             out_cap: i32|
             -> Result<i64, wasmi::Error> {
                let url = read_guest_utf8(&caller, url_ptr, url_len)?;
                let body = read_guest_utf8(&caller, body_ptr, body_len)?;
                let cache_key = format!("{url}\0{body}");
                if let Some(cached) = try_serve_pending_output(
                    &mut caller,
                    "http_post",
                    &cache_key,
                    out_ptr,
                    out_cap,
                )? {
                    return Ok(cached);
                }
                consume_host_fuel(
                    &mut caller,
                    HOST_FUEL_HTTP_BASE
                        .saturating_add(url.len() as u64)
                        .saturating_add(body.len() as u64),
                )?;
                match caller.data_mut().wasi_host.http_post(&url, &body) {
                    Ok(resp) => write_or_cache_guest_output(
                        &mut caller,
                        "http_post",
                        cache_key,
                        out_ptr,
                        out_cap,
                        resp,
                    ),
                    Err(SandboxPolicyError::UnauthorizedCapability { capability }) => {
                        Err(wasmi::Error::new(format!(
                            "E0302_UNAUTHORIZED_CAPABILITY:{capability}"
                        )))
                    }
                    Err(err) => Ok(-(err.error_code() as i64)),
                }
            },
        )
        .map_err(|e| FfiError::InstantiationError {
            message: format!("Failed to link axiom_wasi::http_post: {e}"),
        })?;

    Ok(())
}

/// Specification for a linked WebAssembly dependency module and its optional Tier 3 PCC bundle.
#[derive(Debug, Clone)]
pub struct LinkedModuleSpec<'a> {
    pub module_name: &'a str,
    pub wasm_bytes: &'a [u8],
    pub pcc_bundle_json: Option<&'a str>,
}

/// Safe abstraction for 32-bit WebAssembly linear memory.
#[derive(Debug, Clone, Copy)]
pub struct WasmMemory32 {
    memory: Memory,
    max_pages: u32,
}

impl WasmMemory32 {
    pub fn new(memory: Memory, max_pages: u32) -> Self {
        Self { memory, max_pages }
    }

    pub fn raw_memory(&self) -> Memory {
        self.memory
    }

    pub fn max_pages(&self) -> u32 {
        self.max_pages
    }

    pub fn page_count<T>(&self, ctx: impl AsContext<Data = T>) -> u64 {
        self.memory.size(ctx)
    }

    pub fn byte_size<T>(&self, ctx: impl AsContext<Data = T>) -> usize {
        self.memory.data_size(ctx)
    }

    pub fn check_bounds<T>(
        &self,
        ctx: impl AsContext<Data = T>,
        offset: u32,
        len: usize,
    ) -> Result<(), FfiError> {
        let memory_size = self.byte_size(&ctx);
        let end_offset = (offset as usize)
            .checked_add(len)
            .ok_or_else(|| FfiError::SanitizerViolation {
                message: format!("Memory range overflow: offset {offset} + len {len}"),
            })?;
        if end_offset > memory_size {
            return Err(FfiError::SanitizerViolation {
                message: format!(
                    "Out-of-bounds memory access: [{offset}..{end_offset}) exceeds memory size {memory_size}"
                ),
            });
        }
        Ok(())
    }

    pub fn read_bytes<T>(
        &self,
        ctx: impl AsContext<Data = T>,
        offset: u32,
        len: usize,
    ) -> Result<Vec<u8>, FfiError> {
        self.check_bounds(&ctx, offset, len)?;
        let mut buffer = vec![0u8; len];
        self.memory
            .read(&ctx, offset as usize, &mut buffer)
            .map_err(|e| FfiError::MemoryError {
                message: format!("Memory read failed: {e}"),
            })?;
        Ok(buffer)
    }

    pub fn write_bytes<T>(
        &self,
        mut ctx: impl AsContextMut<Data = T>,
        offset: u32,
        data: &[u8],
    ) -> Result<(), FfiError> {
        self.check_bounds(&ctx, offset, data.len())?;
        self.memory
            .write(&mut ctx, offset as usize, data)
            .map_err(|e| FfiError::MemoryError {
                message: format!("Memory write failed: {e}"),
            })?;
        Ok(())
    }

    pub fn read_u32<T>(&self, ctx: impl AsContext<Data = T>, offset: u32) -> Result<u32, FfiError> {
        if !(offset as usize).is_multiple_of(std::mem::align_of::<u32>()) {
            return Err(SanitizerError::MisalignedPointer {
                ptr: offset,
                required_alignment: std::mem::align_of::<u32>(),
            }
            .into());
        }
        let bytes = self.read_bytes(ctx, offset, 4)?;
        Ok(u32::from_le_bytes(bytes.try_into().map_err(|_| {
            FfiError::SanitizerViolation {
                message: "Failed to convert 4 bytes to u32".into(),
            }
        })?))
    }

    pub fn write_u32<T>(
        &self,
        ctx: impl AsContextMut<Data = T>,
        offset: u32,
        val: u32,
    ) -> Result<(), FfiError> {
        if !(offset as usize).is_multiple_of(std::mem::align_of::<u32>()) {
            return Err(SanitizerError::MisalignedPointer {
                ptr: offset,
                required_alignment: std::mem::align_of::<u32>(),
            }
            .into());
        }
        self.write_bytes(ctx, offset, &val.to_le_bytes())
    }

    pub fn read_i32<T>(&self, ctx: impl AsContext<Data = T>, offset: u32) -> Result<i32, FfiError> {
        if !(offset as usize).is_multiple_of(std::mem::align_of::<i32>()) {
            return Err(SanitizerError::MisalignedPointer {
                ptr: offset,
                required_alignment: std::mem::align_of::<i32>(),
            }
            .into());
        }
        let bytes = self.read_bytes(ctx, offset, 4)?;
        Ok(i32::from_le_bytes(bytes.try_into().map_err(|_| {
            FfiError::SanitizerViolation {
                message: "Failed to convert 4 bytes to i32".into(),
            }
        })?))
    }

    pub fn write_i32<T>(
        &self,
        ctx: impl AsContextMut<Data = T>,
        offset: u32,
        val: i32,
    ) -> Result<(), FfiError> {
        if !(offset as usize).is_multiple_of(std::mem::align_of::<i32>()) {
            return Err(SanitizerError::MisalignedPointer {
                ptr: offset,
                required_alignment: std::mem::align_of::<i32>(),
            }
            .into());
        }
        self.write_bytes(ctx, offset, &val.to_le_bytes())
    }

    pub fn read_f64<T>(&self, ctx: impl AsContext<Data = T>, offset: u32) -> Result<f64, FfiError> {
        if !(offset as usize).is_multiple_of(std::mem::align_of::<f64>()) {
            return Err(SanitizerError::MisalignedPointer {
                ptr: offset,
                required_alignment: std::mem::align_of::<f64>(),
            }
            .into());
        }
        let bytes = self.read_bytes(ctx, offset, 8)?;
        Ok(f64::from_le_bytes(bytes.try_into().map_err(|_| {
            FfiError::SanitizerViolation {
                message: "Failed to convert 8 bytes to f64".into(),
            }
        })?))
    }

    pub fn write_f64<T>(
        &self,
        ctx: impl AsContextMut<Data = T>,
        offset: u32,
        val: f64,
    ) -> Result<(), FfiError> {
        if !(offset as usize).is_multiple_of(std::mem::align_of::<f64>()) {
            return Err(SanitizerError::MisalignedPointer {
                ptr: offset,
                required_alignment: std::mem::align_of::<f64>(),
            }
            .into());
        }
        self.write_bytes(ctx, offset, &val.to_le_bytes())
    }

    pub fn read_f64_slice<T>(
        &self,
        ctx: impl AsContext<Data = T>,
        offset: u32,
        count: usize,
    ) -> Result<Vec<f64>, FfiError> {
        if !(offset as usize).is_multiple_of(std::mem::align_of::<f64>()) {
            return Err(SanitizerError::MisalignedPointer {
                ptr: offset,
                required_alignment: std::mem::align_of::<f64>(),
            }
            .into());
        }
        let byte_len = count
            .checked_mul(8)
            .ok_or_else(|| FfiError::SanitizerViolation {
                message: "f64 slice byte count overflow".into(),
            })?;
        let bytes = self.read_bytes(ctx, offset, byte_len)?;
        let mut result = Vec::with_capacity(count);
        for &chunk in bytes.as_chunks::<8>().0 {
            result.push(f64::from_le_bytes(chunk));
        }
        Ok(result)
    }

    pub fn write_f64_slice<T>(
        &self,
        ctx: impl AsContextMut<Data = T>,
        offset: u32,
        data: &[f64],
    ) -> Result<(), FfiError> {
        if !(offset as usize).is_multiple_of(std::mem::align_of::<f64>()) {
            return Err(SanitizerError::MisalignedPointer {
                ptr: offset,
                required_alignment: std::mem::align_of::<f64>(),
            }
            .into());
        }
        let byte_len = data
            .len()
            .checked_mul(8)
            .ok_or_else(|| FfiError::SanitizerViolation {
                message: "f64 slice byte count overflow".into(),
            })?;
        self.check_bounds(&ctx, offset, byte_len)?;
        let mut bytes = Vec::with_capacity(byte_len);
        for &val in data {
            bytes.extend_from_slice(&val.to_le_bytes());
        }
        self.write_bytes(ctx, offset, &bytes)
    }

    pub fn read_string<T>(
        &self,
        ctx: impl AsContext<Data = T>,
        offset: u32,
        len: u32,
    ) -> Result<String, FfiError> {
        let bytes = self.read_bytes(ctx, offset, len as usize)?;
        std::str::from_utf8(&bytes)
            .map(|s| s.to_string())
            .map_err(|e| FfiError::SanitizerViolation {
                message: format!("Invalid UTF-8 at offset {offset}: {e}"),
            })
    }

    pub fn write_string<T>(
        &self,
        ctx: impl AsContextMut<Data = T>,
        offset: u32,
        s: &str,
    ) -> Result<(), FfiError> {
        self.write_bytes(ctx, offset, s.as_bytes())
    }
}

/// An instantiated, isolated WebAssembly sandbox.
pub struct SandboxedInstance {
    pub store: Store<SandboxStoreData>,
    pub instance: Instance,
    pub memory: Option<WasmMemory32>,
    pub config: SandboxConfig,
}

impl SandboxedInstance {
    pub fn memory(&self) -> Option<WasmMemory32> {
        self.memory
    }

    /// Returns a shared reference to the WASI 0.2 capability host bound to this instance.
    pub fn wasi_host(&self) -> &WasiCapabilityHost {
        &self.store.data().wasi_host
    }

    /// Returns a mutable reference to the WASI 0.2 capability host bound to this instance.
    pub fn wasi_host_mut(&mut self) -> &mut WasiCapabilityHost {
        &mut self.store.data_mut().wasi_host
    }

    /// Resets the host-managed fallback bump allocator offset back to `bump_alloc_base`
    /// so repeated FFI invocations reclaim scratch linear memory (`SWM-039`).
    pub fn reset_bump_allocator(&mut self) {
        let base = self.store.data().bump_alloc_base;
        self.store.data_mut().bump_alloc_offset = base;
    }

    /// Allocates memory inside the guest sandbox.
    ///
    /// Enforces `size <= max_buffer_bytes`, power-of-two `align`, checked `i32`/`u32`
    /// conversions, bounded allocator fuel, and returned pointer alignment & bounds (`SWM-039`).
    pub fn guest_alloc(&mut self, size: usize, align: usize) -> Result<u32, FfiError> {
        let align = align.max(1);
        if !align.is_power_of_two() {
            return Err(FfiError::SanitizerViolation {
                message: format!("Guest allocation alignment {align} must be a power of two"),
            });
        }

        if size > self.config.max_buffer_bytes {
            return Err(SanitizerError::BufferCapacityExceeded {
                requested_bytes: size,
                max_allowed_bytes: self.config.max_buffer_bytes,
            }
            .into());
        }

        let size_u32 = u32::try_from(size).map_err(|_| FfiError::SanitizerViolation {
            message: format!("Guest allocation size {size} overflows u32"),
        })?;
        let size_i32 = i32::try_from(size).map_err(|_| FfiError::SanitizerViolation {
            message: format!("Guest allocation size {size} overflows Wasm i32"),
        })?;
        let align_u32 = u32::try_from(align).map_err(|_| FfiError::SanitizerViolation {
            message: format!("Guest allocation alignment {align} overflows u32"),
        })?;
        let align_i32 = i32::try_from(align).map_err(|_| FfiError::SanitizerViolation {
            message: format!("Guest allocation alignment {align} overflows Wasm i32"),
        })?;

        if let Some(alloc_func) = self.instance.get_func(&self.store, "axiom_guest_alloc") {
            let alloc_budget = self
                .config
                .default_fuel
                .min(self.config.max_fuel)
                .min(MAX_GUEST_ALLOC_FUEL);
            let prior_fuel = self.store.get_fuel().ok();
            self.store
                .set_fuel(alloc_budget)
                .map_err(|e| FfiError::InstantiationError {
                    message: format!("Failed to set guest allocator fuel: {e}"),
                })?;

            let fn_ty = alloc_func.ty(&self.store);
            let mut results = [Val::I32(0)];
            let call_res = if fn_ty.params().len() == 2 {
                alloc_func.call(
                    &mut self.store,
                    &[Val::I32(size_i32), Val::I32(align_i32)],
                    &mut results,
                )
            } else {
                alloc_func.call(&mut self.store, &[Val::I32(size_i32)], &mut results)
            };
            if let Err(e) = call_res {
                return Err(self.handle_trap(e, alloc_budget));
            }
            let alloc_remaining = self.store.get_fuel().unwrap_or(0);
            let alloc_consumed = alloc_budget.saturating_sub(alloc_remaining);
            if let Some(prev) = prior_fuel {
                let _ = self.store.set_fuel(prev.saturating_sub(alloc_consumed));
            }

            let raw_ptr = results[0].i32().ok_or_else(|| FfiError::SanitizerViolation {
                message: "axiom_guest_alloc did not return i32".into(),
            })?;
            if raw_ptr < 0 {
                return Err(FfiError::SanitizerViolation {
                    message: format!(
                        "axiom_guest_alloc returned negative pointer {raw_ptr}"
                    ),
                });
            }
            let ptr = raw_ptr as u32;
            if !(ptr as usize).is_multiple_of(align) {
                return Err(SanitizerError::MisalignedPointer {
                    ptr,
                    required_alignment: align,
                }
                .into());
            }
            let end_offset = ptr
                .checked_add(size_u32)
                .ok_or(SanitizerError::PointerOverflow {
                    ptr,
                    byte_len: size_u32,
                })?;
            if let Some(mem) = self.memory {
                let mem_size = mem.byte_size(&self.store);
                if (end_offset as usize) > mem_size {
                    return Err(SanitizerError::PointerOutOfBounds {
                        ptr,
                        byte_len: size_u32,
                        memory_size: mem_size,
                    }
                    .into());
                }
            }
            return Ok(ptr);
        }

        // Host bump allocation fallback
        let current_offset = self.store.data().bump_alloc_offset;
        let aligned_offset = (current_offset
            .checked_add(align_u32 - 1)
            .ok_or_else(|| FfiError::SanitizerViolation {
                message: "Allocation alignment calculation overflow".into(),
            })?)
            & !(align_u32 - 1);

        let new_offset = aligned_offset
            .checked_add(size_u32)
            .ok_or_else(|| FfiError::SanitizerViolation {
                message: "Allocation size overflow".into(),
            })?;

        // Check if linear memory expansion is required
        if let Some(mem) = self.memory {
            let current_bytes = mem.byte_size(&self.store);
            if (new_offset as usize) > current_bytes {
                let bytes_needed = (new_offset as usize) - current_bytes;
                let pages_needed = bytes_needed.div_ceil(65536) as u64;
                mem.raw_memory()
                    .grow(&mut self.store, pages_needed)
                    .map_err(|_| FfiError::GuestTrap {
                        trap_code: "GrowthOperationLimited".into(),
                    })?;
            }
        }

        self.store.data_mut().bump_alloc_offset = new_offset;
        Ok(aligned_offset)
    }

    /// Invokes an exported WebAssembly function by name with fuel metering and trap containment.
    pub fn invoke(
        &mut self,
        func_name: &str,
        args: &[Val],
        fuel_budget: Option<u64>,
    ) -> Result<(Vec<Val>, SandboxExecutionStats), FfiError> {
        with_wasm_exec_stack(|| self.invoke_inner(func_name, args, fuel_budget))
    }

    fn invoke_inner(
        &mut self,
        func_name: &str,
        args: &[Val],
        fuel_budget: Option<u64>,
    ) -> Result<(Vec<Val>, SandboxExecutionStats), FfiError> {
        let func = self
            .instance
            .get_func(&self.store, func_name)
            .ok_or_else(|| FfiError::FunctionNotFound {
                interface: "sandbox".into(),
                function: func_name.into(),
            })?;

        let budget = fuel_budget
            .unwrap_or(self.config.default_fuel)
            .min(self.config.max_fuel);

        self.store.data_mut().pending_output = None;
        self.store.data_mut().wasi_host.reset_invocation_counters();

        self.store
            .set_fuel(budget)
            .map_err(|e| FfiError::InstantiationError {
                message: format!("Failed to set fuel: {e}"),
            })?;

        let func_type = func.ty(&self.store);
        let mut outputs: Vec<Val> = func_type
            .results()
            .iter()
            .map(|&ty| Val::default_for_ty(ty))
            .collect();

        let start_time = Instant::now();
        let call_res = func.call(&mut self.store, args, &mut outputs);
        let elapsed = start_time.elapsed();

        match call_res {
            Ok(()) => {
                let remaining = self.store.get_fuel().unwrap_or(0);
                let consumed = budget.saturating_sub(remaining);
                let pages_used = self
                    .memory
                    .map(|m| m.page_count(&self.store))
                    .unwrap_or(0);
                let stats = SandboxExecutionStats {
                    fuel_allocated: budget,
                    fuel_consumed: consumed,
                    fuel_remaining: remaining,
                    memory_pages_used: pages_used,
                    elapsed_duration: elapsed,
                };
                Ok((outputs, stats))
            }
            Err(error) => Err(self.handle_trap(error, budget)),
        }
    }

    /// Invokes an exported scalar WebAssembly function by parsing string arguments (`i32`/`u32`/`i64`/`u64`/`f32`/`f64`)
    /// against the exported function's Wasm parameter signature.
    pub fn invoke_scalar_strings(
        &mut self,
        func_name: &str,
        raw_args: &[String],
        fuel_budget: Option<u64>,
    ) -> Result<(Vec<crate::value::FfiValue>, SandboxExecutionStats), FfiError> {
        let func = self
            .instance
            .get_func(&self.store, func_name)
            .ok_or_else(|| FfiError::FunctionNotFound {
                interface: "sandbox".into(),
                function: func_name.into(),
            })?;
        let param_tys: Vec<wasmi::ValType> = func.ty(&self.store).params().to_vec();
        if raw_args.len() != param_tys.len() {
            return Err(FfiError::SanitizerViolation {
                message: format!(
                    "Function '{func_name}' expects {} arguments, got {}",
                    param_tys.len(),
                    raw_args.len()
                ),
            });
        }
        let mut wasm_args = Vec::with_capacity(param_tys.len());
        for (idx, (raw, ty)) in raw_args.iter().zip(param_tys.iter()).enumerate() {
            let trimmed = raw.trim();
            let val = match ty {
                wasmi::ValType::I32 => {
                    let parsed = if let Some(hex_s) = trimmed
                        .strip_prefix("0x")
                        .or_else(|| trimmed.strip_prefix("0X"))
                    {
                        u32::from_str_radix(hex_s, 16)
                            .map(|u| u as i32)
                            .map_err(|e| e.to_string())
                    } else if trimmed == "true" {
                        Ok(1)
                    } else if trimmed == "false" {
                        Ok(0)
                    } else {
                        trimmed
                            .parse::<i32>()
                            .or_else(|_| trimmed.parse::<u32>().map(|u| u as i32))
                            .map_err(|e| e.to_string())
                    }
                    .map_err(|e| FfiError::SanitizerViolation {
                        message: format!("Invalid i32/u32 argument #{idx} ('{trimmed}'): {e}"),
                    })?;
                    Val::I32(parsed)
                }
                wasmi::ValType::I64 => {
                    let parsed = if let Some(hex_s) = trimmed
                        .strip_prefix("0x")
                        .or_else(|| trimmed.strip_prefix("0X"))
                    {
                        u64::from_str_radix(hex_s, 16)
                            .map(|u| u as i64)
                            .map_err(|e| e.to_string())
                    } else if trimmed == "true" {
                        Ok(1)
                    } else if trimmed == "false" {
                        Ok(0)
                    } else {
                        trimmed
                            .parse::<i64>()
                            .or_else(|_| trimmed.parse::<u64>().map(|u| u as i64))
                            .map_err(|e| e.to_string())
                    }
                    .map_err(|e| FfiError::SanitizerViolation {
                        message: format!("Invalid i64/u64 argument #{idx} ('{trimmed}'): {e}"),
                    })?;
                    Val::I64(parsed)
                }
                wasmi::ValType::F32 => {
                    let parsed = trimmed.parse::<f32>().map_err(|e| FfiError::SanitizerViolation {
                        message: format!("Invalid f32 argument #{idx} ('{trimmed}'): {e}"),
                    })?;
                    Val::F32(parsed.into())
                }
                wasmi::ValType::F64 => {
                    let parsed = trimmed.parse::<f64>().map_err(|e| FfiError::SanitizerViolation {
                        message: format!("Invalid f64 argument #{idx} ('{trimmed}'): {e}"),
                    })?;
                    Val::F64(parsed.into())
                }
                other => {
                    return Err(FfiError::SanitizerViolation {
                        message: format!("Unsupported Wasm parameter type {other:?} at #{idx}"),
                    });
                }
            };
            wasm_args.push(val);
        }

        let (outs, stats) = self.invoke(func_name, &wasm_args, fuel_budget)?;
        let mut ffi_outs = Vec::with_capacity(outs.len());
        for out in outs {
            let fv = match out {
                Val::I32(v) => crate::value::FfiValue::I32(v),
                Val::I64(v) => crate::value::FfiValue::I64(v),
                Val::F32(v) => crate::value::FfiValue::F32(f32::from(v)),
                Val::F64(v) => crate::value::FfiValue::F64(f64::from(v)),
                other => {
                    return Err(FfiError::SanitizerViolation {
                        message: format!("Unsupported Wasm return type {other:?}"),
                    });
                }
            };
            ffi_outs.push(fv);
        }
        Ok((ffi_outs, stats))
    }

    fn call_slice_helper_reset(&mut self) -> Result<(), FfiError> {
        let Some(reset_fn) = self.instance.get_func(&self.store, "axiom_slice_reset") else {
            return Ok(());
        };
        let prior_fuel = self.store.get_fuel().ok();
        let helper_budget = self
            .config
            .default_fuel
            .min(self.config.max_fuel)
            .min(MAX_GUEST_ALLOC_FUEL);
        let _ = self.store.set_fuel(helper_budget);
        let res = reset_fn.call(&mut self.store, &[], &mut []);
        let rem = self.store.get_fuel().unwrap_or(0);
        let consumed = helper_budget.saturating_sub(rem);
        if let Some(prev) = prior_fuel {
            let _ = self.store.set_fuel(prev.saturating_sub(consumed));
        }
        res.map_err(|e| self.handle_trap(e, helper_budget))
    }

    fn call_slice_helper_alloc(&mut self, len: usize) -> Result<u64, FfiError> {
        let alloc_fn = self
            .instance
            .get_func(&self.store, "axiom_slice_alloc")
            .ok_or_else(|| FfiError::FunctionNotFound {
                interface: "sandbox".into(),
                function: "axiom_slice_alloc".into(),
            })?;
        let prior_fuel = self.store.get_fuel().ok();
        // Zeroing `len` words inside `axiom_slice_alloc` takes O(len) Wasm instructions.
        let needed_fuel = (len as u64).saturating_mul(16).saturating_add(MAX_GUEST_ALLOC_FUEL);
        let helper_budget = needed_fuel.min(self.config.max_fuel);
        self.store
            .set_fuel(helper_budget)
            .map_err(|e| FfiError::InstantiationError {
                message: format!("Failed to set slice allocator fuel: {e}"),
            })?;
        let mut out = [Val::I64(0)];
        let call_res = alloc_fn.call(&mut self.store, &[Val::I64(len as i64)], &mut out);
        let rem = self.store.get_fuel().unwrap_or(0);
        let consumed = helper_budget.saturating_sub(rem);
        if let Some(prev) = prior_fuel {
            let _ = self.store.set_fuel(prev.saturating_sub(consumed));
        }
        if let Err(e) = call_res {
            return Err(self.handle_trap(e, helper_budget));
        }
        let handle = out[0].i64().ok_or_else(|| FfiError::SanitizerViolation {
            message: "axiom_slice_alloc did not return i64 handle".into(),
        })? as u64;
        Ok(handle)
    }

    fn write_slice_words_to_guest(&mut self, handle: u64, words: &[u64]) -> Result<(), FfiError> {
        if words.is_empty() {
            return Ok(());
        }
        let word_off = (handle >> 32) as usize;
        let alloc_len = (handle & 0xFFFF_FFFF) as usize;
        if words.len() > alloc_len {
            return Err(FfiError::SanitizerViolation {
                message: format!(
                    "Slice upload length {} exceeds allocated handle length {alloc_len}",
                    words.len()
                ),
            });
        }
        if let Some(mem) = self.memory {
            let byte_off_usize = word_off
                .checked_mul(8)
                .ok_or_else(|| FfiError::SanitizerViolation {
                    message: "Slice word offset byte conversion overflow".into(),
                })?;
            let byte_off = u32::try_from(byte_off_usize).map_err(|_| {
                FfiError::SanitizerViolation {
                    message: "Slice byte offset overflows u32".into(),
                }
            })?;
            let byte_len = words
                .len()
                .checked_mul(8)
                .ok_or_else(|| FfiError::SanitizerViolation {
                    message: "Slice byte length overflow".into(),
                })?;
            let mut raw = Vec::with_capacity(byte_len);
            for &w in words {
                raw.extend_from_slice(&w.to_le_bytes());
            }
            return mem.write_bytes(&mut self.store, byte_off, &raw);
        }
        let write_fn = self
            .instance
            .get_func(&self.store, "axiom_slice_write_u64")
            .ok_or_else(|| FfiError::FunctionNotFound {
                interface: "sandbox".into(),
                function: "axiom_slice_write_u64".into(),
            })?;
        let helper_budget = (words.len() as u64)
            .saturating_mul(32)
            .saturating_add(MAX_GUEST_ALLOC_FUEL)
            .min(self.config.max_fuel);
        let _ = self.store.set_fuel(helper_budget);
        for (idx, &w) in words.iter().enumerate() {
            write_fn
                .call(
                    &mut self.store,
                    &[
                        Val::I64(handle as i64),
                        Val::I64(idx as i64),
                        Val::I64(w as i64),
                    ],
                    &mut [],
                )
                .map_err(|e| self.handle_trap(e, helper_budget))?;
        }
        Ok(())
    }

    fn read_slice_words_from_guest(&mut self, handle: u64, len: usize) -> Result<Vec<u64>, FfiError> {
        if len == 0 {
            return Ok(Vec::new());
        }
        let word_off = (handle >> 32) as usize;
        if let Some(mem) = self.memory {
            let byte_off_usize = word_off
                .checked_mul(8)
                .ok_or_else(|| FfiError::SanitizerViolation {
                    message: "Slice word offset byte conversion overflow".into(),
                })?;
            let byte_off = u32::try_from(byte_off_usize).map_err(|_| {
                FfiError::SanitizerViolation {
                    message: "Slice byte offset overflows u32".into(),
                }
            })?;
            let byte_len = len
                .checked_mul(8)
                .ok_or_else(|| FfiError::SanitizerViolation {
                    message: "Slice byte length overflow".into(),
                })?;
            let raw = mem.read_bytes(&self.store, byte_off, byte_len)?;
            let mut out = Vec::with_capacity(len);
            for &chunk in raw.as_chunks::<8>().0 {
                out.push(u64::from_le_bytes(chunk));
            }
            return Ok(out);
        }
        let read_fn = self
            .instance
            .get_func(&self.store, "axiom_slice_read_u64")
            .ok_or_else(|| FfiError::FunctionNotFound {
                interface: "sandbox".into(),
                function: "axiom_slice_read_u64".into(),
            })?;
        let helper_budget = (len as u64)
            .saturating_mul(32)
            .saturating_add(MAX_GUEST_ALLOC_FUEL)
            .min(self.config.max_fuel);
        let _ = self.store.set_fuel(helper_budget);
        let mut out = Vec::with_capacity(len);
        let mut res = [Val::I64(0)];
        for idx in 0..len {
            read_fn
                .call(
                    &mut self.store,
                    &[Val::I64(handle as i64), Val::I64(idx as i64)],
                    &mut res,
                )
                .map_err(|e| self.handle_trap(e, helper_budget))?;
            out.push(res[0].i64().unwrap_or(0) as u64);
        }
        Ok(out)
    }

    /// Reads `field_count` 64-bit struct/enum payload slots starting past the 8-byte RC header (`ptr + 8`)
    /// from guest linear memory.
    pub fn read_guest_struct_u64_fields(
        &self,
        ptr: i32,
        field_count: usize,
    ) -> Result<Vec<u64>, FfiError> {
        if ptr < 0 {
            return Err(FfiError::SanitizerViolation {
                message: format!("Negative guest struct pointer {ptr}"),
            });
        }
        let mem = self.memory.ok_or_else(|| FfiError::MemoryError {
            message: "Guest module does not export linear memory".into(),
        })?;
        let payload_off = (ptr as u32)
            .checked_add(8)
            .ok_or_else(|| FfiError::SanitizerViolation {
                message: "Guest struct pointer + 8 header overflow".into(),
            })?;
        let byte_len = field_count
            .checked_mul(8)
            .ok_or_else(|| FfiError::SanitizerViolation {
                message: "Guest struct field byte length overflow".into(),
            })?;
        let raw = mem.read_bytes(&self.store, payload_off, byte_len)?;
        let mut fields = Vec::with_capacity(field_count);
        for &chunk in raw.as_chunks::<8>().0 {
            fields.push(u64::from_le_bytes(chunk));
        }
        Ok(fields)
    }

    /// Invokes an exported WebAssembly function marshaling `FfiValue::Slice*` arguments via
    /// `axiom_slice_alloc` / linear memory, updating slice buffers in-place on return, and
    /// resetting the guest slice bump region (`axiom_slice_reset`) upon completion.
    pub fn invoke_with_slices(
        &mut self,
        func_name: &str,
        args: &mut [crate::value::FfiValue],
        fuel_budget: Option<u64>,
    ) -> Result<(Vec<crate::value::FfiValue>, SandboxExecutionStats), FfiError> {
        with_wasm_exec_stack(|| self.invoke_with_slices_inner(func_name, args, fuel_budget))
    }

    fn invoke_with_slices_inner(
        &mut self,
        func_name: &str,
        args: &mut [crate::value::FfiValue],
        fuel_budget: Option<u64>,
    ) -> Result<(Vec<crate::value::FfiValue>, SandboxExecutionStats), FfiError> {
        use crate::value::FfiValue;

        let func = self
            .instance
            .get_func(&self.store, func_name)
            .ok_or_else(|| FfiError::FunctionNotFound {
                interface: "sandbox".into(),
                function: func_name.into(),
            })?;
        let param_tys: Vec<wasmi::ValType> = func.ty(&self.store).params().to_vec();
        if args.len() != param_tys.len() {
            return Err(FfiError::SanitizerViolation {
                message: format!(
                    "Function '{func_name}' expects {} arguments, got {}",
                    param_tys.len(),
                    args.len()
                ),
            });
        }

        let has_slices = args.iter().any(FfiValue::is_slice);
        let sanitizer = MemorySanitizer::with_max_buffer(self.config.max_buffer_bytes);
        if has_slices {
            for arg in args.iter() {
                let slice_len = match arg {
                    FfiValue::SliceU64(v) => Some(v.len()),
                    FfiValue::SliceI64(v) => Some(v.len()),
                    FfiValue::SliceF64(v) => Some(v.len()),
                    FfiValue::SliceF32(v) => Some(v.len()),
                    FfiValue::SliceU8(v) => Some(v.len()),
                    _ => None,
                };
                if let Some(n) = slice_len {
                    let _ = sanitizer.validate_host_buffer_bytes(n, 8)?;
                }
            }
            self.call_slice_helper_reset()?;
        }

        let mut wasm_args = Vec::with_capacity(args.len());
        let mut allocated_slices: Vec<(usize, u64, usize)> = Vec::new();

        for (idx, (arg, p_ty)) in args.iter().zip(param_tys.iter()).enumerate() {
            match arg {
                FfiValue::SliceU64(vals) => {
                    let handle = self.call_slice_helper_alloc(vals.len())?;
                    self.write_slice_words_to_guest(handle, vals)?;
                    allocated_slices.push((idx, handle, vals.len()));
                    wasm_args.push(Val::I64(handle as i64));
                }
                FfiValue::SliceI64(vals) => {
                    let words: Vec<u64> = vals.iter().map(|&v| v as u64).collect();
                    let handle = self.call_slice_helper_alloc(words.len())?;
                    self.write_slice_words_to_guest(handle, &words)?;
                    allocated_slices.push((idx, handle, words.len()));
                    wasm_args.push(Val::I64(handle as i64));
                }
                FfiValue::SliceF64(vals) => {
                    let words: Vec<u64> = vals.iter().map(|&v| v.to_bits()).collect();
                    let handle = self.call_slice_helper_alloc(words.len())?;
                    self.write_slice_words_to_guest(handle, &words)?;
                    allocated_slices.push((idx, handle, words.len()));
                    wasm_args.push(Val::I64(handle as i64));
                }
                FfiValue::SliceF32(vals) => {
                    let words: Vec<u64> = vals.iter().map(|&v| v.to_bits() as u64).collect();
                    let handle = self.call_slice_helper_alloc(words.len())?;
                    self.write_slice_words_to_guest(handle, &words)?;
                    allocated_slices.push((idx, handle, words.len()));
                    wasm_args.push(Val::I64(handle as i64));
                }
                FfiValue::SliceU8(vals) => {
                    let words: Vec<u64> = vals.iter().map(|&v| v as u64).collect();
                    let handle = self.call_slice_helper_alloc(words.len())?;
                    self.write_slice_words_to_guest(handle, &words)?;
                    allocated_slices.push((idx, handle, words.len()));
                    wasm_args.push(Val::I64(handle as i64));
                }
                other => {
                    let wval = match p_ty {
                        wasmi::ValType::I32 => {
                            let i = match other {
                                FfiValue::Bool(b) => i32::from(*b),
                                FfiValue::U8(v) => *v as i32,
                                FfiValue::U16(v) => *v as i32,
                                FfiValue::U32(v) => *v as i32,
                                FfiValue::I8(v) => *v as i32,
                                FfiValue::I16(v) => *v as i32,
                                FfiValue::I32(v) => *v,
                                FfiValue::U64(v) => *v as i32,
                                FfiValue::I64(v) => *v as i32,
                                _ => {
                                    return Err(FfiError::TypeMismatch {
                                        param: format!("arg{idx}"),
                                        expected: "i32".into(),
                                        actual: format!("{other:?}"),
                                    });
                                }
                            };
                            Val::I32(i)
                        }
                        wasmi::ValType::I64 => {
                            let i = match other {
                                FfiValue::Bool(b) => i64::from(*b),
                                FfiValue::U8(v) => *v as i64,
                                FfiValue::U16(v) => *v as i64,
                                FfiValue::U32(v) => *v as i64,
                                FfiValue::U64(v) => *v as i64,
                                FfiValue::I8(v) => *v as i64,
                                FfiValue::I16(v) => *v as i64,
                                FfiValue::I32(v) => *v as i64,
                                FfiValue::I64(v) => *v,
                                _ => {
                                    return Err(FfiError::TypeMismatch {
                                        param: format!("arg{idx}"),
                                        expected: "i64".into(),
                                        actual: format!("{other:?}"),
                                    });
                                }
                            };
                            Val::I64(i)
                        }
                        wasmi::ValType::F32 => {
                            let f = other.as_f32().ok_or_else(|| FfiError::TypeMismatch {
                                param: format!("arg{idx}"),
                                expected: "f32".into(),
                                actual: format!("{other:?}"),
                            })?;
                            Val::F32(f.into())
                        }
                        wasmi::ValType::F64 => {
                            let f = other.as_f64().ok_or_else(|| FfiError::TypeMismatch {
                                param: format!("arg{idx}"),
                                expected: "f64".into(),
                                actual: format!("{other:?}"),
                            })?;
                            Val::F64(f.into())
                        }
                        unsupported => {
                            return Err(FfiError::SanitizerViolation {
                                message: format!(
                                    "Unsupported Wasm parameter type {unsupported:?} at #{idx}"
                                ),
                            });
                        }
                    };
                    wasm_args.push(wval);
                }
            }
        }

        let invoke_res = self.invoke(func_name, &wasm_args, fuel_budget);
        let (outs, stats) = match invoke_res {
            Ok(pair) => pair,
            Err(err) => {
                if has_slices {
                    let _ = self.call_slice_helper_reset();
                }
                return Err(err);
            }
        };

        for (idx, handle, len) in allocated_slices {
            let words = self.read_slice_words_from_guest(handle, len)?;
            match &mut args[idx] {
                FfiValue::SliceU64(dst) => {
                    dst.copy_from_slice(&words);
                }
                FfiValue::SliceI64(dst) => {
                    for (d, w) in dst.iter_mut().zip(words) {
                        *d = w as i64;
                    }
                }
                FfiValue::SliceF64(dst) => {
                    for (d, w) in dst.iter_mut().zip(words) {
                        *d = f64::from_bits(w);
                    }
                }
                FfiValue::SliceF32(dst) => {
                    for (d, w) in dst.iter_mut().zip(words) {
                        *d = f32::from_bits(w as u32);
                    }
                }
                FfiValue::SliceU8(dst) => {
                    for (d, w) in dst.iter_mut().zip(words) {
                        *d = (w & 0xFF) as u8;
                    }
                }
                _ => {}
            }
        }

        if has_slices {
            self.call_slice_helper_reset()?;
        }

        let mut ffi_outs = Vec::with_capacity(outs.len());
        for out in outs {
            let fv = match out {
                Val::I32(v) => FfiValue::I32(v),
                Val::I64(v) => FfiValue::I64(v),
                Val::F32(v) => FfiValue::F32(f32::from(v)),
                Val::F64(v) => FfiValue::F64(f64::from(v)),
                other => {
                    return Err(FfiError::SanitizerViolation {
                        message: format!("Unsupported Wasm return type {other:?}"),
                    });
                }
            };
            ffi_outs.push(fv);
        }
        Ok((ffi_outs, stats))
    }

    /// Maps traps and errors to structured `FfiError`.
    pub fn handle_trap(&self, error: wasmi::Error, budget: u64) -> FfiError {
        if let Some(SandboxPolicyError::UnauthorizedCapability { capability }) =
            self.store.data().wasi_host.last_error()
        {
            return FfiError::MissingCapability {
                interface: capability.clone(),
                required_capability: format!("Cap<\"{capability}\">"),
            };
        }
        if let Some(trap_code) = error.as_trap_code() {
            match trap_code {
                TrapCode::OutOfFuel => FfiError::FuelExhausted { gas_budget: budget },
                other => FfiError::GuestTrap {
                    trap_code: format!("{other:?}"),
                },
            }
        } else {
            let msg = error.to_string();
            if let Some(cap) = msg
                .split("E0302_UNAUTHORIZED_CAPABILITY:")
                .nth(1)
                .map(|s| s.split_whitespace().next().unwrap_or(s).trim())
            {
                return FfiError::MissingCapability {
                    interface: cap.to_string(),
                    required_capability: format!("Cap<\"{cap}\">"),
                };
            }
            if msg.contains("out of fuel") {
                FfiError::FuelExhausted { gas_budget: budget }
            } else if msg.contains("out of bounds") || msg.contains("MemoryOutOfBounds") {
                FfiError::GuestTrap {
                    trap_code: "MemoryOutOfBounds".into(),
                }
            } else {
                FfiError::GuestTrap { trap_code: msg }
            }
        }
    }
}

/// The top-level Foreign Function Interface Sandbox Host.
pub struct WitHost {
    engine: Engine,
    config: SandboxConfig,
    default_interface: String,
    capability_policy: CapabilitySandboxPolicy,
    initial_stdin_lines: Vec<String>,
    active_instance: Option<Box<SandboxedInstance>>,
    pcc_preverified: bool,
}

impl WitHost {
    /// Creates a new `WitHost` with fuel metering enabled, multi-memory disabled,
    /// and a default-deny WASI capability policy.
    pub fn new(config: SandboxConfig) -> Self {
        let mut wasmi_config = Config::default();
        wasmi_config.consume_fuel(true);
        wasmi_config.wasm_multi_memory(false);
        let engine = Engine::new(&wasmi_config);
        Self {
            engine,
            config,
            default_interface: "math-oracle".to_string(),
            capability_policy: CapabilitySandboxPolicy::deny_all(),
            initial_stdin_lines: Vec::new(),
            active_instance: None,
            pcc_preverified: false,
        }
    }

    /// Marks PCC bundles passed to `instantiate_linked` as already verified by the caller
    /// (e.g. AXIOM Gate Lock 2) so `instantiate_linked` skips a redundant second `verify_bundle`.
    /// Default is `false` (fail-closed) for all direct `axiom-ffi` callers.
    pub fn set_pcc_preverified(&mut self, preverified: bool) {
        self.pcc_preverified = preverified;
    }

    /// Builder-style helper configuring `pcc_preverified`.
    pub fn with_pcc_preverified(mut self, preverified: bool) -> Self {
        self.pcc_preverified = preverified;
        self
    }

    /// Configures the WASI 0.2 `CapabilitySandboxPolicy` enforced by `axiom_wasi` host imports.
    pub fn with_capability_policy(mut self, policy: CapabilitySandboxPolicy) -> Self {
        self.set_capability_policy(policy);
        self
    }

    /// Updates the WASI 0.2 `CapabilitySandboxPolicy` on this host and any active instance.
    pub fn set_capability_policy(&mut self, policy: CapabilitySandboxPolicy) {
        if let Some(inst) = self.active_instance.as_deref_mut() {
            inst.wasi_host_mut().set_policy(policy.clone());
        }
        self.capability_policy = policy;
    }

    /// Returns the governing WASI 0.2 `CapabilitySandboxPolicy`.
    pub fn capability_policy(&self) -> &CapabilitySandboxPolicy {
        &self.capability_policy
    }

    /// Seeds buffered stdin lines consumed by `axiom_wasi::io_read_line`.
    pub fn with_stdin_lines<I, S>(mut self, lines: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        let collected: Vec<String> = lines.into_iter().map(Into::into).collect();
        if let Some(inst) = self.active_instance.as_deref_mut() {
            inst.wasi_host_mut()
                .extend_stdin_lines(collected.iter().cloned());
        }
        self.initial_stdin_lines.extend(collected);
        self
    }

    /// Returns a shared reference to the active instance's `WasiCapabilityHost`, if instantiated.
    pub fn wasi_host(&self) -> Option<&WasiCapabilityHost> {
        self.active_instance.as_deref().map(SandboxedInstance::wasi_host)
    }

    /// Returns a mutable reference to the active instance's `WasiCapabilityHost`, if instantiated.
    pub fn wasi_host_mut(&mut self) -> Option<&mut WasiCapabilityHost> {
        self.active_instance
            .as_deref_mut()
            .map(SandboxedInstance::wasi_host_mut)
    }

    /// Returns buffered stdout messages captured from `axiom_wasi::io_print`.
    pub fn captured_stdout(&self) -> &[String] {
        self.wasi_host()
            .map(WasiCapabilityHost::captured_stdout)
            .unwrap_or(&[])
    }

    /// Drains and returns buffered stdout messages captured from `axiom_wasi::io_print`.
    pub fn take_captured_stdout(&mut self) -> Vec<String> {
        self.wasi_host_mut()
            .map(WasiCapabilityHost::take_captured_stdout)
            .unwrap_or_default()
    }

    fn build_wasi_host(&self) -> WasiCapabilityHost {
        let mut host = WasiCapabilityHost::new(self.capability_policy.clone());
        host.extend_stdin_lines(self.initial_stdin_lines.iter().cloned());
        host
    }

    /// Configures the WIT interface capability name enforced by default `call_*` helpers.
    pub fn with_interface(mut self, interface: impl Into<String>) -> Self {
        self.default_interface = interface.into();
        self
    }

    /// Updates the WIT interface capability name enforced by default `call_*` helpers.
    pub fn set_interface(&mut self, interface: impl Into<String>) {
        self.default_interface = interface.into();
    }

    /// Returns the configured WIT interface name.
    pub fn interface_name(&self) -> &str {
        &self.default_interface
    }

    /// Compiles a WebAssembly Text (`.wat`) string and creates an active sandboxed host.
    pub fn from_wat(wat_src: &str) -> Result<Self, FfiError> {
        with_wasm_exec_stack(|| {
            let wasm_bytes = wat::parse_str(wat_src).map_err(|e| FfiError::CompilationError {
                message: format!("WAT compilation failed: {e}"),
            })?;
            Self::from_wasm_bytes(&wasm_bytes)
        })
    }

    /// Compiles `.wat` with a specified fuel budget.
    pub fn from_wat_with_fuel(wat_src: &str, fuel: u64) -> Result<Self, FfiError> {
        with_wasm_exec_stack(|| {
            let wasm_bytes = wat::parse_str(wat_src).map_err(|e| FfiError::CompilationError {
                message: format!("WAT compilation failed: {e}"),
            })?;
            Self::from_wasm_bytes_with_fuel(&wasm_bytes, fuel)
        })
    }

    /// Instantiates a `WitHost` directly from compiled WebAssembly binary bytecode (`.wasm`).
    pub fn from_wasm_bytes(wasm_bytes: &[u8]) -> Result<Self, FfiError> {
        let mut host = Self::new(SandboxConfig::default());
        let instance = host.instantiate(wasm_bytes)?;
        host.active_instance = Some(Box::new(instance));
        Ok(host)
    }

    /// Instantiates a `WitHost` directly from binary `.wasm` bytecode with a specified fuel budget.
    pub fn from_wasm_bytes_with_fuel(wasm_bytes: &[u8], fuel: u64) -> Result<Self, FfiError> {
        let mut config = SandboxConfig::default();
        config.default_fuel = fuel;
        config.max_fuel = config.max_fuel.max(fuel);
        let mut host = Self::new(config);
        let mut instance = host.instantiate(wasm_bytes)?;
        let _ = instance.store.set_fuel(fuel);
        host.active_instance = Some(Box::new(instance));
        Ok(host)
    }

    /// Instantiates a `WitHost` directly from binary `.wasm` bytecode with a fuel budget and
    /// WASI 0.2 `CapabilitySandboxPolicy`.
    pub fn from_wasm_bytes_with_policy(
        wasm_bytes: &[u8],
        fuel: u64,
        policy: CapabilitySandboxPolicy,
    ) -> Result<Self, FfiError> {
        let mut config = SandboxConfig::default();
        config.default_fuel = fuel;
        config.max_fuel = config.max_fuel.max(fuel);
        let mut host = Self::new(config).with_capability_policy(policy);
        let mut instance = host.instantiate(wasm_bytes)?;
        let _ = instance.store.set_fuel(fuel);
        host.active_instance = Some(Box::new(instance));
        Ok(host)
    }

    /// Compiles `.wat` with a fuel budget and WASI 0.2 `CapabilitySandboxPolicy`.
    pub fn from_wat_with_policy(
        wat_src: &str,
        fuel: u64,
        policy: CapabilitySandboxPolicy,
    ) -> Result<Self, FfiError> {
        with_wasm_exec_stack(|| {
            let wasm_bytes = wat::parse_str(wat_src).map_err(|e| FfiError::CompilationError {
                message: format!("WAT compilation failed: {e}"),
            })?;
            Self::from_wasm_bytes_with_policy(&wasm_bytes, fuel, policy)
        })
    }

    /// Loads either a binary `.wasm` (`\0asm` magic) or UTF-8 `.wat` module with fuel metering.
    pub fn from_bytes_or_wat_with_fuel(raw_bytes: &[u8], fuel: u64) -> Result<Self, FfiError> {
        if raw_bytes.starts_with(b"\0asm") {
            Self::from_wasm_bytes_with_fuel(raw_bytes, fuel)
        } else {
            let wat_src = std::str::from_utf8(raw_bytes).map_err(|e| FfiError::CompilationError {
                message: format!("Invalid Wasm magic and non-UTF-8 WAT input: {e}"),
            })?;
            Self::from_wat_with_fuel(wat_src, fuel)
        }
    }

    fn compile_wasm_or_wat(&self, raw_bytes: &[u8]) -> Result<Module, FfiError> {
        if raw_bytes.starts_with(b"\0asm") {
            Module::new(&self.engine, raw_bytes).map_err(|e| FfiError::InstantiationError {
                message: format!("Wasm module compilation failed: {e}"),
            })
        } else if let Ok(wat_src) = std::str::from_utf8(raw_bytes) {
            let trimmed = wat_src.trim_start();
            if trimmed.starts_with('(') || trimmed.starts_with(';') {
                let compiled = wat::parse_str(wat_src).map_err(|e| FfiError::CompilationError {
                    message: format!("WAT compilation failed: {e}"),
                })?;
                Module::new(&self.engine, &compiled).map_err(|e| FfiError::InstantiationError {
                    message: format!("Wasm module compilation failed: {e}"),
                })
            } else {
                Module::new(&self.engine, raw_bytes).map_err(|e| FfiError::InstantiationError {
                    message: format!("Wasm module compilation failed: {e}"),
                })
            }
        } else {
            Module::new(&self.engine, raw_bytes).map_err(|e| FfiError::InstantiationError {
                message: format!("Wasm module compilation failed: {e}"),
            })
        }
    }

    fn verify_pre_link_pcc(
        module_label: &str,
        pcc_json: Option<&str>,
        require_pcc: bool,
        pcc_preverified: bool,
    ) -> Result<(), FfiError> {
        match (require_pcc, pcc_json) {
            (_, Some(bundle_str)) => {
                if pcc_preverified {
                    if bundle_str.trim().is_empty() {
                        return Err(FfiError::UntrustedModuleCertificate(format!(
                            "{module_label} preverified PCC bundle cannot be empty"
                        )));
                    }
                    return Ok(());
                }
                let report = axiom_tcb::verify_bundle(bundle_str).map_err(|e| {
                    FfiError::UntrustedModuleCertificate(format!(
                        "{module_label} PCC bundle rejected by TCB: {e}"
                    ))
                })?;
                if report.status != "VERIFIED" {
                    return Err(FfiError::UntrustedModuleCertificate(format!(
                        "{module_label} PCC bundle returned non-verified status '{}'",
                        report.status
                    )));
                }
                if require_pcc && report.trust_tier < 3 {
                    return Err(FfiError::UntrustedModuleCertificate(format!(
                        "{module_label} requires Tier 3 PCC bundle, found tier {}",
                        report.trust_tier
                    )));
                }
                Ok(())
            }
            (true, None) => Err(FfiError::UntrustedModuleCertificate(format!(
                "{module_label} missing required Tier 3 PCC certificate bundle"
            ))),
            (false, None) => Ok(()),
        }
    }

    /// Instantiates a multi-module WebAssembly dependency DAG inside a single shared fuel-metered
    /// `wasmi::Store<SandboxStoreData>`, gated by `< 1.5 ms` pre-link TCB PCC bundle verification.
    pub fn instantiate_linked(
        &self,
        root_wasm: &[u8],
        root_pcc_json: Option<&str>,
        deps: &[LinkedModuleSpec<'_>],
        require_pcc: bool,
    ) -> Result<SandboxedInstance, FfiError> {
        // 1. Pre-link TCB Proof-Carrying Code verification BEFORE compiling/instantiating any Wasm!
        for dep in deps {
            if dep.module_name.trim().is_empty() {
                return Err(FfiError::InstantiationError {
                    message: "Linked dependency module_name cannot be empty".into(),
                });
            }
            Self::verify_pre_link_pcc(
                &format!("dependency '{}'", dep.module_name),
                dep.pcc_bundle_json,
                require_pcc,
                self.pcc_preverified,
            )?;
        }
        Self::verify_pre_link_pcc(
            "root module",
            root_pcc_json,
            require_pcc,
            self.pcc_preverified,
        )?;

        // 2. Shared Store enforcing bounded StoreLimits and unified deterministic fuel metering
        let max_mem_bytes = (self.config.max_memory_pages as usize)
            .checked_mul(65536)
            .ok_or_else(|| FfiError::InstantiationError {
                message: "Sandbox max_memory_pages byte limit overflow".into(),
            })?;

        let store_limits = StoreLimitsBuilder::new()
            .memory_size(max_mem_bytes)
            .memories(1)
            .tables(2)
            .table_elements(10_000)
            .instances(16)
            .trap_on_grow_failure(true)
            .build();

        let mut store = Store::new(
            &self.engine,
            SandboxStoreData {
                limits: store_limits,
                bump_alloc_base: DEFAULT_BUMP_ALLOC_BASE,
                bump_alloc_offset: DEFAULT_BUMP_ALLOC_BASE,
                wasi_host: self.build_wasi_host(),
                pending_output: None,
            },
        );
        store.limiter(|data| &mut data.limits);
        let _ = store.set_fuel(self.config.default_fuel);

        let mut linker = Linker::new(&self.engine);
        register_axiom_wasi_host_imports(&mut linker)?;

        // 3. Instantiate dependencies in topological order & register exported functions
        for dep in deps {
            let dep_module = self.compile_wasm_or_wat(dep.wasm_bytes)?;
            let dep_instance = linker
                .instantiate_and_start(&mut store, &dep_module)
                .map_err(|e| FfiError::InstantiationError {
                    message: format!(
                        "Dependency '{}' instantiation failed: {e}",
                        dep.module_name
                    ),
                })?;

            let exported_funcs: Vec<(String, wasmi::Func)> = dep_instance
                .exports(&store)
                .filter_map(|exp| {
                    let name = exp.name().to_string();
                    exp.into_func().map(|f| (name, f))
                })
                .collect();

            for (export_name, func) in exported_funcs {
                linker
                    .define(dep.module_name, &export_name, func)
                    .map_err(|e| FfiError::InstantiationError {
                        message: format!(
                            "Failed to register export '{}::{}' into linker: {e}",
                            dep.module_name, export_name
                        ),
                    })?;
            }
        }

        // 4. Instantiate root module against linked exports in the same shared Store
        let root_module = self.compile_wasm_or_wat(root_wasm)?;
        let instance = linker
            .instantiate_and_start(&mut store, &root_module)
            .map_err(|e| FfiError::InstantiationError {
                message: format!("Root Wasm module instantiation failed: {e}"),
            })?;

        let memory = instance
            .get_memory(&store, "memory")
            .map(|mem| WasmMemory32::new(mem, self.config.max_memory_pages));

        Ok(SandboxedInstance {
            store,
            instance,
            memory,
            config: self.config.clone(),
        })
    }

    /// Convenience constructor building a `WitHost` with an active multi-module linked instance and fuel budget.
    pub fn from_linked_with_fuel(
        root_wasm: &[u8],
        root_pcc_json: Option<&str>,
        deps: &[LinkedModuleSpec<'_>],
        require_pcc: bool,
        fuel: u64,
    ) -> Result<Self, FfiError> {
        let mut config = SandboxConfig::default();
        config.default_fuel = fuel;
        config.max_fuel = config.max_fuel.max(fuel);
        let mut host = Self::new(config);
        let mut instance = host.instantiate_linked(root_wasm, root_pcc_json, deps, require_pcc)?;
        let _ = instance.store.set_fuel(fuel);
        host.active_instance = Some(Box::new(instance));
        Ok(host)
    }

    /// Instantiates a WebAssembly module from raw binary bytecode.
    pub fn instantiate(&self, wasm_bytes: &[u8]) -> Result<SandboxedInstance, FfiError> {
        with_wasm_exec_stack(|| self.instantiate_inner(wasm_bytes))
    }

    fn instantiate_inner(&self, wasm_bytes: &[u8]) -> Result<SandboxedInstance, FfiError> {
        let module = Module::new(&self.engine, wasm_bytes).map_err(|e| {
            FfiError::InstantiationError {
                message: format!("Wasm module compilation failed: {e}"),
            }
        })?;

        let max_mem_bytes = (self.config.max_memory_pages as usize)
            .checked_mul(65536)
            .ok_or_else(|| FfiError::InstantiationError {
                message: "Sandbox max_memory_pages byte limit overflow".into(),
            })?;

        let store_limits = StoreLimitsBuilder::new()
            .memory_size(max_mem_bytes)
            .memories(1)
            .tables(2)
            .table_elements(10_000)
            .instances(16)
            .trap_on_grow_failure(true)
            .build();

        let mut store = Store::new(
            &self.engine,
            SandboxStoreData {
                limits: store_limits,
                bump_alloc_base: DEFAULT_BUMP_ALLOC_BASE,
                bump_alloc_offset: DEFAULT_BUMP_ALLOC_BASE,
                wasi_host: self.build_wasi_host(),
                pending_output: None,
            },
        );
        store.limiter(|data| &mut data.limits);
        let _ = store.set_fuel(self.config.default_fuel);

        let mut linker = Linker::new(&self.engine);
        register_axiom_wasi_host_imports(&mut linker)?;
        let instance = linker
            .instantiate_and_start(&mut store, &module)
            .map_err(|e| FfiError::InstantiationError {
                message: format!("Wasm module instantiation failed: {e}"),
            })?;

        let memory = instance
            .get_memory(&store, "memory")
            .map(|mem| WasmMemory32::new(mem, self.config.max_memory_pages));

        Ok(SandboxedInstance {
            store,
            instance,
            memory,
            config: self.config.clone(),
        })
    }

    /// Returns the active sandboxed instance, if loaded.
    pub fn instance(&self) -> Option<&SandboxedInstance> {
        self.active_instance.as_deref()
    }

    /// Returns a mutable reference to the active sandboxed instance.
    pub fn instance_mut(&mut self) -> Option<&mut SandboxedInstance> {
        self.active_instance.as_deref_mut()
    }

    fn require_instance_mut(&mut self) -> Result<&mut SandboxedInstance, FfiError> {
        self.active_instance
            .as_deref_mut()
            .ok_or_else(|| FfiError::InstantiationError {
                message: "No active sandboxed instance loaded in WitHost".into(),
            })
    }

    /// Retrieves the guest linear memory handle without host panics (`SWM-039`).
    pub fn get_memory(&self) -> Result<Memory, FfiError> {
        self.active_instance
            .as_deref()
            .and_then(|inst| inst.memory)
            .map(|m| m.raw_memory())
            .ok_or_else(|| FfiError::MemoryError {
                message: "Active sandboxed instance does not export linear 'memory'".into(),
            })
    }

    /// Retrieves a reference to the active store context without host panics (`SWM-039`).
    pub fn get_context(&self) -> Result<&Store<SandboxStoreData>, FfiError> {
        self.active_instance
            .as_deref()
            .map(|inst| &inst.store)
            .ok_or_else(|| FfiError::InstantiationError {
                message: "No active sandboxed instance loaded in WitHost".into(),
            })
    }

    /// Retrieves a mutable reference to the active store context without host panics (`SWM-039`).
    pub fn get_context_mut(&mut self) -> Result<&mut Store<SandboxStoreData>, FfiError> {
        self.active_instance
            .as_deref_mut()
            .map(|inst| &mut inst.store)
            .ok_or_else(|| FfiError::InstantiationError {
                message: "No active sandboxed instance loaded in WitHost".into(),
            })
    }

    /// Returns the current remaining fuel in the active store.
    pub fn remaining_fuel(&self) -> u64 {
        self.active_instance
            .as_deref()
            .and_then(|inst| inst.store.get_fuel().ok())
            .unwrap_or(0)
    }

    /// Sets the available execution fuel for the active store and default config.
    pub fn set_fuel(&mut self, fuel: u64) {
        self.config.default_fuel = fuel;
        self.config.max_fuel = self.config.max_fuel.max(fuel);
        if let Some(inst) = self.active_instance.as_deref_mut() {
            inst.config.default_fuel = fuel;
            inst.config.max_fuel = inst.config.max_fuel.max(fuel);
            let _ = inst.store.set_fuel(fuel);
        }
    }

    fn verify_interface_cap(cap: &CapFfiToken, interface: &str) -> Result<(), FfiError> {
        if !cap.authorizes(interface) {
            return Err(FfiError::MissingCapability {
                interface: interface.to_string(),
                required_capability: format!("CapFFI<\"{interface}\">"),
            });
        }
        Ok(())
    }

    /// Invokes a 0-argument exported function on the active instance.
    pub fn call_func_no_args(&mut self, func_name: &str) -> Result<i32, FfiError> {
        let inst = self.require_instance_mut()?;
        inst.reset_bump_allocator();
        let (outputs, _) = inst.invoke(func_name, &[], None)?;
        if let Some(first) = outputs.first() {
            Ok(first.i32().unwrap_or(0))
        } else {
            Ok(0)
        }
    }

    /// Invokes a 1-argument (`i32`) exported function on the active instance.
    pub fn call_func_i32_arg(&mut self, func_name: &str, arg: i32) -> Result<i32, FfiError> {
        let inst = self.require_instance_mut()?;
        inst.reset_bump_allocator();
        let (outputs, _) = inst.invoke(func_name, &[Val::I32(arg)], None)?;
        if let Some(first) = outputs.first() {
            Ok(first.i32().unwrap_or(0))
        } else {
            Ok(0)
        }
    }

    /// Invokes an exported scalar WebAssembly function on the active instance using string arguments.
    pub fn invoke_scalar_strings(
        &mut self,
        func_name: &str,
        raw_args: &[String],
        fuel_budget: Option<u64>,
    ) -> Result<(Vec<crate::value::FfiValue>, SandboxExecutionStats), FfiError> {
        let inst = self.require_instance_mut()?;
        inst.reset_bump_allocator();
        inst.invoke_scalar_strings(func_name, raw_args, fuel_budget)
    }

    /// Invokes an exported WebAssembly function on the active instance with automatic
    /// `FfiValue::Slice*` allocation, upload, in-place writeback, and `axiom_slice_reset()`.
    pub fn invoke_with_slices(
        &mut self,
        func_name: &str,
        args: &mut [crate::value::FfiValue],
        fuel_budget: Option<u64>,
    ) -> Result<(Vec<crate::value::FfiValue>, SandboxExecutionStats), FfiError> {
        with_wasm_exec_stack(|| self.invoke_with_slices_inner(func_name, args, fuel_budget))
    }

    fn invoke_with_slices_inner(
        &mut self,
        func_name: &str,
        args: &mut [crate::value::FfiValue],
        fuel_budget: Option<u64>,
    ) -> Result<(Vec<crate::value::FfiValue>, SandboxExecutionStats), FfiError> {
        let inst = self.require_instance_mut()?;
        inst.reset_bump_allocator();
        inst.invoke_with_slices(func_name, args, fuel_budget)
    }

    /// Convenience wrapper around `invoke_with_slices` accepting immutable `&[FfiValue]` arguments.
    pub fn call_with_slices(
        &mut self,
        func_name: &str,
        args: &[crate::value::FfiValue],
        fuel_budget: Option<u64>,
    ) -> Result<(Vec<crate::value::FfiValue>, SandboxExecutionStats), FfiError> {
        let mut cloned = args.to_vec();
        self.invoke_with_slices(func_name, &mut cloned, fuel_budget)
    }

    /// Reads `field_count` 64-bit struct/enum payload slots starting at `ptr + 8` from the active guest.
    pub fn read_guest_struct_u64_fields(
        &self,
        ptr: i32,
        field_count: usize,
    ) -> Result<Vec<u64>, FfiError> {
        let inst = self
            .active_instance
            .as_deref()
            .ok_or_else(|| FfiError::InstantiationError {
                message: "No active sandboxed instance loaded in WitHost".into(),
            })?;
        inst.read_guest_struct_u64_fields(ptr, field_count)
    }

    /// Authorizes and executes `add_u64(a: u64, b: u64) -> u64` on the configured interface.
    pub fn call_add_u64(
        &mut self,
        cap: &CapFfiToken,
        a: u64,
        b: u64,
    ) -> Result<u64, FfiError> {
        let iface = self.default_interface.clone();
        self.call_add_u64_on(&iface, cap, a, b)
    }

    /// Authorizes and executes `add_u64(a: u64, b: u64) -> u64` against an explicit WIT interface.
    pub fn call_add_u64_on(
        &mut self,
        interface: &str,
        cap: &CapFfiToken,
        a: u64,
        b: u64,
    ) -> Result<u64, FfiError> {
        Self::verify_interface_cap(cap, interface)?;
        let inst = self.require_instance_mut()?;
        inst.reset_bump_allocator();
        let (outputs, _) = inst.invoke(
            "add_u64",
            &[Val::I64(a as i64), Val::I64(b as i64)],
            None,
        )?;
        let result = outputs
            .first()
            .and_then(|v| v.i64())
            .ok_or_else(|| FfiError::TypeMismatch {
                param: "return".into(),
                expected: "u64".into(),
                actual: "invalid".into(),
            })?;
        Ok(result as u64)
    }

    /// Rejects unauthorized call attempting to bypass capability gating.
    pub fn call_add_u64_ungated(&mut self, _a: u64, _b: u64) -> Result<u64, FfiError> {
        let iface = self.default_interface.clone();
        Err(FfiError::MissingCapability {
            interface: iface.clone(),
            required_capability: format!("CapFFI<\"{iface}\">"),
        })
    }

    /// Authorizes, sanitizes, and executes `vector_dot_product(a: list<f64>, b: list<f64>) -> f64`.
    pub fn call_vector_dot_product(
        &mut self,
        cap: &CapFfiToken,
        a: &[f64],
        b: &[f64],
    ) -> Result<f64, FfiError> {
        let iface = self.default_interface.clone();
        self.call_vector_dot_product_on(&iface, cap, a, b)
    }

    /// Authorizes, sanitizes, and executes `vector_dot_product` against an explicit WIT interface.
    pub fn call_vector_dot_product_on(
        &mut self,
        interface: &str,
        cap: &CapFfiToken,
        a: &[f64],
        b: &[f64],
    ) -> Result<f64, FfiError> {
        // 1. Capability check first (-32003)
        Self::verify_interface_cap(cap, interface)?;

        // 2. Pre-allocation shape, checked_mul, and max_buffer_bytes validation BEFORE guest_alloc
        MemorySanitizer::validate_vector_pair_lengths(a.len(), b.len(), "vector-dot-product")?;
        let sanitizer = MemorySanitizer::with_max_buffer(self.config.max_buffer_bytes);
        let a_byte_len = sanitizer.validate_host_buffer_bytes(a.len(), std::mem::size_of::<f64>())? as usize;
        let b_byte_len = sanitizer.validate_host_buffer_bytes(b.len(), std::mem::size_of::<f64>())? as usize;
        let len_i32 = i32::try_from(a.len()).map_err(|_| FfiError::SanitizerViolation {
            message: format!("Vector length {} exceeds Wasm i32::MAX", a.len()),
        })?;

        let inst = self.require_instance_mut()?;
        inst.reset_bump_allocator();
        let memory = inst.memory().ok_or_else(|| FfiError::SanitizerViolation {
            message: "Guest module does not export linear memory".into(),
        })?;

        // 3. Allocate in guest and verify alignment, bounds, and pairwise non-overlap
        let a_ptr = inst.guest_alloc(a_byte_len, std::mem::align_of::<f64>())?;
        let b_ptr = inst.guest_alloc(b_byte_len, std::mem::align_of::<f64>())?;
        MemorySanitizer::validate_non_overlapping_slices(&[
            (a_ptr, a_byte_len),
            (b_ptr, b_byte_len),
        ])?;

        let a_ptr_i32 = i32::try_from(a_ptr).map_err(|_| FfiError::SanitizerViolation {
            message: format!("Guest pointer 0x{a_ptr:08X} overflows signed Wasm i32"),
        })?;
        let b_ptr_i32 = i32::try_from(b_ptr).map_err(|_| FfiError::SanitizerViolation {
            message: format!("Guest pointer 0x{b_ptr:08X} overflows signed Wasm i32"),
        })?;

        sanitizer.write_f64_slice(&memory.raw_memory(), &mut inst.store, a_ptr, a)?;
        sanitizer.write_f64_slice(&memory.raw_memory(), &mut inst.store, b_ptr, b)?;

        let (outputs, _) = inst.invoke(
            "vector_dot_product",
            &[Val::I32(a_ptr_i32), Val::I32(b_ptr_i32), Val::I32(len_i32)],
            None,
        )?;

        let dot = outputs
            .first()
            .and_then(|v| v.f64())
            .ok_or_else(|| FfiError::TypeMismatch {
                param: "return".into(),
                expected: "f64".into(),
                actual: "invalid".into(),
            })?;

        Ok(dot.into())
    }

    /// Authorizes, sanitizes, and executes `dgemm_sandboxed`.
    ///
    /// Computes $C \leftarrow \alpha \cdot (\text{op}(A) \times \text{op}(B)) + \beta \cdot C$ in place.
    #[allow(clippy::too_many_arguments)]
    pub fn call_dgemm(
        &mut self,
        cap: &CapFfiToken,
        trans_a: bool,
        trans_b: bool,
        m: u32,
        n: u32,
        k: u32,
        alpha: f64,
        a: &[f64],
        b: &[f64],
        beta: f64,
        c: &mut [f64],
    ) -> Result<SandboxExecutionStats, FfiError> {
        let iface = self.default_interface.clone();
        self.call_dgemm_on(&iface, cap, trans_a, trans_b, m, n, k, alpha, a, b, beta, c)
    }

    /// Authorizes, sanitizes, and executes `dgemm_sandboxed` against an explicit WIT interface.
    #[allow(clippy::too_many_arguments)]
    pub fn call_dgemm_on(
        &mut self,
        interface: &str,
        cap: &CapFfiToken,
        trans_a: bool,
        trans_b: bool,
        m: u32,
        n: u32,
        k: u32,
        alpha: f64,
        a: &[f64],
        b: &[f64],
        beta: f64,
        c: &mut [f64],
    ) -> Result<SandboxExecutionStats, FfiError> {
        // 1. Capability check first (-32003)
        Self::verify_interface_cap(cap, interface)?;

        // 2. Pre-allocation shape, checked_mul, and max_buffer_bytes validation BEFORE guest_alloc
        MemorySanitizer::validate_dgemm_shapes(
            trans_a,
            trans_b,
            m,
            n,
            k,
            a.len(),
            b.len(),
            c.len(),
        )?;
        let m_i32 = i32::try_from(m).map_err(|_| FfiError::SanitizerViolation {
            message: format!("Matrix dimension m={m} exceeds Wasm i32::MAX"),
        })?;
        let n_i32 = i32::try_from(n).map_err(|_| FfiError::SanitizerViolation {
            message: format!("Matrix dimension n={n} exceeds Wasm i32::MAX"),
        })?;
        let k_i32 = i32::try_from(k).map_err(|_| FfiError::SanitizerViolation {
            message: format!("Matrix dimension k={k} exceeds Wasm i32::MAX"),
        })?;

        let sanitizer = MemorySanitizer::with_max_buffer(self.config.max_buffer_bytes);
        let a_byte_len = sanitizer.validate_host_buffer_bytes(a.len(), std::mem::size_of::<f64>())? as usize;
        let b_byte_len = sanitizer.validate_host_buffer_bytes(b.len(), std::mem::size_of::<f64>())? as usize;
        let c_byte_len = sanitizer.validate_host_buffer_bytes(c.len(), std::mem::size_of::<f64>())? as usize;
        let c_count_u32 = u32::try_from(c.len()).map_err(|_| FfiError::SanitizerViolation {
            message: "Matrix C element count overflows u32".into(),
        })?;

        let inst = self.require_instance_mut()?;
        inst.reset_bump_allocator();
        let memory = inst.memory().ok_or_else(|| FfiError::SanitizerViolation {
            message: "Guest module does not export linear memory".into(),
        })?;

        // 3. Allocate in guest and verify alignment, bounds, and pairwise non-overlap
        let a_ptr = inst.guest_alloc(a_byte_len, std::mem::align_of::<f64>())?;
        let b_ptr = inst.guest_alloc(b_byte_len, std::mem::align_of::<f64>())?;
        let c_ptr = inst.guest_alloc(c_byte_len, std::mem::align_of::<f64>())?;
        MemorySanitizer::validate_non_overlapping_slices(&[
            (a_ptr, a_byte_len),
            (b_ptr, b_byte_len),
            (c_ptr, c_byte_len),
        ])?;

        let a_ptr_i32 = i32::try_from(a_ptr).map_err(|_| FfiError::SanitizerViolation {
            message: format!("Guest pointer 0x{a_ptr:08X} overflows signed Wasm i32"),
        })?;
        let b_ptr_i32 = i32::try_from(b_ptr).map_err(|_| FfiError::SanitizerViolation {
            message: format!("Guest pointer 0x{b_ptr:08X} overflows signed Wasm i32"),
        })?;
        let c_ptr_i32 = i32::try_from(c_ptr).map_err(|_| FfiError::SanitizerViolation {
            message: format!("Guest pointer 0x{c_ptr:08X} overflows signed Wasm i32"),
        })?;

        sanitizer.write_f64_slice(&memory.raw_memory(), &mut inst.store, a_ptr, a)?;
        sanitizer.write_f64_slice(&memory.raw_memory(), &mut inst.store, b_ptr, b)?;
        sanitizer.write_f64_slice(&memory.raw_memory(), &mut inst.store, c_ptr, c)?;

        let args = [
            Val::I32(if trans_a { 1 } else { 0 }),
            Val::I32(if trans_b { 1 } else { 0 }),
            Val::I32(m_i32),
            Val::I32(n_i32),
            Val::I32(k_i32),
            Val::F64(alpha.into()),
            Val::I32(a_ptr_i32),
            Val::I32(b_ptr_i32),
            Val::F64(beta.into()),
            Val::I32(c_ptr_i32),
        ];

        let (_outputs, stats) = inst.invoke("dgemm_sandboxed", &args, None)?;

        // Read updated result back into c via validated egress sanitizer
        let updated = sanitizer.read_f64_slice(&memory.raw_memory(), &inst.store, c_ptr, c_count_u32)?;
        c.copy_from_slice(&updated);

        Ok(stats)
    }

    /// Authorizes and executes `string_reverse(s: string) -> string`.
    pub fn call_string_reverse(
        &mut self,
        cap: &CapFfiToken,
        s: &str,
    ) -> Result<String, FfiError> {
        let iface = self.default_interface.clone();
        self.call_string_reverse_on(&iface, cap, s)
    }

    /// Authorizes and executes `string_reverse` against an explicit WIT interface.
    pub fn call_string_reverse_on(
        &mut self,
        interface: &str,
        cap: &CapFfiToken,
        s: &str,
    ) -> Result<String, FfiError> {
        // 1. Capability check first (-32003)
        Self::verify_interface_cap(cap, interface)?;

        // 2. Pre-allocation checked_mul & max_buffer_bytes validation BEFORE guest_alloc
        let len = s.len();
        let sanitizer = MemorySanitizer::with_max_buffer(self.config.max_buffer_bytes);
        let len_u32 = sanitizer.validate_host_buffer_bytes(len, 1)?;
        let len_i32 = i32::try_from(len).map_err(|_| FfiError::SanitizerViolation {
            message: format!("String length {len} exceeds Wasm i32::MAX"),
        })?;
        let alloc_size = len.max(1);
        let _ = sanitizer.validate_host_buffer_bytes(alloc_size, 1)?;

        let inst = self.require_instance_mut()?;
        inst.reset_bump_allocator();
        let memory = inst.memory().ok_or_else(|| FfiError::SanitizerViolation {
            message: "Guest module does not export linear memory".into(),
        })?;

        // 3. Allocate in guest and verify non-overlapping slices
        let src_ptr = inst.guest_alloc(alloc_size, 1)?;
        let dst_ptr = inst.guest_alloc(alloc_size, 1)?;
        MemorySanitizer::validate_non_overlapping_slices(&[
            (src_ptr, alloc_size),
            (dst_ptr, alloc_size),
        ])?;

        let src_ptr_i32 = i32::try_from(src_ptr).map_err(|_| FfiError::SanitizerViolation {
            message: format!("Guest pointer 0x{src_ptr:08X} overflows signed Wasm i32"),
        })?;
        let dst_ptr_i32 = i32::try_from(dst_ptr).map_err(|_| FfiError::SanitizerViolation {
            message: format!("Guest pointer 0x{dst_ptr:08X} overflows signed Wasm i32"),
        })?;

        sanitizer.write_string(&memory.raw_memory(), &mut inst.store, src_ptr, s)?;

        let _ = inst.invoke(
            "string_reverse",
            &[Val::I32(src_ptr_i32), Val::I32(dst_ptr_i32), Val::I32(len_i32)],
            None,
        )?;

        let reversed = sanitizer.read_string(&memory.raw_memory(), &inst.store, dst_ptr, len_u32)?;
        Ok(reversed)
    }
}
