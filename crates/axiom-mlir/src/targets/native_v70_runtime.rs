#![forbid(unsafe_code)]

//! Safe-Rust (`#![forbid(unsafe_code)]`) `v7.0` `Vec<T>`, `Str`, and WASI 0.2 Capability
//! Runtime emitter for generated Native `.dll` / `.so` / `.dylib` artifacts.

use std::collections::HashMap;
use std::fmt::Write;

/// Canonical list of all `v7.0` C-ABI staging and WASI sandbox policy exports.
pub const V70_NATIVE_EXPORTS: &[&str] = &[
    "axiom_v70_reset",
    "axiom_vec_alloc",
    "axiom_vec_len",
    "axiom_vec_cap",
    "axiom_vec_push_u64",
    "axiom_vec_get_u64",
    "axiom_vec_set_u64",
    "axiom_vec_as_slice",
    "axiom_str_alloc_bytes4096",
    "axiom_str_append_bytes4096",
    "axiom_str_len",
    "axiom_str_byte_at",
    "axiom_str_read_bytes4096",
    "axiom_str_from_u64",
    "axiom_wasi_reset",
    "axiom_wasi_grant_capability",
    "axiom_wasi_allow_dir",
    "axiom_wasi_allow_host",
    "axiom_wasi_push_stdin_line",
    "axiom_wasi_set_clock_ms",
    "axiom_wasi_stdout_str",
    "axiom_wasi_last_error",
    "axiom_wasi_register_clock_hook",
    "axiom_wasi_register_io_print_hook",
    "axiom_wasi_register_fs_read_hook",
    "axiom_wasi_register_http_get_hook",
];

/// Registers all `v7.0` `Vec`/`Str`/WASI C-ABI exports in the cdylib export map.
pub(crate) fn insert_v70_exports(rs_to_export: &mut HashMap<String, String>) {
    for &sym in V70_NATIVE_EXPORTS {
        rs_to_export.insert(sym.to_string(), sym.to_string());
    }
}

/// Emits the complete `#![forbid(unsafe_code)]` handle-backed `Vec<T>`, `Str`, and
/// default-deny WASI 0.2 sandbox runtime into generated Native Rust source.
pub(crate) fn emit_v70_runtime_rust(src: &mut String) {
    src.push_str(V70_NATIVE_RUNTIME_TEMPLATE);
    src.push('\n');
}

/// Emits C99 header declarations for all `v7.0` `Vec<T>`, `Str`, and WASI policy staging exports.
pub(crate) fn emit_v70_c_header_decls(h: &mut String) {
    writeln!(h).unwrap();
    writeln!(h, "uint64_t axiom_v70_reset(void);").unwrap();
    writeln!(h, "uint64_t axiom_vec_alloc(uint64_t cap);").unwrap();
    writeln!(h, "uint64_t axiom_vec_len(uint64_t handle);").unwrap();
    writeln!(h, "uint64_t axiom_vec_cap(uint64_t handle);").unwrap();
    writeln!(h, "uint64_t axiom_vec_push_u64(uint64_t handle, uint64_t bits);").unwrap();
    writeln!(h, "uint64_t axiom_vec_get_u64(uint64_t handle, uint64_t idx);").unwrap();
    writeln!(h, "uint64_t axiom_vec_set_u64(uint64_t handle, uint64_t idx, uint64_t bits);").unwrap();
    writeln!(h, "uint64_t axiom_vec_as_slice(uint64_t handle);").unwrap();
    writeln!(
        h,
        "uint64_t axiom_str_alloc_bytes4096(const uint8_t block[4096], uint64_t valid_len);"
    )
    .unwrap();
    writeln!(
        h,
        "uint64_t axiom_str_append_bytes4096(uint64_t handle, const uint8_t block[4096], uint64_t valid_len);"
    )
    .unwrap();
    writeln!(h, "uint64_t axiom_str_len(uint64_t handle);").unwrap();
    writeln!(h, "uint64_t axiom_str_byte_at(uint64_t handle, uint64_t idx);").unwrap();
    writeln!(
        h,
        "uint64_t axiom_str_read_bytes4096(uint64_t handle, uint64_t base_idx, uint8_t out[4096], uint64_t valid_len);"
    )
    .unwrap();
    writeln!(h, "uint64_t axiom_str_from_u64(uint64_t n);").unwrap();
    writeln!(h, "uint64_t axiom_wasi_reset(void);").unwrap();
    writeln!(h, "uint64_t axiom_wasi_grant_capability(uint64_t cap_str);").unwrap();
    writeln!(h, "uint64_t axiom_wasi_allow_dir(uint64_t dir_str);").unwrap();
    writeln!(h, "uint64_t axiom_wasi_allow_host(uint64_t host_str);").unwrap();
    writeln!(h, "uint64_t axiom_wasi_push_stdin_line(uint64_t line_str);").unwrap();
    writeln!(h, "uint64_t axiom_wasi_set_clock_ms(uint64_t ms);").unwrap();
    writeln!(h, "uint64_t axiom_wasi_stdout_str(void);").unwrap();
    writeln!(h, "uint64_t axiom_wasi_last_error(void);").unwrap();
    writeln!(
        h,
        "uint64_t axiom_wasi_register_clock_hook(uint64_t (*cb)(void));"
    )
    .unwrap();
    writeln!(
        h,
        "uint64_t axiom_wasi_register_io_print_hook(uint64_t (*cb)(uint64_t));"
    )
    .unwrap();
    writeln!(
        h,
        "uint64_t axiom_wasi_register_fs_read_hook(int64_t (*cb)(uint64_t));"
    )
    .unwrap();
    writeln!(
        h,
        "uint64_t axiom_wasi_register_http_get_hook(int64_t (*cb)(uint64_t));"
    )
    .unwrap();
}

/// Emits Python `ctypes` `argtypes`/`restype` declarations for `v7.0` staging exports.
pub(crate) fn emit_v70_ctypes_bindings(py: &mut String) {
    let bindings: &[(&str, &str, &str)] = &[
        ("axiom_v70_reset", "[]", "ctypes.c_uint64"),
        ("axiom_vec_alloc", "[ctypes.c_uint64]", "ctypes.c_uint64"),
        ("axiom_vec_len", "[ctypes.c_uint64]", "ctypes.c_uint64"),
        ("axiom_vec_cap", "[ctypes.c_uint64]", "ctypes.c_uint64"),
        (
            "axiom_vec_push_u64",
            "[ctypes.c_uint64, ctypes.c_uint64]",
            "ctypes.c_uint64",
        ),
        (
            "axiom_vec_get_u64",
            "[ctypes.c_uint64, ctypes.c_uint64]",
            "ctypes.c_uint64",
        ),
        (
            "axiom_vec_set_u64",
            "[ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64]",
            "ctypes.c_uint64",
        ),
        ("axiom_vec_as_slice", "[ctypes.c_uint64]", "ctypes.c_uint64"),
        (
            "axiom_str_alloc_bytes4096",
            "[ctypes.c_void_p, ctypes.c_uint64]",
            "ctypes.c_uint64",
        ),
        (
            "axiom_str_append_bytes4096",
            "[ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64]",
            "ctypes.c_uint64",
        ),
        ("axiom_str_len", "[ctypes.c_uint64]", "ctypes.c_uint64"),
        (
            "axiom_str_byte_at",
            "[ctypes.c_uint64, ctypes.c_uint64]",
            "ctypes.c_uint64",
        ),
        (
            "axiom_str_read_bytes4096",
            "[ctypes.c_uint64, ctypes.c_uint64, ctypes.c_void_p, ctypes.c_uint64]",
            "ctypes.c_uint64",
        ),
        ("axiom_str_from_u64", "[ctypes.c_uint64]", "ctypes.c_uint64"),
        ("axiom_wasi_reset", "[]", "ctypes.c_uint64"),
        ("axiom_wasi_grant_capability", "[ctypes.c_uint64]", "ctypes.c_uint64"),
        ("axiom_wasi_allow_dir", "[ctypes.c_uint64]", "ctypes.c_uint64"),
        ("axiom_wasi_allow_host", "[ctypes.c_uint64]", "ctypes.c_uint64"),
        ("axiom_wasi_push_stdin_line", "[ctypes.c_uint64]", "ctypes.c_uint64"),
        ("axiom_wasi_set_clock_ms", "[ctypes.c_uint64]", "ctypes.c_uint64"),
        ("axiom_wasi_stdout_str", "[]", "ctypes.c_uint64"),
        ("axiom_wasi_last_error", "[]", "ctypes.c_uint64"),
        (
            "axiom_wasi_register_clock_hook",
            "[ctypes.c_void_p]",
            "ctypes.c_uint64",
        ),
        (
            "axiom_wasi_register_io_print_hook",
            "[ctypes.c_void_p]",
            "ctypes.c_uint64",
        ),
        (
            "axiom_wasi_register_fs_read_hook",
            "[ctypes.c_void_p]",
            "ctypes.c_uint64",
        ),
        (
            "axiom_wasi_register_http_get_hook",
            "[ctypes.c_void_p]",
            "ctypes.c_uint64",
        ),
    ];
    for &(sym, args, ret) in bindings {
        writeln!(py, "        if hasattr(lib, '{sym}'):").unwrap();
        writeln!(py, "            lib.{sym}.argtypes = {args}").unwrap();
        writeln!(py, "            lib.{sym}.restype = {ret}").unwrap();
    }
}

const V70_NATIVE_RUNTIME_TEMPLATE: &str = r#"
pub struct AxiomVecMeta {
    pub slice_slot_id: usize,
    pub logical_cap: usize,
    pub rc: u32,
}

pub struct AxiomStrSlot {
    pub data: String,
    pub logical_cap: usize,
    pub rc: u32,
}

pub struct AxiomWasiNativePolicy {
    pub allowed_caps: std::collections::BTreeSet<String>,
    pub allowed_dirs: Vec<std::path::PathBuf>,
    pub allowed_hosts: std::collections::BTreeSet<String>,
    pub stdin_lines: std::collections::VecDeque<String>,
    pub stdout_buf: String,
    pub deterministic_clock_ms: Option<u64>,
    pub last_error: u64,
    pub max_file_bytes: usize,
    pub max_http_bytes: usize,
    pub http_timeout_ms: u64,
    pub max_redirects: usize,
    pub clock_hook: Option<extern "C" fn() -> i64>,
    pub io_print_hook: Option<extern "C" fn(u64) -> i64>,
    pub fs_read_hook: Option<extern "C" fn(u64) -> i64>,
    pub http_get_hook: Option<extern "C" fn(u64) -> i64>,
}

impl AxiomWasiNativePolicy {
    pub fn new() -> Self {
        Self {
            allowed_caps: std::collections::BTreeSet::new(),
            allowed_dirs: Vec::new(),
            allowed_hosts: std::collections::BTreeSet::new(),
            stdin_lines: std::collections::VecDeque::new(),
            stdout_buf: String::new(),
            deterministic_clock_ms: None,
            last_error: 0,
            max_file_bytes: 16 * 1024 * 1024,
            max_http_bytes: 4 * 1024 * 1024,
            http_timeout_ms: 10_000,
            max_redirects: 5,
            clock_hook: None,
            io_print_hook: None,
            fs_read_hook: None,
            http_get_hook: None,
        }
    }

    pub fn has_cap(&self, cap: &str) -> bool {
        self.allowed_caps.contains(cap)
    }
}

pub struct AxiomV70State {
    pub vecs: Vec<AxiomVecMeta>,
    pub strs: Vec<AxiomStrSlot>,
    pub lit_cache: std::collections::HashMap<String, u64>,
    pub wasi: AxiomWasiNativePolicy,
}

impl AxiomV70State {
    pub fn new() -> Self {
        Self {
            vecs: Vec::new(),
            strs: Vec::new(),
            lit_cache: std::collections::HashMap::new(),
            wasi: AxiomWasiNativePolicy::new(),
        }
    }

    pub fn alloc_str_owned(&mut self, s: String, rc: u32) -> u64 {
        let cap = s.capacity().max(s.len());
        self.strs.push(AxiomStrSlot {
            data: s,
            logical_cap: cap,
            rc,
        });
        self.strs.len() as u64
    }

    pub fn get_str(&self, handle: u64) -> Option<&str> {
        let idx = handle.checked_sub(1)? as usize;
        self.strs.get(idx).map(|slot| slot.data.as_str())
    }
}

static AXIOM_V70_RT: std::sync::OnceLock<std::sync::Mutex<AxiomV70State>> =
    std::sync::OnceLock::new();

fn __axiom_v70_lock() -> std::sync::MutexGuard<'static, AxiomV70State> {
    AXIOM_V70_RT
        .get_or_init(|| std::sync::Mutex::new(AxiomV70State::new()))
        .lock()
        .unwrap_or_else(|e| e.into_inner())
}

const AXIOM_V70_MAX_VEC_CAP: usize = 33_554_432;
const AXIOM_V70_MAX_STR_BYTES: usize = 16 * 1024 * 1024;

#[inline(never)]
pub extern "C" fn axiom_v70_reset() -> u64 {
    let mut rt = __axiom_v70_lock();
    rt.vecs.clear();
    rt.strs.clear();
    rt.lit_cache.clear();
    let mut tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    tbl.active = 0;
    0u64
}

#[inline(never)]
pub extern "C" fn axiom_vec_alloc(cap: u64) -> u64 {
    let clamped = (cap as usize).min(AXIOM_V70_MAX_VEC_CAP);
    let mut rt = __axiom_v70_lock();
    let mut tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    let slot_id = tbl.active;
    if slot_id < tbl.slots.len() {
        let s = &mut tbl.slots[slot_id];
        s.clear();
        if s.capacity() < clamped {
            s.reserve(clamped - s.capacity());
        }
    } else {
        tbl.slots.push(Vec::with_capacity(clamped));
    }
    tbl.active = slot_id + 1;
    rt.vecs.push(AxiomVecMeta {
        slice_slot_id: slot_id,
        logical_cap: clamped,
        rc: 1,
    });
    rt.vecs.len() as u64
}

#[inline(never)]
pub extern "C" fn axiom_vec_len(handle: u64) -> u64 {
    let rt = __axiom_v70_lock();
    let Some(idx) = handle.checked_sub(1).map(|v| v as usize) else {
        return 0;
    };
    let Some(meta) = rt.vecs.get(idx) else {
        return 0;
    };
    let tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    tbl.slots.get(meta.slice_slot_id).map_or(0, |v| v.len() as u64)
}

#[inline(never)]
pub extern "C" fn axiom_vec_cap(handle: u64) -> u64 {
    let rt = __axiom_v70_lock();
    let Some(idx) = handle.checked_sub(1).map(|v| v as usize) else {
        return 0;
    };
    rt.vecs.get(idx).map_or(0, |m| m.logical_cap as u64)
}

#[inline(never)]
pub extern "C" fn axiom_vec_push_u64(handle: u64, bits: u64) -> u64 {
    let mut rt = __axiom_v70_lock();
    let Some(idx) = handle.checked_sub(1).map(|v| v as usize) else {
        return 0;
    };
    let Some(meta) = rt.vecs.get_mut(idx) else {
        return 0;
    };
    let mut tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    let Some(slot) = tbl.slots.get_mut(meta.slice_slot_id) else {
        return 0;
    };
    if slot.len() >= AXIOM_V70_MAX_VEC_CAP {
        return slot.len() as u64;
    }
    if slot.len() >= meta.logical_cap {
        let next_cap = if meta.logical_cap == 0 {
            4
        } else {
            meta.logical_cap.saturating_mul(2).min(AXIOM_V70_MAX_VEC_CAP)
        };
        meta.logical_cap = next_cap.max(slot.len() + 1);
    }
    slot.push(bits);
    slot.len() as u64
}

pub fn __axiom_vec_pop_u64(handle: u64) -> (bool, u64) {
    let rt = __axiom_v70_lock();
    let Some(idx) = handle.checked_sub(1).map(|v| v as usize) else {
        return (false, 0);
    };
    let Some(meta) = rt.vecs.get(idx) else {
        return (false, 0);
    };
    let mut tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    let Some(slot) = tbl.slots.get_mut(meta.slice_slot_id) else {
        return (false, 0);
    };
    match slot.pop() {
        Some(v) => (true, v),
        None => (false, 0),
    }
}

#[inline(never)]
pub extern "C" fn axiom_vec_get_u64(handle: u64, idx_u64: u64) -> u64 {
    let rt = __axiom_v70_lock();
    let Some(vidx) = handle.checked_sub(1).map(|v| v as usize) else {
        return 0;
    };
    let Some(meta) = rt.vecs.get(vidx) else {
        return 0;
    };
    let tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    tbl.slots
        .get(meta.slice_slot_id)
        .and_then(|s| s.get(idx_u64 as usize).copied())
        .unwrap_or(0)
}

#[inline(never)]
pub extern "C" fn axiom_vec_set_u64(handle: u64, idx_u64: u64, bits: u64) -> u64 {
    let rt = __axiom_v70_lock();
    let Some(vidx) = handle.checked_sub(1).map(|v| v as usize) else {
        return 0;
    };
    let Some(meta) = rt.vecs.get(vidx) else {
        return 0;
    };
    let mut tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    let Some(slot) = tbl.slots.get_mut(meta.slice_slot_id) else {
        return 0;
    };
    if let Some(dst) = slot.get_mut(idx_u64 as usize) {
        *dst = bits;
    }
    slot.len() as u64
}

pub fn __axiom_vec_clear(handle: u64) -> u64 {
    let rt = __axiom_v70_lock();
    let Some(vidx) = handle.checked_sub(1).map(|v| v as usize) else {
        return 0;
    };
    let Some(meta) = rt.vecs.get(vidx) else {
        return 0;
    };
    let mut tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(slot) = tbl.slots.get_mut(meta.slice_slot_id) {
        slot.clear();
    }
    0u64
}

pub fn __axiom_vec_reserve(handle: u64, extra: u64) -> u64 {
    let mut rt = __axiom_v70_lock();
    let Some(vidx) = handle.checked_sub(1).map(|v| v as usize) else {
        return 0;
    };
    let Some(meta) = rt.vecs.get_mut(vidx) else {
        return 0;
    };
    let mut tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    let Some(slot) = tbl.slots.get_mut(meta.slice_slot_id) else {
        return 0;
    };
    let needed = slot
        .len()
        .saturating_add(extra as usize)
        .min(AXIOM_V70_MAX_VEC_CAP);
    if needed > meta.logical_cap {
        let mut next_cap = meta.logical_cap.max(4).min(AXIOM_V70_MAX_VEC_CAP);
        while next_cap < needed && next_cap < AXIOM_V70_MAX_VEC_CAP {
            next_cap = next_cap.saturating_mul(2).min(AXIOM_V70_MAX_VEC_CAP);
        }
        meta.logical_cap = next_cap.max(needed);
        if slot.capacity() < meta.logical_cap {
            slot.reserve(meta.logical_cap - slot.capacity());
        }
    }
    meta.logical_cap as u64
}

#[inline(never)]
pub extern "C" fn axiom_vec_as_slice(handle: u64) -> u64 {
    let rt = __axiom_v70_lock();
    let Some(vidx) = handle.checked_sub(1).map(|v| v as usize) else {
        return 0;
    };
    let Some(meta) = rt.vecs.get(vidx) else {
        return 0;
    };
    let tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());
    let len = tbl.slots.get(meta.slice_slot_id).map_or(0, |s| s.len());
    ((meta.slice_slot_id as u64) << 32) | ((len as u64) & 0xFFFF_FFFF)
}

pub fn __axiom_str_from_lit(lit: &str) -> u64 {
    let mut rt = __axiom_v70_lock();
    if let Some(&h) = rt.lit_cache.get(lit) {
        return h;
    }
    let h = rt.alloc_str_owned(lit.to_string(), 2);
    rt.lit_cache.insert(lit.to_string(), h);
    h
}

#[inline(never)]
pub extern "C" fn axiom_str_alloc_bytes4096(block: &[u8; 4096], valid_len: u64) -> u64 {
    let n = (valid_len as usize).min(4096);
    let Ok(s) = std::str::from_utf8(&block[..n]) else {
        return 0;
    };
    let mut rt = __axiom_v70_lock();
    rt.alloc_str_owned(s.to_string(), 1)
}

#[inline(never)]
pub extern "C" fn axiom_str_append_bytes4096(handle: u64, block: &[u8; 4096], valid_len: u64) -> u64 {
    let n = (valid_len as usize).min(4096);
    let Ok(chunk) = std::str::from_utf8(&block[..n]) else {
        return 0;
    };
    let mut rt = __axiom_v70_lock();
    let Some(idx) = handle.checked_sub(1).map(|v| v as usize) else {
        return 0;
    };
    let Some(slot) = rt.strs.get_mut(idx) else {
        return 0;
    };
    if slot.data.len().saturating_add(chunk.len()) > AXIOM_V70_MAX_STR_BYTES {
        return 0;
    }
    slot.data.push_str(chunk);
    slot.logical_cap = slot.logical_cap.max(slot.data.capacity());
    slot.data.len() as u64
}

#[inline(never)]
pub extern "C" fn axiom_str_len(handle: u64) -> u64 {
    let rt = __axiom_v70_lock();
    rt.get_str(handle).map_or(0, |s| s.len() as u64)
}

#[inline(never)]
pub extern "C" fn axiom_str_byte_at(handle: u64, idx: u64) -> u64 {
    let rt = __axiom_v70_lock();
    rt.get_str(handle)
        .and_then(|s| s.as_bytes().get(idx as usize).copied())
        .unwrap_or(0) as u64
}

#[inline(never)]
pub extern "C" fn axiom_str_read_bytes4096(
    handle: u64,
    base_idx: u64,
    out: &mut [u8; 4096],
    valid_len: u64,
) -> u64 {
    let req = (valid_len as usize).min(4096);
    if req == 0 {
        return 0;
    }
    let rt = __axiom_v70_lock();
    let Some(s) = rt.get_str(handle) else {
        return 0;
    };
    let bytes = s.as_bytes();
    let base = base_idx as usize;
    if base >= bytes.len() {
        return 0;
    }
    let count = (bytes.len() - base).min(req);
    out[..count].copy_from_slice(&bytes[base..base + count]);
    count as u64
}

#[inline(never)]
pub extern "C" fn axiom_str_from_u64(n: u64) -> u64 {
    let mut rt = __axiom_v70_lock();
    rt.alloc_str_owned(n.to_string(), 1)
}

pub fn __axiom_str_from_utf8(slice_handle: u64) -> (bool, u64) {
    let slot_id = (slice_handle >> 32) as usize;
    let len = (slice_handle & 0xFFFF_FFFF) as usize;
    let bytes: Vec<u8> = {
        let tbl = AXIOM_SLICE_TABLE.lock().unwrap_or_else(|e| e.into_inner());
        let Some(slot) = tbl.slots.get(slot_id) else {
            return (false, 0);
        };
        let eff = len.min(slot.len());
        slot[..eff].iter().map(|&w| (w & 0xFF) as u8).collect()
    };
    match std::str::from_utf8(&bytes) {
        Ok(valid) => {
            let mut rt = __axiom_v70_lock();
            (true, rt.alloc_str_owned(valid.to_string(), 1))
        }
        Err(err) => (false, err.valid_up_to() as u64),
    }
}

pub fn __axiom_str_eq(a: u64, b: u64) -> bool {
    let rt = __axiom_v70_lock();
    match (rt.get_str(a), rt.get_str(b)) {
        (Some(sa), Some(sb)) => sa == sb,
        _ => false,
    }
}

pub fn __axiom_str_concat(a: u64, b: u64) -> u64 {
    let mut rt = __axiom_v70_lock();
    let b_copy = rt.get_str(b).unwrap_or("").to_string();
    let a_idx = a.checked_sub(1).map(|v| v as usize);
    if let Some(ai) = a_idx {
        if let Some(slot) = rt.strs.get_mut(ai) {
            if slot.rc == 1 && slot.data.len().saturating_add(b_copy.len()) <= slot.logical_cap {
                slot.data.push_str(&b_copy);
                return a;
            }
        }
    }
    let a_copy = rt.get_str(a).unwrap_or("").to_string();
    let mut out = String::with_capacity(a_copy.len().saturating_add(b_copy.len()));
    out.push_str(&a_copy);
    out.push_str(&b_copy);
    rt.alloc_str_owned(out, 1)
}

pub fn __axiom_str_slice(s: u64, lo: u64, hi: u64) -> u64 {
    let mut rt = __axiom_v70_lock();
    let owned = match rt.get_str(s) {
        Some(text) => {
            let l = lo as usize;
            let h = hi as usize;
            if l <= h && h <= text.len() && text.is_char_boundary(l) && text.is_char_boundary(h) {
                text[l..h].to_string()
            } else {
                String::new()
            }
        }
        None => String::new(),
    };
    rt.alloc_str_owned(owned, 1)
}

pub fn __axiom_str_find(hay: u64, needle: u64) -> (bool, u64) {
    let rt = __axiom_v70_lock();
    match (rt.get_str(hay), rt.get_str(needle)) {
        (Some(h), Some(n)) => match h.find(n) {
            Some(pos) => (true, pos as u64),
            None => (false, 0),
        },
        _ => (false, 0),
    }
}

pub fn __axiom_str_starts_with(s: u64, prefix: u64) -> bool {
    let rt = __axiom_v70_lock();
    match (rt.get_str(s), rt.get_str(prefix)) {
        (Some(ss), Some(pp)) => ss.starts_with(pp),
        _ => false,
    }
}

pub fn __axiom_str_parse_u64(s: u64) -> (bool, u64) {
    let rt = __axiom_v70_lock();
    let Some(text) = rt.get_str(s) else {
        return (false, 1);
    };
    if text.is_empty() {
        return (false, 1);
    }
    let mut acc: u64 = 0;
    for &b in text.as_bytes() {
        if !b.is_ascii_digit() {
            return (false, 2);
        }
        let d = (b - b'0') as u64;
        match acc.checked_mul(10).and_then(|v| v.checked_add(d)) {
            Some(next) => acc = next,
            None => return (false, 3),
        }
    }
    (true, acc)
}

#[inline(never)]
pub extern "C" fn axiom_wasi_reset() -> u64 {
    let mut rt = __axiom_v70_lock();
    rt.wasi = AxiomWasiNativePolicy::new();
    0u64
}

#[inline(never)]
pub extern "C" fn axiom_wasi_grant_capability(cap_str: u64) -> u64 {
    let mut rt = __axiom_v70_lock();
    let Some(cap) = rt.get_str(cap_str).map(str::to_string) else {
        return 0;
    };
    rt.wasi.allowed_caps.insert(cap);
    1u64
}

#[inline(never)]
pub extern "C" fn axiom_wasi_allow_dir(dir_str: u64) -> u64 {
    let mut rt = __axiom_v70_lock();
    let Some(dir) = rt.get_str(dir_str).map(str::to_string) else {
        return 0;
    };
    let path = std::path::PathBuf::from(dir);
    let canon = std::fs::canonicalize(&path).unwrap_or(path);
    rt.wasi.allowed_dirs.push(canon);
    1u64
}

#[inline(never)]
pub extern "C" fn axiom_wasi_allow_host(host_str: u64) -> u64 {
    let mut rt = __axiom_v70_lock();
    let Some(host) = rt.get_str(host_str).map(str::to_string) else {
        return 0;
    };
    let trimmed = host.trim();
    if trimmed.is_empty()
        || trimmed.contains('*')
        || trimmed.contains("://")
        || trimmed.bytes().any(|b| b < 0x21 || b == 0x7F)
    {
        return 0;
    }
    rt.wasi.allowed_hosts.insert(trimmed.to_ascii_lowercase());
    1u64
}

#[inline(never)]
pub extern "C" fn axiom_wasi_push_stdin_line(line_str: u64) -> u64 {
    let mut rt = __axiom_v70_lock();
    let Some(line) = rt.get_str(line_str).map(str::to_string) else {
        return 0;
    };
    rt.wasi.stdin_lines.push_back(line);
    1u64
}

#[inline(never)]
pub extern "C" fn axiom_wasi_set_clock_ms(ms: u64) -> u64 {
    let mut rt = __axiom_v70_lock();
    rt.wasi.deterministic_clock_ms = if ms == u64::MAX { None } else { Some(ms) };
    1u64
}

#[inline(never)]
pub extern "C" fn axiom_wasi_stdout_str() -> u64 {
    let mut rt = __axiom_v70_lock();
    let out = rt.wasi.stdout_buf.clone();
    rt.alloc_str_owned(out, 1)
}

#[inline(never)]
pub extern "C" fn axiom_wasi_last_error() -> u64 {
    let rt = __axiom_v70_lock();
    rt.wasi.last_error
}

#[inline(never)]
pub extern "C" fn axiom_wasi_register_clock_hook(cb: extern "C" fn() -> i64) -> u64 {
    let mut rt = __axiom_v70_lock();
    rt.wasi.clock_hook = Some(cb);
    1u64
}

#[inline(never)]
pub extern "C" fn axiom_wasi_register_io_print_hook(cb: extern "C" fn(u64) -> i64) -> u64 {
    let mut rt = __axiom_v70_lock();
    rt.wasi.io_print_hook = Some(cb);
    1u64
}

#[inline(never)]
pub extern "C" fn axiom_wasi_register_fs_read_hook(cb: extern "C" fn(u64) -> i64) -> u64 {
    let mut rt = __axiom_v70_lock();
    rt.wasi.fs_read_hook = Some(cb);
    1u64
}

#[inline(never)]
pub extern "C" fn axiom_wasi_register_http_get_hook(cb: extern "C" fn(u64) -> i64) -> u64 {
    let mut rt = __axiom_v70_lock();
    rt.wasi.http_get_hook = Some(cb);
    1u64
}

fn __axiom_wasi_is_reparse(meta: &std::fs::Metadata) -> bool {
    if meta.file_type().is_symlink() {
        return true;
    }
    #[cfg(windows)]
    {
        use std::os::windows::fs::MetadataExt;
        if (meta.file_attributes() & 0x0400) != 0 {
            return true;
        }
    }
    false
}

fn __axiom_wasi_resolve_jailed_path(
    allowed_dirs: &[std::path::PathBuf],
    rel: &str,
    for_write: bool,
) -> Result<std::path::PathBuf, u64> {
    if allowed_dirs.is_empty() {
        return Err(2);
    }
    if rel.is_empty()
        || rel.contains('\0')
        || rel.starts_with('/')
        || rel.starts_with('\\')
        || rel.contains(':')
    {
        return Err(2);
    }
    let p = std::path::Path::new(rel);
    if p.is_absolute() || p.has_root() {
        return Err(2);
    }
    let mut parts = Vec::new();
    for comp in p.components() {
        match comp {
            std::path::Component::Normal(seg) => parts.push(seg.to_os_string()),
            std::path::Component::CurDir => {}
            _ => return Err(2),
        }
    }
    if parts.is_empty() {
        return Err(2);
    }
    for root in allowed_dirs {
        let Ok(canon_root) = std::fs::canonicalize(root) else {
            continue;
        };
        let mut cur = canon_root.clone();
        let mut escaped = false;
        for seg in &parts {
            cur.push(seg);
            if let Ok(meta) = std::fs::symlink_metadata(&cur) {
                if __axiom_wasi_is_reparse(&meta) {
                    escaped = true;
                    break;
                }
            }
        }
        if escaped {
            return Err(2);
        }
        if for_write {
            if let Some(parent) = cur.parent() {
                if !parent.exists() && std::fs::create_dir_all(parent).is_err() {
                    return Err(5);
                }
                if let Ok(cp) = std::fs::canonicalize(parent) {
                    if !cp.starts_with(&canon_root) {
                        return Err(2);
                    }
                    return Ok(cp.join(cur.file_name().unwrap_or_default()));
                }
                return Err(5);
            }
        } else if let Ok(canon_target) = std::fs::canonicalize(&cur) {
            if !canon_target.starts_with(&canon_root) {
                return Err(2);
            }
            return Ok(canon_target);
        }
    }
    Err(if for_write { 2 } else { 5 })
}

fn __axiom_wasi_parse_http_url(url: &str) -> Result<(String, String), u64> {
    if url.bytes().any(|b| b < 0x21 || b == 0x7F) {
        return Err(9);
    }
    let rest = url.strip_prefix("http://").ok_or(9u64)?;
    if rest.is_empty() || rest.contains('@') {
        return Err(9);
    }
    let (authority, path) = match rest.find('/') {
        Some(idx) => (&rest[..idx], &rest[idx..]),
        None => (rest, "/"),
    };
    if authority.is_empty() || authority.contains('?') || authority.contains('#') {
        return Err(9);
    }
    let host_port = if authority.contains(':') {
        authority.to_ascii_lowercase()
    } else {
        format!("{}:80", authority.to_ascii_lowercase())
    };
    Ok((host_port, path.to_string()))
}

fn __axiom_wasi_http_request(
    method: &str,
    url: &str,
    body: Option<&str>,
    allowed_hosts: &std::collections::BTreeSet<String>,
    timeout_ms: u64,
    max_bytes: usize,
    max_redirects: usize,
) -> Result<String, u64> {
    use std::io::{Read, Write};
    let mut cur_url = url.to_string();
    let mut cur_method = method.to_string();
    let mut cur_body = body.map(str::to_string);
    let deadline = std::time::Instant::now() + std::time::Duration::from_millis(timeout_ms.min(10_000));
    for _ in 0..=max_redirects {
        let (host_port, path) = __axiom_wasi_parse_http_url(&cur_url)?;
        if !allowed_hosts.contains(&host_port) {
            return Err(6);
        }
        let now = std::time::Instant::now();
        if now >= deadline {
            return Err(10);
        }
        let rem = deadline - now;
        let mut addrs = std::net::ToSocketAddrs::to_socket_addrs(&host_port.as_str()).map_err(|_| 13u64)?;
        let addr = addrs.next().ok_or(13u64)?;
        let mut stream = std::net::TcpStream::connect_timeout(&addr, rem).map_err(|_| 10u64)?;
        let _ = stream.set_read_timeout(Some(rem));
        let _ = stream.set_write_timeout(Some(rem));
        let req = if let Some(ref payload) = cur_body {
            format!(
                "{cur_method} {path} HTTP/1.1\r\nHost: {host_port}\r\nConnection: close\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{payload}",
                payload.len()
            )
        } else {
            format!("{cur_method} {path} HTTP/1.1\r\nHost: {host_port}\r\nConnection: close\r\n\r\n")
        };
        stream.write_all(req.as_bytes()).map_err(|_| 13u64)?;
        let mut raw = Vec::new();
        let mut buf = [0u8; 4096];
        let cap = max_bytes.saturating_add(65_536);
        loop {
            match stream.read(&mut buf) {
                Ok(0) => break,
                Ok(n) => {
                    if raw.len().saturating_add(n) > cap {
                        return Err(11);
                    }
                    raw.extend_from_slice(&buf[..n]);
                }
                Err(e) if e.kind() == std::io::ErrorKind::WouldBlock || e.kind() == std::io::ErrorKind::TimedOut => {
                    return Err(10);
                }
                Err(_) => return Err(13),
            }
        }
        let split = raw.windows(4).position(|w| w == b"\r\n\r\n").ok_or(13u64)?;
        let hdr_str = std::str::from_utf8(&raw[..split]).map_err(|_| 4u64)?;
        let status: u16 = hdr_str
            .lines()
            .next()
            .and_then(|l| l.split_whitespace().nth(1))
            .and_then(|s| s.parse().ok())
            .ok_or(13u64)?;
        let mut location: Option<String> = None;
        let mut chunked = false;
        for line in hdr_str.lines().skip(1) {
            if let Some((k, v)) = line.split_once(':') {
                if k.trim().eq_ignore_ascii_case("location") {
                    location = Some(v.trim().to_string());
                } else if k.trim().eq_ignore_ascii_case("transfer-encoding")
                    && v.to_ascii_lowercase().contains("chunked")
                {
                    chunked = true;
                }
            }
        }
        if (300..400).contains(&status) {
            let loc = location.ok_or(7u64)?;
            let next_url = if loc.starts_with("http://") {
                loc
            } else if loc.starts_with('/') && !loc.starts_with("//") {
                format!("http://{host_port}{loc}")
            } else {
                return Err(7);
            };
            let (next_hp, _) = __axiom_wasi_parse_http_url(&next_url).map_err(|_| 7u64)?;
            if !allowed_hosts.contains(&next_hp) {
                return Err(7);
            }
            if (301..=303).contains(&status) && cur_method.eq_ignore_ascii_case("POST") {
                cur_method = "GET".to_string();
                cur_body = None;
            }
            cur_url = next_url;
            continue;
        }
        if !(200..300).contains(&status) {
            return Err(12);
        }
        let body_raw = &raw[split + 4..];
        let decoded = if chunked {
            let mut out = Vec::new();
            let mut pos = 0usize;
            while pos < body_raw.len() {
                let rel_end = body_raw[pos..].windows(2).position(|w| w == b"\r\n").ok_or(13u64)?;
                let sz_hex = std::str::from_utf8(&body_raw[pos..pos + rel_end]).map_err(|_| 13u64)?;
                let sz = usize::from_str_radix(sz_hex.split(';').next().unwrap_or("").trim(), 16)
                    .map_err(|_| 13u64)?;
                pos += rel_end + 2;
                if sz == 0 {
                    break;
                }
                if pos + sz > body_raw.len() || out.len().saturating_add(sz) > max_bytes {
                    return Err(11);
                }
                out.extend_from_slice(&body_raw[pos..pos + sz]);
                pos += sz + 2;
            }
            out
        } else {
            if body_raw.len() > max_bytes {
                return Err(11);
            }
            body_raw.to_vec()
        };
        return String::from_utf8(decoded).map_err(|_| 4u64);
    }
    Err(8)
}

pub fn __axiom_wasi_clock_now_ms(_cap: u64) -> u64 {
    let (allowed, det, hook) = {
        let mut rt = __axiom_v70_lock();
        if !rt.wasi.has_cap("clock") {
            rt.wasi.last_error = 1;
            return 0;
        }
        (true, rt.wasi.deterministic_clock_ms, rt.wasi.clock_hook)
    };
    if !allowed {
        return 0;
    }
    if let Some(cb) = hook {
        let v = cb();
        return if v >= 0 { v as u64 } else { 0 };
    }
    if let Some(ms) = det {
        return ms;
    }
    std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_millis() as u64)
}

pub fn __axiom_wasi_io_print(_cap: u64, msg_handle: u64) -> u64 {
    let hook_opt = {
        let mut rt = __axiom_v70_lock();
        if !rt.wasi.has_cap("io") {
            rt.wasi.last_error = 1;
            return 0;
        }
        rt.wasi.io_print_hook
    };
    if let Some(cb) = hook_opt {
        let r = cb(msg_handle);
        return if r >= 0 { r as u64 } else { 0 };
    }
    let mut rt = __axiom_v70_lock();
    let text = rt.get_str(msg_handle).unwrap_or("").to_string();
    let n = text.len() as u64;
    if rt.wasi.stdout_buf.len().saturating_add(text.len()) <= AXIOM_V70_MAX_STR_BYTES {
        rt.wasi.stdout_buf.push_str(&text);
    }
    n
}

pub fn __axiom_wasi_io_read_line(_cap: u64) -> (bool, u64) {
    let mut rt = __axiom_v70_lock();
    if !rt.wasi.has_cap("io") {
        rt.wasi.last_error = 1;
        return (false, 1);
    }
    match rt.wasi.stdin_lines.pop_front() {
        Some(line) => (true, rt.alloc_str_owned(line, 1)),
        None => {
            rt.wasi.last_error = 14;
            (false, 14)
        }
    }
}

pub fn __axiom_wasi_fs_read_str(_cap: u64, path_handle: u64) -> (bool, u64) {
    let (path, dirs, max_bytes, hook) = {
        let mut rt = __axiom_v70_lock();
        if !rt.wasi.has_cap("fs.read") {
            rt.wasi.last_error = 1;
            return (false, 1);
        }
        (
            rt.get_str(path_handle).unwrap_or("").to_string(),
            rt.wasi.allowed_dirs.clone(),
            rt.wasi.max_file_bytes,
            rt.wasi.fs_read_hook,
        )
    };
    if let Some(cb) = hook {
        let r = cb(path_handle);
        return if r > 0 { (true, r as u64) } else { (false, (-r).max(1) as u64) };
    }
    let resolved = match __axiom_wasi_resolve_jailed_path(&dirs, &path, false) {
        Ok(p) => p,
        Err(code) => {
            __axiom_v70_lock().wasi.last_error = code;
            return (false, code);
        }
    };
    let Ok(meta) = std::fs::metadata(&resolved) else {
        __axiom_v70_lock().wasi.last_error = 5;
        return (false, 5);
    };
    if meta.len() > max_bytes as u64 {
        __axiom_v70_lock().wasi.last_error = 3;
        return (false, 3);
    }
    let Ok(file) = std::fs::File::open(&resolved) else {
        __axiom_v70_lock().wasi.last_error = 5;
        return (false, 5);
    };
    let mut bytes = Vec::new();
    if std::io::Read::read_to_end(&mut std::io::Read::take(file, (max_bytes as u64).saturating_add(1)), &mut bytes).is_err() {
        __axiom_v70_lock().wasi.last_error = 5;
        return (false, 5);
    }
    if bytes.len() > max_bytes {
        __axiom_v70_lock().wasi.last_error = 3;
        return (false, 3);
    }
    match String::from_utf8(bytes) {
        Ok(text) => {
            let mut rt = __axiom_v70_lock();
            (true, rt.alloc_str_owned(text, 1))
        }
        Err(_) => {
            __axiom_v70_lock().wasi.last_error = 4;
            (false, 4)
        }
    }
}

pub fn __axiom_wasi_fs_write_str(_cap: u64, path_handle: u64, data_handle: u64) -> (bool, u64) {
    let (path, data, dirs, max_bytes) = {
        let mut rt = __axiom_v70_lock();
        if !rt.wasi.has_cap("fs.write") {
            rt.wasi.last_error = 1;
            return (false, 1);
        }
        (
            rt.get_str(path_handle).unwrap_or("").to_string(),
            rt.get_str(data_handle).unwrap_or("").to_string(),
            rt.wasi.allowed_dirs.clone(),
            rt.wasi.max_file_bytes,
        )
    };
    if data.len() > max_bytes {
        __axiom_v70_lock().wasi.last_error = 3;
        return (false, 3);
    }
    let resolved = match __axiom_wasi_resolve_jailed_path(&dirs, &path, true) {
        Ok(p) => p,
        Err(code) => {
            __axiom_v70_lock().wasi.last_error = code;
            return (false, code);
        }
    };
    match std::fs::write(&resolved, data.as_bytes()) {
        Ok(()) => (true, data.len() as u64),
        Err(_) => {
            __axiom_v70_lock().wasi.last_error = 5;
            (false, 5)
        }
    }
}

pub fn __axiom_wasi_http_get(_cap: u64, url_handle: u64) -> (bool, u64) {
    let (url, hosts, timeout_ms, max_bytes, max_red, hook) = {
        let mut rt = __axiom_v70_lock();
        if !rt.wasi.has_cap("net.http") {
            rt.wasi.last_error = 1;
            return (false, 1);
        }
        (
            rt.get_str(url_handle).unwrap_or("").to_string(),
            rt.wasi.allowed_hosts.clone(),
            rt.wasi.http_timeout_ms,
            rt.wasi.max_http_bytes,
            rt.wasi.max_redirects,
            rt.wasi.http_get_hook,
        )
    };
    if let Some(cb) = hook {
        let r = cb(url_handle);
        return if r > 0 { (true, r as u64) } else { (false, (-r).max(1) as u64) };
    }
    match __axiom_wasi_http_request("GET", &url, None, &hosts, timeout_ms, max_bytes, max_red) {
        Ok(body) => {
            let mut rt = __axiom_v70_lock();
            (true, rt.alloc_str_owned(body, 1))
        }
        Err(code) => {
            __axiom_v70_lock().wasi.last_error = code;
            (false, code)
        }
    }
}

pub fn __axiom_wasi_http_post(_cap: u64, url_handle: u64, body_handle: u64) -> (bool, u64) {
    let (url, body, hosts, timeout_ms, max_bytes, max_red) = {
        let mut rt = __axiom_v70_lock();
        if !rt.wasi.has_cap("net.http") {
            rt.wasi.last_error = 1;
            return (false, 1);
        }
        (
            rt.get_str(url_handle).unwrap_or("").to_string(),
            rt.get_str(body_handle).unwrap_or("").to_string(),
            rt.wasi.allowed_hosts.clone(),
            rt.wasi.http_timeout_ms,
            rt.wasi.max_http_bytes,
            rt.wasi.max_redirects,
        )
    };
    match __axiom_wasi_http_request("POST", &url, Some(&body), &hosts, timeout_ms, max_bytes, max_red) {
        Ok(resp) => {
            let mut rt = __axiom_v70_lock();
            (true, rt.alloc_str_owned(resp, 1))
        }
        Err(code) => {
            __axiom_v70_lock().wasi.last_error = code;
            (false, code)
        }
    }
}
"#;
