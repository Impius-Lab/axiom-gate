#![forbid(unsafe_code)]

//! AXIOM v4.1 QuantPulse — Unlimited Safe-Rust `.dll` Read-Only Market Tape Slice Integration Suite.
//!
//! Verifies:
//! 1. Dynamic `AXIOM_RO_SLICE_MEM` (`OnceLock<Mutex<Vec<u64>>>`) supporting `100,000+` `f64` and `f32`
//!    elements (`> 65,536` legacy 64K linear-memory cap) with 8-word chunked C-ABI upload
//!    (`axiom_ro_slice_write_chunk8_u64`) and `33,554,432`-word (`256 MiB`) DoS clamp.
//! 2. Exact IEEE-754 bit-for-bit (`0 ULP`) fidelity on `100,003` `f64` elements across loop sum,
//!    multi-carrier exponential moving average (EMA), high-index random probes (`idx = 99,999`),
//!    and `100,003` `f32` elements.
//! 3. Seamless fallback to the 64K `AXIOM_LINEAR_MEM` arena whenever `ro_slice` is empty/cleared,
//!    and full independence between `axiom_mem_reset()` and `axiom_ro_slice_clear()`.
//! 4. `python/axiom_sdk/client.py` `VerifiedNativeModule` bindings (`upload_ro_slice_f64` over
//!    `Sequence[float]`, `bytes`, and `torch.Tensor`; `upload_ro_slice_f32`; `clear_ro_slice`).

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::parser::parse_surface;
use axiom_codec::wire::ast::WireModule;
use axiom_mlir::{
    emit_c_header, emit_python_ctypes_wrapper, native_cdylib_extension, AxiomBackendCompiler,
    BackendCompiler, TargetTriple,
};
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static V41_RO_SEQ: AtomicU64 = AtomicU64::new(1);

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn find_python_executable() -> PathBuf {
    let root = workspace_root();
    let venv_win = root
        .join("experiments")
        .join(".venv")
        .join("Scripts")
        .join("python.exe");
    if venv_win.exists() {
        return venv_win;
    }
    let venv_unix = root
        .join("experiments")
        .join(".venv")
        .join("bin")
        .join("python");
    if venv_unix.exists() {
        return venv_unix;
    }
    PathBuf::from("python")
}

fn make_temp_test_dir(prefix: &str) -> PathBuf {
    let id = V41_RO_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("{prefix}_{}_{id}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("temp test dir creation must succeed");
    dir
}

fn compile_surface_to_wire(src: &str) -> WireModule {
    let parsed = parse_surface(src).expect("AXIOM surface parse must succeed");
    surface_to_wire(&parsed).expect("AXIOM surface_to_wire must succeed")
}

fn assert_zero_standalone_forbidden_kw(rust_src: &str) {
    let kw = format!("{}{}", "un", "safe");
    for tok in rust_src.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
        assert_ne!(
            tok, kw,
            "Generated Rust source must never contain standalone forbidden keyword:\n{rust_src}"
        );
    }
}

#[test]
fn test_v41_ro_slice_100k_f64_sum_ema_and_arena_fallback() {
    let src = r#"mod quant_ro_slice_100k

fn probe_slice_f64(idx: u64, len: u64) -> f64 with [pure] {
  slice_load_f64(idx, len)
}

fn sum_slice_f64(count: u64) -> f64 with [pure] {
  loop (i = 0, acc = 0.0; i < count; i + 1, acc + slice_load_f64(i, count))
}

fn ema_slice_f64(count: u64, alpha: f64) -> f64 with [pure] {
  loop (i = 0, ema = 0.0; i < count; i + 1, alpha * slice_load_f64(i, count) + (1.0 - alpha) * ema)
}

fn sum_slice_f32(count: u64) -> f32 with [pure] {
  loop (i = 0, acc = f64_to_f32(0.0); i < count; i + 1, acc + slice_load_f32(i, count))
}
"#;

    let wire_mod = compile_surface_to_wire(src);
    let compiler = AxiomBackendCompiler::new();
    let cdylib_art = compiler
        .compile_module(&wire_mod, TargetTriple::NativeCdylib)
        .expect("NativeCdylib compilation for quant_ro_slice_100k must succeed");

    let rust_src = cdylib_art
        .target_text
        .as_ref()
        .expect("Generated Safe-Rust source must be present");
    assert!(rust_src.contains("#![forbid(unsafe_code)]"));
    assert!(rust_src.contains("static AXIOM_RO_SLICE_MEM"));
    assert!(rust_src.contains("pub extern \"C\" fn axiom_ro_slice_resize"));
    assert!(rust_src.contains("pub extern \"C\" fn axiom_ro_slice_write_u64"));
    assert!(rust_src.contains("pub extern \"C\" fn axiom_ro_slice_write_chunk8_u64"));
    assert!(rust_src.contains("pub extern \"C\" fn axiom_ro_slice_clear"));
    assert_zero_standalone_forbidden_kw(rust_src);

    let c_hdr = emit_c_header(&wire_mod);
    assert!(c_hdr.contains("uint64_t axiom_ro_slice_resize(uint64_t len);"));
    assert!(c_hdr.contains("uint64_t axiom_ro_slice_write_u64(uint64_t idx, uint64_t val);"));
    assert!(c_hdr.contains("uint64_t axiom_ro_slice_write_chunk8_u64("));
    assert!(c_hdr.contains("uint64_t axiom_ro_slice_clear(void);"));

    // Construct 100,003 deterministic f64 values (> 65,536 old cap, non-multiple-of-8 tail = 3)
    let n_elems: usize = 100_003;
    let mut tape_f64 = Vec::with_capacity(n_elems);
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15u64;
    for i in 0..n_elems {
        state = state
            .wrapping_mul(6364136223846793005u64)
            .wrapping_add(1442695040888963407u64 ^ (i as u64));
        let centered = ((state >> 11) as i64) - (1i64 << 52);
        let val = (centered as f64) * (1.0_f64 / ((1u64 << 44) as f64));
        tape_f64.push(val);
    }

    let alpha: f64 = 0.0625_f64;
    let mut expected_sum = 0.0_f64;
    let mut expected_ema = 0.0_f64;
    for &x in &tape_f64 {
        expected_sum += x;
        expected_ema = alpha * x + (1.0_f64 - alpha) * expected_ema;
    }
    let expected_sum_bits = expected_sum.to_bits();
    let expected_ema_bits = expected_ema.to_bits();
    let expected_p99999_bits = tape_f64[99_999].to_bits();

    let mut tape_f32_bits = Vec::with_capacity(n_elems);
    let mut expected_f32_sum = 0.0_f32;
    for (i, &x) in tape_f64.iter().enumerate() {
        let vf = ((x * 0.01_f64) as f32) + ((i % 17) as f32) * 0.03125_f32;
        expected_f32_sum += vf;
        tape_f32_bits.push(vf.to_bits());
    }
    let expected_f32_sum_bits = expected_f32_sum.to_bits();

    let temp_dir = make_temp_test_dir("axiom_v41_ro_slice_100k");
    let lib_file = format!("quant_ro_slice_100k.{}", native_cdylib_extension());
    let dll_path = temp_dir.join(&lib_file);
    let hdr_path = temp_dir.join("quant_ro_slice_100k.h");
    let ctypes_path = temp_dir.join("quant_ro_slice_100k_ctypes.py");
    fs::write(&dll_path, &cdylib_art.target_bytes).unwrap();
    fs::write(&hdr_path, &c_hdr).unwrap();
    fs::write(
        &ctypes_path,
        emit_python_ctypes_wrapper(&wire_mod, &lib_file),
    )
    .unwrap();

    let mut raw_f64_bytes = Vec::with_capacity(n_elems * 8);
    for &v in &tape_f64 {
        raw_f64_bytes.extend_from_slice(&v.to_bits().to_le_bytes());
    }
    fs::write(temp_dir.join("tape_f64.bin"), &raw_f64_bytes).unwrap();

    let mut raw_f32_bytes = Vec::with_capacity(n_elems * 4);
    for &bits in &tape_f32_bits {
        raw_f32_bytes.extend_from_slice(&bits.to_le_bytes());
    }
    fs::write(temp_dir.join("tape_f32.bin"), &raw_f32_bytes).unwrap();

    let ws_root = workspace_root();
    let py_script = format!(
        r#"
import ctypes, json, struct, sys
from pathlib import Path

d = Path(sys.argv[1])
ws = Path(sys.argv[2])
sys.path.insert(0, str(d))
sys.path.insert(0, str(ws / "python"))

import quant_ro_slice_100k_ctypes as m
from axiom_sdk.client import VerifiedNativeModule

raw_f64 = (d / "tape_f64.bin").read_bytes()
n = len(raw_f64) // 8
assert n == 100_003
vals_f64 = struct.unpack(f"<{{n}}d", raw_f64)

# 1. Upload 100,003 f64 values (> 65,536 legacy limit) via ctypes wrapper
resized = m.upload_ro_slice_f64(vals_f64)
assert resized == 100_003, f"Expected resized=100003, got {{resized}}"

got_sum = m.sum_slice_f64(n)
got_ema = m.ema_slice_f64(n, 0.0625)
got_p99999 = m.probe_slice_f64(99_999, n)

got_sum_bits = struct.unpack("<Q", struct.pack("<d", got_sum))[0]
got_ema_bits = struct.unpack("<Q", struct.pack("<d", got_ema))[0]
got_p99999_bits = struct.unpack("<Q", struct.pack("<d", got_p99999))[0]

assert got_sum_bits == {expected_sum_bits}, f"sum bits mismatch: {{got_sum_bits:#x}} != {expected_sum_bits:#x}"
assert got_ema_bits == {expected_ema_bits}, f"ema bits mismatch: {{got_ema_bits:#x}} != {expected_ema_bits:#x}"
assert got_p99999_bits == {expected_p99999_bits}, f"probe[99999] mismatch: {{got_p99999_bits:#x}} != {expected_p99999_bits:#x}"

# Out-of-bounds guards: idx >= len and idx >= ro.len() both return +0.0
assert m.probe_slice_f64(n, n) == 0.0
assert m.probe_slice_f64(150_000, 200_000) == 0.0

# 2. Verify axiom_mem_reset() leaves active ro_slice intact
m.axiom_mem_write_u64(0, 0x3FF0000000000000)
m.axiom_mem_reset()
assert m.axiom_mem_read_u64(0) == 0
got_sum_after_reset = m.sum_slice_f64(n)
assert struct.unpack("<Q", struct.pack("<d", got_sum_after_reset))[0] == {expected_sum_bits}

# 3. Verify clear_ro_slice() falls back to 64K AXIOM_LINEAR_MEM arena seamlessly
m.clear_ro_slice()
arena_vals = [1.5, -2.25, 4.75, 8.125]
arena_words = [struct.unpack("<Q", struct.pack("<d", x))[0] for x in arena_vals]
m.upload_u64_buffer(0, arena_words)
assert m.sum_slice_f64(4) == sum(arena_vals)
assert m.probe_slice_f64(2, 4) == 4.75
m.axiom_mem_reset()

# 4. Verify 100,003 f32 values via upload_ro_slice_f32
raw_f32 = (d / "tape_f32.bin").read_bytes()
vals_f32 = struct.unpack(f"<{{n}}f", raw_f32)
assert m.upload_ro_slice_f32(vals_f32) == 100_003
got_f32_sum = m.sum_slice_f32(n)
got_f32_bits = struct.unpack("<I", struct.pack("<f", got_f32_sum))[0]
assert got_f32_bits == {expected_f32_sum_bits}, f"f32 sum mismatch: {{got_f32_bits:#x}} != {expected_f32_sum_bits:#x}"

# 5. Verify 256 MiB (33,554,432 words) DoS clamp and release memory immediately
assert m.axiom_ro_slice_resize(40_000_000) == 33_554_432
m.clear_ro_slice()

# 6. Verify VerifiedNativeModule._bind_linear_memory_helpers directly (bytes, sequence, and torch.Tensor)
lib_cdll = m.get_library()
bound_fns = {{
    fn_name: VerifiedNativeModule._wrap_c_callable(getattr(lib_cdll, fn_name))
    for fn_name in m.EXPORTED_FUNCTIONS
}}
vmod = VerifiedNativeModule(
    dll_path=d / {lib_file:?},
    pcc_path=d / "dummy.pcc.json",
    cdll=lib_cdll,
    verification_report={{"status": "ACCEPTED", "manifest_id": "test", "trust_tier": 3}},
    bound_functions=bound_fns,
    has_linear_memory=True,
)
assert vmod.has_ro_slice is True
assert "axiom_ro_slice_resize" not in vmod.exported_functions
assert vmod.upload_ro_slice_f64(raw_f64) == 100_003
assert struct.unpack("<Q", struct.pack("<d", vmod.ema_slice_f64(n, 0.0625)))[0] == {expected_ema_bits}

try:
    import torch
    t_gpu_or_cpu = torch.tensor(vals_f64, dtype=torch.float64)
    vmod.clear_ro_slice()
    assert vmod.upload_ro_slice_f64(t_gpu_or_cpu) == 100_003
    assert struct.unpack("<Q", struct.pack("<d", vmod.sum_slice_f64(n)))[0] == {expected_sum_bits}
except ImportError:
    pass

vmod.clear_ro_slice()
print("V41_QUANT_RO_SLICE_100K_OK")
"#
    );

    let py_out = Command::new(find_python_executable())
        .arg("-c")
        .arg(&py_script)
        .arg(&temp_dir)
        .arg(&ws_root)
        .output()
        .expect("Python runner must execute");
    let _ = fs::remove_dir_all(&temp_dir);

    assert!(
        py_out.status.success(),
        "v4.1 quant ro_slice 100k test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&py_out.stdout),
        String::from_utf8_lossy(&py_out.stderr)
    );
    assert!(String::from_utf8_lossy(&py_out.stdout).contains("V41_QUANT_RO_SLICE_100K_OK"));
}
