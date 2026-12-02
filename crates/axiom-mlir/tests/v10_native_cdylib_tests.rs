#![forbid(unsafe_code)]

//! AXIOM v1.0.0 Frontier 3 Integration Suite:
//! - Wasm bounded linear-memory byte intrinsics (`wasm_mem_load_u8`, `wasm_mem_store_u8`).
//! - Bare-metal Safe-Rust `TargetTriple::NativeCdylib` (`.dll`/`.so`/`.dylib`) & `TargetTriple::NativeBin` (`.exe`).
//! - C99 header (`emit_c_header`) & Python `ctypes.CDLL` wrapper (`emit_python_ctypes_wrapper`) generation and live parity.

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::parser::parse_surface;
use axiom_codec::wire::ast::WireModule;
use axiom_mlir::targets::wasm::WasmCompiler;
use axiom_mlir::{
    emit_c_header, emit_python_ctypes_wrapper, native_bin_extension, native_cdylib_extension,
    AxiomBackendCompiler, BackendCompiler, TargetTriple,
};
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use wasmi::Val;

fn compile_surface_to_wire(src: &str) -> WireModule {
    let parsed = parse_surface(src).expect("AXIOM surface parse must succeed");
    surface_to_wire(&parsed).expect("AXIOM surface_to_wire must succeed")
}

fn assert_valid_native_binary_header(bytes: &[u8]) {
    assert!(
        bytes.len() >= 512,
        "Compiled native binary too small: {} bytes",
        bytes.len()
    );
    if cfg!(target_os = "windows") {
        assert_eq!(
            &bytes[0..2],
            b"MZ",
            "Windows PE DLL/EXE must start with MZ header"
        );
    } else if cfg!(target_os = "linux") {
        assert_eq!(
            &bytes[0..4],
            b"\x7fELF",
            "Linux shared object/binary must start with ELF header"
        );
    }
}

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

#[test]
fn test_v10_wasm_mem_load_store_intrinsics_bounded_and_import_free() {
    let src = r#"
mod mem_intrinsics_test

fn wasm_mem_load_u8(addr: u64) -> u64 with [pure] {
  extern_import()
}

fn wasm_mem_store_u8(addr: u64, byte: u64) -> u64 with [pure] {
  extern_import()
}

fn write_and_read_axio(base: u64) -> u64 with [pure] {
  let b0 = wasm_mem_store_u8(base, 65);
  let b1 = wasm_mem_store_u8(base + 1, 88);
  let b2 = wasm_mem_store_u8(base + 2, 73);
  let b3 = wasm_mem_store_u8(base + 3, 79 + 256);
  let r0 = wasm_mem_load_u8(base);
  let r1 = wasm_mem_load_u8(base + 1);
  let r2 = wasm_mem_load_u8(base + 2);
  let r3 = wasm_mem_load_u8(base + 3);
  r0 * 16777216 + r1 * 65536 + r2 * 256 + r3 + (b0 - 65) + (b1 - 88) + (b2 - 73) + (b3 - 79)
}

fn bounded_oob_mask_roundtrip(huge_addr: u64, payload: u64) -> u64 with [pure] {
  let stored = wasm_mem_store_u8(huge_addr, payload);
  let loaded = wasm_mem_load_u8(huge_addr);
  stored * 256 + loaded
}
"#;
    let wire_mod = compile_surface_to_wire(src);
    let compiler = AxiomBackendCompiler::new();
    let wasm_art = compiler
        .compile_module(&wire_mod, TargetTriple::Wasm32Wasi)
        .expect("Wasm compilation of mem intrinsics must succeed");

    let wat = wasm_art.target_text.as_ref().expect("WAT text present");
    assert!(
        !wat.contains("(import "),
        "Built-in wasm_mem_* intrinsics must lower inline with zero host imports:\n{wat}"
    );
    assert!(wat.contains("(i32.load8_u)"));
    assert!(wat.contains("(i32.store8)"));
    assert!(wat.contains("(i32.const 262143)"));

    let exec = WasmCompiler::new();
    let expected_axio: u64 = (65u64 << 24) | (88u64 << 16) | (73u64 << 8) | 79u64;
    let (res, _) = exec
        .execute_live(
            &wasm_art.target_bytes,
            "write_and_read_axio",
            &[Val::I64(4096)],
            Some(50_000),
        )
        .expect("write_and_read_axio executes cleanly");
    assert_eq!(res[0].i64().map(|v| v as u64), Some(expected_axio));

    // Even u64::MAX must be masked into [0..262143] without trapping!
    let (oob_res, _) = exec
        .execute_live(
            &wasm_art.target_bytes,
            "bounded_oob_mask_roundtrip",
            &[Val::I64(u64::MAX as i64), Val::I64(0x1AB)],
            Some(50_000),
        )
        .expect("bounded_oob_mask_roundtrip must never trap on huge addresses");
    assert_eq!(
        oob_res[0].i64().map(|v| v as u64),
        Some((0xABu64 << 8) | 0xABu64)
    );
}

#[test]
fn test_v10_native_cdylib_structs_loops_recursion_wrapping_and_ctypes() {
    let src = r#"
mod native_full_matrix

type Pair = {
  a: u64,
  b: u64
}

fn wrap_arith_u64(a: u64, b: u64) -> u64 with [pure] {
  (a + b) ^ (a - b) ^ (a * b)
}

fn safe_div_u64(a: u64, b: u64) -> u64 with [pure] {
  a / b
}

fn signed_clamp_i64(x: i64, lo: i64, hi: i64) -> i64 with [pure] {
  if x < lo then {
    lo
  } else {
    if x > hi then {
      hi
    } else {
      x
    }
  }
}

fn narrow_u8_add(x: u8, y: u8) -> u8 with [pure] {
  x + y
}

fn float_horner_f64(x: f64, c2: f64, c1: f64, c0: f64) -> f64 with [pure] {
  (c2 * x + c1) * x + c0
}

fn pair_dot(x1: u64, y1: u64, x2: u64, y2: u64) -> u64 with [pure] {
  let p1 = Pair { a: x1, b: y1 };
  let p2 = Pair { a: x2, b: y2 };
  p1.a * p2.a + p1.b * p2.b
}

fn gcd_rec(a: u64, b: u64) -> u64 with [pure] {
  if b == 0 then {
    a
  } else {
    gcd_rec(b, a % b)
  }
}

fn theta_pow2_steps(limit: u64) -> u64 with [pure] {
  loop (cur = 1; cur < limit; cur * 2)
}

fn mut_slot_accumulate(x: u64, y: u64) -> u64 with [pure] {
  let mut acc = x;
  acc = acc + y;
  acc = acc * 3;
  acc
}
"#;

    let wire_mod = compile_surface_to_wire(src);

    let compiler = AxiomBackendCompiler::new();
    let cdylib_art = compiler
        .compile_module(&wire_mod, TargetTriple::NativeCdylib)
        .expect("NativeCdylib compilation must succeed");
    let wasm_art = compiler
        .compile_module(&wire_mod, TargetTriple::Wasm32Wasi)
        .expect("Wasm32Wasi compilation must succeed");
    assert_valid_native_binary_header(&cdylib_art.target_bytes);

    let rust_text = cdylib_art
        .target_text
        .as_ref()
        .expect("Generated Safe-Rust source must be attached");
    assert!(rust_text.contains("#![forbid(unsafe_code)]"));
    assert!(rust_text.contains("#[repr(C)]"));
    assert!(rust_text.contains("pub struct Pair"));
    assert!(rust_text.contains("pub extern \"C\" fn wrap_arith_u64"));

    let c_header = emit_c_header(&wire_mod);
    assert!(c_header.contains("#ifndef AXIOM_NATIVE_"));
    assert!(c_header.contains("#include <stdint.h>"));
    assert!(c_header.contains("#include <stdbool.h>"));
    assert!(c_header.contains("typedef struct Pair"));
    assert!(c_header.contains("uint64_t pair_dot("));
    assert!(c_header.contains("int64_t signed_clamp_i64("));
    assert!(c_header.contains("uint8_t narrow_u8_add("));
    assert!(c_header.contains("double float_horner_f64("));

    // Write cdylib + ctypes wrapper to temp dir and execute live via Python ctypes!
    let temp_dir = std::env::temp_dir().join(format!(
        "axiom_v10_cdylib_test_{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&temp_dir);
    fs::create_dir_all(&temp_dir).unwrap();

    let lib_file = format!("native_full_matrix.{}", native_cdylib_extension());
    let lib_path = temp_dir.join(&lib_file);
    let wrapper_path = temp_dir.join("native_full_matrix_ctypes.py");
    fs::write(&lib_path, &cdylib_art.target_bytes).unwrap();
    fs::write(
        &wrapper_path,
        emit_python_ctypes_wrapper(&wire_mod, &lib_file),
    )
    .unwrap();

    let py_check = r#"
import sys
sys.path.insert(0, sys.argv[1])
import native_full_matrix_ctypes as m

assert m.wrap_arith_u64((1 << 64) - 1, 1) == (0 ^ ((1 << 64) - 2) ^ ((1 << 64) - 1))
assert m.safe_div_u64(42, 0) == 0
assert m.safe_div_u64(100, 4) == 25
assert m.signed_clamp_i64(-50, -10, 20) == -10
assert m.signed_clamp_i64(50, -10, 20) == 20
assert m.signed_clamp_i64(-3, -10, 20) == -3
assert m.narrow_u8_add(250, 10) == 4
assert abs(m.float_horner_f64(2.5, 2.0, -3.0, 1.0) - (2.0 * 6.25 - 7.5 + 1.0)) < 1e-12
assert m.pair_dot(3, 4, 5, 6) == 39
assert m.gcd_rec(1071, 462) == 21
assert m.theta_pow2_steps(100) == 128
assert m.mut_slot_accumulate(10, 5) == 45
print("ALL_NATIVE_CTYPES_ASSERTIONS_OK")
"#;
    let wasm_exec = WasmCompiler::new();
    let (w_pair, _) = wasm_exec
        .execute_live(
            &wasm_art.target_bytes,
            "pair_dot",
            &[Val::I64(3), Val::I64(4), Val::I64(5), Val::I64(6)],
            Some(50_000),
        )
        .unwrap();
    assert_eq!(w_pair[0].i64(), Some(39));
    let (w_theta, _) = wasm_exec
        .execute_live(
            &wasm_art.target_bytes,
            "theta_pow2_steps",
            &[Val::I64(100)],
            Some(50_000),
        )
        .unwrap();
    assert_eq!(w_theta[0].i64(), Some(128));
    let py_out = Command::new(find_python_executable())
        .arg("-c")
        .arg(py_check)
        .arg(&temp_dir)
        .output()
        .expect("Python ctypes execution must launch");
    let _ = fs::remove_dir_all(&temp_dir);

    assert!(
        py_out.status.success(),
        "Python ctypes verification failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&py_out.stdout),
        String::from_utf8_lossy(&py_out.stderr)
    );
    assert!(
        String::from_utf8_lossy(&py_out.stdout).contains("ALL_NATIVE_CTYPES_ASSERTIONS_OK")
    );
}

#[test]
fn test_v10_native_bin_executable_runs_cleanly() {
    let src = r#"
mod native_bin_demo

fn fib_rec(n: u64) -> u64 with [pure] {
  if n <= 1 then {
    n
  } else {
    fib_rec(n - 1) + fib_rec(n - 2)
  }
}

fn main() -> u64 with [pure] {
  fib_rec(12)
}
"#;
    let wire_mod = compile_surface_to_wire(src);
    let compiler = AxiomBackendCompiler::new();
    let bin_art = compiler
        .compile_module(&wire_mod, TargetTriple::NativeBin)
        .expect("NativeBin compilation must succeed");
    assert_valid_native_binary_header(&bin_art.target_bytes);

    let temp_dir = std::env::temp_dir().join(format!("axiom_v10_bin_test_{}", std::process::id()));
    let _ = fs::remove_dir_all(&temp_dir);
    fs::create_dir_all(&temp_dir).unwrap();
    let ext = native_bin_extension();
    let bin_name = if ext.is_empty() {
        "axiom_demo_bin".to_string()
    } else {
        format!("axiom_demo_bin.{ext}")
    };
    let bin_path = temp_dir.join(bin_name);
    fs::write(&bin_path, &bin_art.target_bytes).unwrap();

    let run_out = Command::new(&bin_path)
        .output()
        .expect("Compiled NativeBin executable must launch");
    let _ = fs::remove_dir_all(&temp_dir);

    assert!(run_out.status.success(), "Native executable must exit 0");
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    assert_eq!(stdout.trim(), "144", "fib_rec(12) native binary must print 144");
}

#[test]
fn test_v10_ecosystem_native_artifacts_present_and_intact() {
    let root = workspace_root();
    let specs = [
        ("axiom_std", "axiom_std", 59usize),
        ("axiom_geom_math", "geom_math", 13usize),
        ("axiom_crypto_math", "crypto_math", 6usize),
    ];

    for (proj_dir, stem, expected_fns) in specs {
        let bin_dir = root.join("projects").join(proj_dir).join("bin");
        let dll_path = bin_dir.join(format!("{stem}.{}", native_cdylib_extension()));
        let h_path = bin_dir.join(format!("{stem}.h"));
        let py_path = bin_dir.join(format!("{stem}_ctypes.py"));
        let wasm_path = bin_dir.join(format!("{stem}.wasm"));
        let pcc_path = bin_dir.join(format!("{stem}.pcc.json"));

        assert!(dll_path.exists(), "Missing native library: {}", dll_path.display());
        assert!(h_path.exists(), "Missing C99 header: {}", h_path.display());
        assert!(py_path.exists(), "Missing Python ctypes wrapper: {}", py_path.display());
        assert!(wasm_path.exists(), "Existing Wasm binary must remain intact: {}", wasm_path.display());
        assert!(pcc_path.exists(), "Existing PCC bundle must remain intact: {}", pcc_path.display());

        let dll_bytes = fs::read(&dll_path).unwrap();
        assert_valid_native_binary_header(&dll_bytes);

        let py_src = fs::read_to_string(&py_path).unwrap();
        let def_count = py_src
            .lines()
            .filter(|l| l.starts_with("def ") && !l.starts_with("def load_library") && !l.starts_with("def get_library"))
            .count();
        assert_eq!(
            def_count, expected_fns,
            "Expected {expected_fns} exported functions in {}",
            py_path.display()
        );
    }
}
