#![forbid(unsafe_code)]

//! AXIOM v1.2.0 Wave 1 (Pillar 1B) Integration & Parity Suite:
//! 1. Wasm (`wasmi`) vs. Safe-Rust Native `.dll` (`ctypes`) 1:1 bit-exact parity on `mem_store_u64`
//!    + `core.theta` loop array scan (`mem_load_u64` sum & XOR-fold over 256 `u64` words).
//! 2. Multi-module `compile_linked_native_cdylib` across 3 modules (`hash` -> `table` -> `engine`)
//!    sharing `AXIOM_LINEAR_MEM` and matching linked `wasmi` (`WitHost::instantiate_linked`) 1:1.
//! 3. Self-host `05_binwire_wasm_compiler.axiom` Wasm memory layout preservation (`4 64` Stage 1)
//!    and `8 8` (`512 KiB`) word-aligned lowering + LLVM IR SSA validation + byte/word LE coherence.

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::parser::parse_surface;
use axiom_codec::wire::ast::WireModule;
use axiom_ffi::{LinkedModuleSpec, SandboxConfig, WitHost};
use axiom_mlir::targets::llvm::validate_ssa;
use axiom_mlir::targets::wasm::WasmCompiler;
use axiom_mlir::{
    compile_linked_native_cdylib, emit_c_header, emit_c_header_for_modules, emit_linked_rust_source,
    emit_python_ctypes_wrapper, emit_python_ctypes_wrapper_for_modules, native_cdylib_extension,
    AxiomBackendCompiler, BackendCompiler, TargetTriple,
};
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use wasmi::Val;

static TEST_DIR_SEQ: AtomicU64 = AtomicU64::new(1);

fn compile_surface_to_wire(src: &str) -> WireModule {
    let parsed = parse_surface(src).expect("AXIOM surface parse must succeed");
    surface_to_wire(&parsed).expect("AXIOM surface_to_wire must succeed")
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

fn make_temp_test_dir(prefix: &str) -> PathBuf {
    let id = TEST_DIR_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("{prefix}_{}_{id}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("temp test dir creation must succeed");
    dir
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
fn test_v12_selfhost_wasm_preservation_and_8_page_word_mem_lowering() {
    // 1. Verify `05_binwire_wasm_compiler.axiom` keeps `(memory (export "memory") 4 64)` unchanged
    let selfhost_path = workspace_root()
        .join("fixtures")
        .join("selfhost")
        .join("05_binwire_wasm_compiler.axiom");
    let selfhost_src =
        fs::read_to_string(&selfhost_path).expect("05_binwire_wasm_compiler.axiom must exist");
    let selfhost_wire = compile_surface_to_wire(&selfhost_src);

    let compiler = AxiomBackendCompiler::new();
    let selfhost_wasm = compiler
        .compile_module(&selfhost_wire, TargetTriple::Wasm32Wasi)
        .expect("05_binwire_wasm_compiler Wasm compilation must succeed");
    let selfhost_wat = selfhost_wasm.target_text.as_ref().unwrap();
    assert!(
        selfhost_wat.contains("(memory (export \"memory\") 4 64)"),
        "Byte-only wasm_mem_* module must preserve `(memory (export \"memory\") 4 64)`"
    );
    assert!(!selfhost_wat.contains("(memory (export \"memory\") 8 8)"));

    // 2. Verify word-memory module emits `(memory (export "memory") 8 8)`, `i64.load`/`i64.store`, and valid LLVM SSA
    let word_src = r#"
mod word_mem_check

fn store_then_load(idx: u64, val: u64) -> u64 with [pure] {
  let written = mem_store_u64(idx, val);
  let loaded = mem_load_u64(idx);
  (written ^ loaded) + loaded
}
"#;
    let word_wire = compile_surface_to_wire(word_src);
    let wasm_art = compiler
        .compile_module(&word_wire, TargetTriple::Wasm32Wasi)
        .expect("Wasm32Wasi compilation of word mem intrinsics must succeed");
    let wat = wasm_art.target_text.as_ref().unwrap();
    assert!(wat.contains("(memory (export \"memory\") 8 8)"));
    assert!(!wat.contains("(import "));
    assert!(wat.contains("(i32.const 65535)"));
    assert!(wat.contains("(i32.const 3)"));
    assert!(wat.contains("(i32.shl)"));
    assert!(wat.contains("(i64.load offset=0 align=8)"));
    assert!(wat.contains("(i64.store offset=0 align=8)"));

    for llvm_triple in [TargetTriple::X86_64Native, TargetTriple::Aarch64Native] {
        let llvm_art = compiler
            .compile_module(&word_wire, llvm_triple)
            .expect("LLVM IR emission for word mem intrinsics must succeed");
        let ir = llvm_art.target_text.as_ref().unwrap();
        assert!(ir.contains("@__axiom_linear_mem = internal global [65536 x i64] zeroinitializer"));
        assert!(ir.contains("load i64, i64*"));
        assert!(ir.contains("store i64 "));
        validate_ssa(ir).expect("LLVM IR SSA validation must pass");
    }

    // Verify OOB index masking (`u64::MAX` -> word 65535) never traps in Wasm
    let exec = WasmCompiler::new();
    let payload: u64 = 0xCAFE_BABE_DEAD_BEEFu64;
    let (res, _) = exec
        .execute_live(
            &wasm_art.target_bytes,
            "store_then_load",
            &[Val::I64(u64::MAX as i64), Val::I64(payload as i64)],
            Some(50_000),
        )
        .expect("OOB word index must be masked cleanly without trap");
    assert_eq!(res[0].i64().map(|v| v as u64), Some(payload));
}

#[test]
fn test_v12_wasm_vs_native_dll_256_word_theta_loop_scan_parity() {
    let src = r#"
mod theta_array_scan_256

fn next_word(seed: u64, idx: u64) -> u64 with [pure] {
  let mixed = (seed + idx * 11400714819323198485) ^ ((idx + 1) * 13787848793156543929);
  mixed ^ (mixed / 536870912)
}

fn populate_words(seed: u64, count: u64) -> u64 with [pure] {
  loop (i = 0, last = 0; i < count; i + 1, mem_store_u64(i, next_word(seed, i)))
}

fn scan_sum_u64(count: u64) -> u64 with [pure] {
  loop (i = 0, sum = 0; i < count; i + 1, sum + mem_load_u64(i))
}

fn scan_xor_u64(count: u64) -> u64 with [pure] {
  loop (i = 0, acc = 0; i < count; i + 1, ((acc * 2) | (acc / 9223372036854775808)) ^ mem_load_u64(i))
}

fn high_slot_probe(val_mid: u64, val_top: u64) -> u64 with [pure] {
  let a = mem_store_u64(8192, val_mid);
  let b = mem_store_u64(65535, val_top);
  loop (k = 0, total = 0; k < 2; k + 1, total + (if k == 0 then { mem_load_u64(8192) } else { mem_load_u64(65535) })) + (a - val_mid) + (b - val_top)
}
"#;

    let wire_mod = compile_surface_to_wire(src);
    let compiler = AxiomBackendCompiler::new();
    let wasm_art = compiler
        .compile_module(&wire_mod, TargetTriple::Wasm32Wasi)
        .expect("Wasm32Wasi compilation must succeed");
    let cdylib_art = compiler
        .compile_module(&wire_mod, TargetTriple::NativeCdylib)
        .expect("NativeCdylib compilation must succeed");

    let rust_src = cdylib_art
        .target_text
        .as_ref()
        .expect("Native Rust source attached");
    assert!(rust_src.contains("#![forbid(unsafe_code)]"));
    assert!(rust_src.contains("static AXIOM_LINEAR_MEM"));
    assert!(rust_src.contains("pub extern \"C\" fn axiom_mem_write_u64"));
    assert!(rust_src.contains("pub extern \"C\" fn axiom_mem_read_u64"));
    assert!(rust_src.contains("pub extern \"C\" fn axiom_mem_reset"));
    assert_zero_standalone_forbidden_kw(rust_src);

    let c_hdr = emit_c_header(&wire_mod);
    assert!(c_hdr.contains("uint64_t axiom_mem_write_u64(uint64_t idx, uint64_t val);"));
    assert!(c_hdr.contains("uint64_t axiom_mem_read_u64(uint64_t idx);"));
    assert!(c_hdr.contains("uint64_t axiom_mem_reset(void);"));

    // Stage 256 deterministic 64-bit words (including high-bit values >= 2^63) into Wasm linear memory
    let host_staged: Vec<u64> = (0u64..256)
        .map(|i| {
            0x8000_0000_0000_0000u64
                .wrapping_add(i.wrapping_mul(0x517C_C1B7_2722_0A95u64))
                ^ (i << 24)
        })
        .collect();

    let cfg = SandboxConfig {
        default_fuel: 5_000_000,
        max_fuel: 10_000_000,
        ..SandboxConfig::default()
    };
    let host = WitHost::new(cfg);
    let mut wasm_inst = host
        .instantiate(&wasm_art.target_bytes)
        .expect("Wasm instance must instantiate");
    let wasm_mem = wasm_inst.memory.expect("Wasm linear memory exported");

    let mut staged_le_bytes = Vec::with_capacity(256 * 8);
    for &w in &host_staged {
        staged_le_bytes.extend_from_slice(&w.to_le_bytes());
    }
    wasm_mem
        .write_bytes(&mut wasm_inst.store, 0, &staged_le_bytes)
        .expect("Host write_bytes to Wasm memory must succeed");

    let (w_staged_sum, _) = wasm_inst
        .invoke("scan_sum_u64", &[Val::I64(256)], Some(2_000_000))
        .unwrap();
    let (w_staged_xor, _) = wasm_inst
        .invoke("scan_xor_u64", &[Val::I64(256)], Some(2_000_000))
        .unwrap();
    let expected_staged_sum = w_staged_sum[0].i64().unwrap() as u64;
    let expected_staged_xor = w_staged_xor[0].i64().unwrap() as u64;

    // Now populate 256 words inside guest via `mem_store_u64` + `core.theta`
    let seed: u64 = 0xA5A5_5A5A_F0F0_0F0Fu64;
    let (w_pop_last, _) = wasm_inst
        .invoke(
            "populate_words",
            &[Val::I64(seed as i64), Val::I64(256)],
            Some(2_000_000),
        )
        .unwrap();
    let (w_pop_sum, _) = wasm_inst
        .invoke("scan_sum_u64", &[Val::I64(256)], Some(2_000_000))
        .unwrap();
    let (w_pop_xor, _) = wasm_inst
        .invoke("scan_xor_u64", &[Val::I64(256)], Some(2_000_000))
        .unwrap();
    let (w_high_probe, _) = wasm_inst
        .invoke(
            "high_slot_probe",
            &[Val::I64(0x1111_2222_3333_4444), Val::I64(0x2222_3333_4444_5555)],
            Some(500_000),
        )
        .unwrap();

    let wasm_post_bytes = wasm_mem
        .read_bytes(&wasm_inst.store, 0, 256 * 8)
        .expect("Host read_bytes from Wasm memory must succeed");
    let wasm_post_words: Vec<u64> = wasm_post_bytes
        .as_chunks::<8>()
        .0
        .iter()
        .map(|&c| u64::from_le_bytes(c))
        .collect();

    let expected_pop_last = w_pop_last[0].i64().unwrap() as u64;
    let expected_pop_sum = w_pop_sum[0].i64().unwrap() as u64;
    let expected_pop_xor = w_pop_xor[0].i64().unwrap() as u64;
    let expected_high_probe = w_high_probe[0].i64().unwrap() as u64;
    assert_eq!(expected_high_probe, 0x3333_5555_7777_9999u64);

    // Execute identical sequence against Native `.dll` via generated Python `ctypes` wrapper!
    let temp_dir = make_temp_test_dir("axiom_v12_scan256");
    let lib_file = format!("theta_array_scan_256.{}", native_cdylib_extension());
    fs::write(temp_dir.join(&lib_file), &cdylib_art.target_bytes).unwrap();
    fs::write(
        temp_dir.join("theta_array_scan_256_ctypes.py"),
        emit_python_ctypes_wrapper(&wire_mod, &lib_file),
    )
    .unwrap();
    fs::write(
        temp_dir.join("staged_in.json"),
        serde_json::to_string(&host_staged).unwrap(),
    )
    .unwrap();
    fs::write(
        temp_dir.join("expected_out.json"),
        serde_json::to_string(&wasm_post_words).unwrap(),
    )
    .unwrap();

    let py_script = format!(
        r#"
import json, sys
from pathlib import Path

d = Path(sys.argv[1])
sys.path.insert(0, str(d))
import theta_array_scan_256_ctypes as m

assert m.HAS_LINEAR_MEMORY is True
staged = json.loads((d / "staged_in.json").read_text())
expected_words = json.loads((d / "expected_out.json").read_text())

m.axiom_mem_reset()
m.upload_u64_buffer(0, staged)
assert m.download_u64_buffer(0, 256) == staged

assert m.scan_sum_u64(256) == {expected_staged_sum}
assert m.scan_xor_u64(256) == {expected_staged_xor}

pop_last = m.populate_words({seed}, 256)
assert pop_last == {expected_pop_last}
assert m.scan_sum_u64(256) == {expected_pop_sum}
assert m.scan_xor_u64(256) == {expected_pop_xor}
assert m.download_u64_buffer(0, 256) == expected_words

assert m.high_slot_probe(0x1111222233334444, 0x2222333344445555) == {expected_high_probe}
assert m.axiom_mem_read_u64(8192) == 0x1111222233334444
assert m.axiom_mem_read_u64(65535) == 0x2222333344445555

assert m.axiom_mem_reset() == 0
assert m.download_u64_buffer(0, 256) == [0] * 256
print("V12_SCAN_256_PARITY_OK")
"#
    );

    let py_out = Command::new(find_python_executable())
        .arg("-c")
        .arg(&py_script)
        .arg(&temp_dir)
        .output()
        .expect("Python ctypes process must execute");
    let _ = fs::remove_dir_all(&temp_dir);

    assert!(
        py_out.status.success(),
        "Native 256-word parity check failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&py_out.stdout),
        String::from_utf8_lossy(&py_out.stderr)
    );
    assert!(String::from_utf8_lossy(&py_out.stdout).contains("V12_SCAN_256_PARITY_OK"));
}

#[test]
fn test_v12_multi_module_linked_native_cdylib_hash_table_engine_parity() {
    let hash_src = r#"
mod hash

fn fnv_mix(key: u64) -> u64 with [pure] {
  let h1 = (key ^ 14695981039346656037) * 1099511628211;
  h1 ^ (h1 / 4294967296)
}

fn slot_base(key: u64) -> u64 with [pure] {
  (fnv_mix(key) & 127) * 2
}
"#;

    let table_src = r#"
mod table

fn hash__fnv_mix(key: u64) -> u64 with [pure] {
  extern_import()
}

fn hash__slot_base(key: u64) -> u64 with [pure] {
  extern_import()
}

fn put(key: u64, val: u64) -> u64 with [pure] {
  let base = hash__slot_base(key);
  let tag = hash__fnv_mix(key) | 1;
  let s0 = mem_store_u64(base, tag);
  let s1 = mem_store_u64(base + 1, val);
  (s0 ^ s1) ^ s0
}

fn get(key: u64) -> u64 with [pure] {
  let base = hash__slot_base(key);
  let expected_tag = hash__fnv_mix(key) | 1;
  if mem_load_u64(base) == expected_tag then {
    mem_load_u64(base + 1)
  } else {
    0
  }
}

fn checksum_slots(slot_words: u64) -> u64 with [pure] {
  loop (i = 0, acc = 0; i < slot_words; i + 1, acc ^ (mem_load_u64(i) + i * 1315423911))
}
"#;

    let engine_src = r#"
mod engine

fn hash__fnv_mix(key: u64) -> u64 with [pure] {
  extern_import()
}

fn hash__slot_base(key: u64) -> u64 with [pure] {
  extern_import()
}

fn table__put(key: u64, val: u64) -> u64 with [pure] {
  extern_import()
}

fn table__get(key: u64) -> u64 with [pure] {
  extern_import()
}

fn table__checksum_slots(slot_words: u64) -> u64 with [pure] {
  extern_import()
}

fn run_batch(seed: u64, count: u64) -> u64 with [pure] {
  let inserted = loop (i = 0, acc = 0; i < count; i + 1, acc + table__put(seed + i * 17, (i + 1) * 1000 + (hash__fnv_mix(i) & 255)));
  let queried = loop (j = 0, qsum = 0; j < count; j + 1, qsum + table__get(seed + j * 17));
  (inserted ^ queried) + table__checksum_slots(256)
}

fn lookup_key(key: u64) -> u64 with [pure] {
  table__get(key)
}

fn peek_shared_table_val(key: u64) -> u64 with [pure] {
  let base = hash__slot_base(key);
  mem_load_u64(base + 1)
}
"#;

    let hash_wire = compile_surface_to_wire(hash_src);
    let table_wire = compile_surface_to_wire(table_src);
    let engine_wire = compile_surface_to_wire(engine_src);

    // 1. Compile all 3 modules to Wasm and execute via `WitHost::instantiate_linked`
    let compiler = AxiomBackendCompiler::new();
    let hash_wasm = compiler
        .compile_module(&hash_wire, TargetTriple::Wasm32Wasi)
        .unwrap();
    let table_wasm = compiler
        .compile_module(&table_wire, TargetTriple::Wasm32Wasi)
        .unwrap();
    let engine_wasm = compiler
        .compile_module(&engine_wire, TargetTriple::Wasm32Wasi)
        .unwrap();

    let deps = [
        LinkedModuleSpec {
            module_name: "hash",
            wasm_bytes: &hash_wasm.target_bytes,
            pcc_bundle_json: None,
        },
        LinkedModuleSpec {
            module_name: "table",
            wasm_bytes: &table_wasm.target_bytes,
            pcc_bundle_json: None,
        },
    ];
    let cfg = SandboxConfig {
        default_fuel: 5_000_000,
        max_fuel: 10_000_000,
        ..SandboxConfig::default()
    };
    let host = WitHost::new(cfg);
    let mut linked_wasm = host
        .instantiate_linked(&engine_wasm.target_bytes, None, &deps, false)
        .expect("3-module linked Wasm instantiation must succeed");

    let seed: u64 = 4242;
    let count: u64 = 12;
    let (w_batch, _) = linked_wasm
        .invoke(
            "run_batch",
            &[Val::I64(seed as i64), Val::I64(count as i64)],
            Some(3_000_000),
        )
        .unwrap();
    let wasm_batch_digest = w_batch[0].i64().unwrap() as u64;

    let mut wasm_lookups = Vec::new();
    for j in 0..count {
        let key = seed + j * 17;
        let (w_val, _) = linked_wasm
            .invoke("lookup_key", &[Val::I64(key as i64)], Some(200_000))
            .unwrap();
        wasm_lookups.push((key, w_val[0].i64().unwrap() as u64));
    }
    let (w_miss, _) = linked_wasm
        .invoke("lookup_key", &[Val::I64(999_999_999)], Some(200_000))
        .unwrap();
    assert_eq!(w_miss[0].i64(), Some(0));

    // 2. Compile linked native `.dll` across `[hash, table, engine]` sharing one `AXIOM_LINEAR_MEM`
    let modules = vec![
        ("hash".to_string(), hash_wire),
        ("table".to_string(), table_wire),
        ("engine".to_string(), engine_wire),
    ];

    let linked_rs = emit_linked_rust_source(&modules, "engine")
        .expect("emit_linked_rust_source must succeed");
    assert!(linked_rs.contains("#![forbid(unsafe_code)]"));
    assert!(linked_rs.contains("static AXIOM_LINEAR_MEM"));
    assert!(linked_rs.contains("pub mod __axmod_hash"));
    assert!(linked_rs.contains("pub mod __axmod_table"));
    assert!(linked_rs.contains("pub mod __axmod_engine"));
    assert!(linked_rs.contains("super::__axmod_hash::fnv_mix"));
    assert!(linked_rs.contains("super::__axmod_table::put"));
    assert!(linked_rs.contains("super::__axmod_table::get"));
    assert_zero_standalone_forbidden_kw(&linked_rs);

    let linked_dll = compile_linked_native_cdylib(&modules, "engine")
        .expect("compile_linked_native_cdylib must succeed");
    let linked_hdr = emit_c_header_for_modules(&modules, "engine").unwrap();
    assert!(linked_hdr.contains("uint64_t run_batch("));
    assert!(linked_hdr.contains("uint64_t axiom_mem_read_u64("));

    let temp_dir = make_temp_test_dir("axiom_v12_linked3");
    let lib_file = format!("engine.{}", native_cdylib_extension());
    fs::write(temp_dir.join(&lib_file), &linked_dll).unwrap();
    let py_wrapper = emit_python_ctypes_wrapper_for_modules(&modules, "engine", &lib_file)
        .expect("emit_python_ctypes_wrapper_for_modules must succeed");
    fs::write(temp_dir.join("engine_ctypes.py"), py_wrapper).unwrap();
    fs::write(
        temp_dir.join("expected_lookups.json"),
        serde_json::to_string(&wasm_lookups).unwrap(),
    )
    .unwrap();

    let py_script = format!(
        r#"
import json, sys
from pathlib import Path

d = Path(sys.argv[1])
sys.path.insert(0, str(d))
import engine_ctypes as eng

eng.axiom_mem_reset()
digest = eng.run_batch({seed}, {count})
assert digest == {wasm_batch_digest}, f"batch mismatch: {{digest}} != {wasm_batch_digest}"

expected_lookups = json.loads((d / "expected_lookups.json").read_text())
for key, expected_val in expected_lookups:
    got = eng.lookup_key(key)
    assert got == expected_val, f"lookup({{key}}): {{got}} != {{expected_val}}"
    # Verify `engine` directly observes `table`'s writes in shared AXIOM_LINEAR_MEM!
    shared_peek = eng.peek_shared_table_val(key)
    assert shared_peek == expected_val, f"shared mem peek({{key}}): {{shared_peek}} != {{expected_val}}"

assert eng.lookup_key(999999999) == 0

raw_buf = eng.download_u64_buffer(0, 256)
assert any(w != 0 for w in raw_buf), "Shared AXIOM_LINEAR_MEM must contain non-zero table entries"
print("V12_LINKED_3MOD_PARITY_OK")
"#
    );

    let py_out = Command::new(find_python_executable())
        .arg("-c")
        .arg(&py_script)
        .arg(&temp_dir)
        .output()
        .expect("Python linked ctypes execution must launch");
    let _ = fs::remove_dir_all(&temp_dir);

    assert!(
        py_out.status.success(),
        "3-module linked native parity failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&py_out.stdout),
        String::from_utf8_lossy(&py_out.stderr)
    );
    assert!(String::from_utf8_lossy(&py_out.stdout).contains("V12_LINKED_3MOD_PARITY_OK"));
}

#[test]
fn test_v12_byte_and_word_arena_little_endian_coherence() {
    let src = r#"
mod le_coherence

fn wasm_mem_load_u8(addr: u64) -> u64 with [pure] {
  extern_import()
}

fn wasm_mem_store_u8(addr: u64, byte: u64) -> u64 with [pure] {
  extern_import()
}

fn pack_bytes_read_word(word_idx: u64) -> u64 with [pure] {
  let base = word_idx * 8;
  let b0 = wasm_mem_store_u8(base, 17);
  let b1 = wasm_mem_store_u8(base + 1, 34);
  let b2 = wasm_mem_store_u8(base + 2, 51);
  let b3 = wasm_mem_store_u8(base + 3, 68);
  let b4 = wasm_mem_store_u8(base + 4, 85);
  let b5 = wasm_mem_store_u8(base + 5, 102);
  let b6 = wasm_mem_store_u8(base + 6, 119);
  let b7 = wasm_mem_store_u8(base + 7, 136);
  mem_load_u64(word_idx) + (b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 - 612)
}

fn store_word_sum_bytes(word_idx: u64, word_val: u64) -> u64 with [pure] {
  let w = mem_store_u64(word_idx, word_val);
  let base = word_idx * 8;
  loop (k = 0, scale = 1, acc = 0; k < 8; k + 1, scale * 256, acc | (wasm_mem_load_u8(base + k) * scale)) + (w - word_val)
}
"#;

    let wire_mod = compile_surface_to_wire(src);
    let compiler = AxiomBackendCompiler::new();
    let wasm_art = compiler
        .compile_module(&wire_mod, TargetTriple::Wasm32Wasi)
        .unwrap();
    let cdylib_art = compiler
        .compile_module(&wire_mod, TargetTriple::NativeCdylib)
        .unwrap();

    let exec = WasmCompiler::new();
    let (w_pack, _) = exec
        .execute_live(&wasm_art.target_bytes, "pack_bytes_read_word", &[Val::I64(7)], Some(100_000))
        .unwrap();
    let expected_packed = w_pack[0].i64().unwrap() as u64;
    assert_eq!(expected_packed, 0x8877_6655_4433_2211u64);

    let sample_word: u64 = 0xFEDC_BA98_7654_3210u64;
    let (w_unpack, _) = exec
        .execute_live(
            &wasm_art.target_bytes,
            "store_word_sum_bytes",
            &[Val::I64(9), Val::I64(sample_word as i64)],
            Some(100_000),
        )
        .unwrap();
    assert_eq!(w_unpack[0].i64().unwrap() as u64, sample_word);

    let temp_dir = make_temp_test_dir("axiom_v12_le_coherence");
    let lib_file = format!("le_coherence.{}", native_cdylib_extension());
    fs::write(temp_dir.join(&lib_file), &cdylib_art.target_bytes).unwrap();
    fs::write(
        temp_dir.join("le_coherence_ctypes.py"),
        emit_python_ctypes_wrapper(&wire_mod, &lib_file),
    )
    .unwrap();

    let py_script = format!(
        r#"
import sys
sys.path.insert(0, sys.argv[1])
import le_coherence_ctypes as m

m.axiom_mem_reset()
assert m.pack_bytes_read_word(7) == {expected_packed}
assert m.axiom_mem_read_u64(7) == {expected_packed}
assert m.store_word_sum_bytes(9, {sample_word}) == {sample_word}
print("V12_LE_COHERENCE_OK")
"#
    );

    let py_out = Command::new(find_python_executable())
        .arg("-c")
        .arg(&py_script)
        .arg(&temp_dir)
        .output()
        .unwrap();
    let _ = fs::remove_dir_all(&temp_dir);

    assert!(
        py_out.status.success(),
        "LE coherence test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&py_out.stdout),
        String::from_utf8_lossy(&py_out.stderr)
    );
    assert!(String::from_utf8_lossy(&py_out.stdout).contains("V12_LE_COHERENCE_OK"));
}
