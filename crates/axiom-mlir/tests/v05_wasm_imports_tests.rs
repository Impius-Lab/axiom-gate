#![forbid(unsafe_code)]

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::parse_surface;
use axiom_ffi::{LinkedModuleSpec, WasmVal, WitHost};
use axiom_mlir::{AxiomBackendCompiler, BackendCompiler, TargetTriple};

fn compile_axiom_surface(src: &str, target: TargetTriple) -> axiom_mlir::CompiledArtifact {
    let surface = parse_surface(src).expect("AXIOM surface should parse cleanly");
    let wire = surface_to_wire(&surface).expect("Surface-to-Wire isomorphism should succeed");
    AxiomBackendCompiler::new()
        .compile_module(&wire, target)
        .expect("MLIR backend compilation should succeed")
}

#[test]
fn test_v05_wasm_import_emission_and_strict_wat_section_ordering() {
    // Mixes:
    // 1. `<mod>__<fn>` cross-module calls (`axiom_std__clamp_u64`, `geom_math__aabb_min`, `crypto_math__fnv1a_step`)
    // 2. Non-`__` legacy single-underscore helper call (`external_helper_one`) which must stay a local zero-stub
    // 3. Local function definitions
    let root_src = r#"
mod app_root

fn compute_pipeline(x: u64, lo: u64, hi: u64) -> u64 with [pure] {
  let clamped = axiom_std__clamp_u64(x, lo, hi);
  let bounded = geom_math__aabb_min(clamped, hi);
  let hashed = crypto_math__fnv1a_step(14695981039346656037, bounded);
  let stub_val = external_helper_one(hashed);
  hashed + stub_val
}
"#;

    let art = compile_axiom_surface(root_src, TargetTriple::Wasm32Wasi);
    let wat_text = art
        .target_text
        .as_deref()
        .expect("Wasm32Wasi target must emit textual WAT");

    // Binary `.wasm` magic header check (`\0asm`)
    assert!(
        art.target_bytes.starts_with(b"\0asm"),
        "Compiled Wasm artifact must begin with \\0asm binary header"
    );

    // Verify genuine WebAssembly `(import "<mod>" "<fn>" ...)` entries exist for all 3 cross-module callees
    let imp_std = wat_text
        .find("(import \"axiom_std\" \"clamp_u64\" (func $axiom_std__clamp_u64")
        .expect("Missing (import \"axiom_std\" \"clamp_u64\" ...)");
    let imp_geom = wat_text
        .find("(import \"geom_math\" \"aabb_min\" (func $geom_math__aabb_min")
        .expect("Missing (import \"geom_math\" \"aabb_min\" ...)");
    let imp_crypto = wat_text
        .find("(import \"crypto_math\" \"fnv1a_step\" (func $crypto_math__fnv1a_step")
        .expect("Missing (import \"crypto_math\" \"fnv1a_step\" ...)");

    // CRITICAL WAT ORDERING INVARIANT:
    // Every `(import ...)` MUST appear strictly before `(memory ...)`, `(global $__sp ...)`,
    // local helper stubs (`$external_helper_one`), and defined `(func $compute_pipeline ...)`.
    let mem_pos = wat_text
        .find("(memory (export \"memory\")")
        .expect("Missing exported linear memory declaration");
    let global_pos = wat_text
        .find("(global $__sp")
        .expect("Missing stack pointer global declaration");
    let helper_stub_pos = wat_text
        .find("(func $external_helper_one")
        .expect("Non-`__` helper should still emit local zero-stub after globals");
    let defined_fn_pos = wat_text
        .find("(func $compute_pipeline")
        .expect("Missing defined local function $compute_pipeline");

    let max_import_pos = imp_std.max(imp_geom).max(imp_crypto);
    assert!(
        max_import_pos < mem_pos,
        "WAT violation: all (import ...) entries must precede (memory ...):\n{wat_text}"
    );
    assert!(
        mem_pos < global_pos,
        "WAT violation: (memory ...) must precede (global $__sp ...):\n{wat_text}"
    );
    assert!(
        global_pos < helper_stub_pos && helper_stub_pos < defined_fn_pos,
        "WAT violation: local helper stubs and defined functions must follow globals:\n{wat_text}"
    );

    // Ensure `<mod>__<fn>` imports were NOT also emitted as local `(func $axiom_std__clamp_u64 (param ...)` definitions
    assert!(
        !wat_text.contains("\n  (func $axiom_std__clamp_u64 "),
        "Imported symbol must not have a duplicate local (func ...) body:\n{wat_text}"
    );
}

#[test]
fn test_v05_extern_import_contract_stubs_in_wasm_and_llvm() {
    let src_with_stubs = r#"
mod geometry_client

fn geom_math__aabb_min(a: u64, b: u64) -> u64 with [pure]
  ens ret <= a
  ens ret <= b {
  extern_import()
}

fn axiom_std__clamp_u64(x: u64, lo: u64, hi: u64) -> u64 with [pure]
  req lo <= hi
  ens ret >= lo
  ens ret <= hi {
  extern_import()
}

fn clipped_min(v: u64, bound: u64) -> u64 with [pure]
  req bound >= 10
  ens ret <= bound {
  let c = axiom_std__clamp_u64(v, 0, bound);
  geom_math__aabb_min(c, bound)
}
"#;

    // 1. Wasm32Wasi target: emits `(import ...)` and NO local `(func $geom_math__aabb_min (export ...))`
    let wasm_art = compile_axiom_surface(src_with_stubs, TargetTriple::Wasm32Wasi);
    let wat = wasm_art.target_text.as_deref().unwrap();
    assert!(wat.contains("(import \"geom_math\" \"aabb_min\" (func $geom_math__aabb_min (param i64) (param i64) (result i64)))"));
    assert!(wat.contains("(import \"axiom_std\" \"clamp_u64\" (func $axiom_std__clamp_u64 (param i64) (param i64) (param i64) (result i64)))"));
    assert!(!wat.contains("(export \"geom_math__aabb_min\")"));
    assert!(!wat.contains("(export \"axiom_std__clamp_u64\")"));
    assert!(wat.contains("(func $clipped_min (export \"clipped_min\")"));

    // 2. X86_64Native LLVM IR target: emits `declare fastcc i64 @...` and NO `define ... @geom_math__aabb_min`
    let llvm_art = compile_axiom_surface(src_with_stubs, TargetTriple::X86_64Native);
    let ll = llvm_art.target_text.as_deref().unwrap();
    assert!(
        ll.contains("declare fastcc i64 @geom_math__aabb_min(i64, i64)"),
        "LLVM IR must declare external contract stub:\n{ll}"
    );
    assert!(
        ll.contains("declare fastcc i64 @axiom_std__clamp_u64(i64, i64, i64)"),
        "LLVM IR must declare external clamp stub:\n{ll}"
    );
    assert!(
        !ll.contains("define fastcc i64 @geom_math__aabb_min"),
        "LLVM IR must not define body for extern_import stub:\n{ll}"
    );
    assert!(
        ll.contains("define fastcc i64 @clipped_min"),
        "LLVM IR must define local caller function:\n{ll}"
    );
}

#[test]
fn test_v05_end_to_end_axiom_multimodule_compile_and_execute() {
    let std_src = r#"
mod axiom_std

fn clamp_u64(x: u64, lo: u64, hi: u64) -> u64 with [pure]
  req lo <= hi
  ens ret >= lo
  ens ret <= hi {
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
"#;

    let geom_src = r#"
mod geom_math

fn aabb_min(a: u64, b: u64) -> u64 with [pure]
  ens ret <= a
  ens ret <= b {
  if a <= b then {
    a
  } else {
    b
  }
}
"#;

    let crypto_src = r#"
mod crypto_math

fn fnv1a_step(hash: u64, byte_val: u64) -> u64 with [pure]
  ens ret == (hash ^ byte_val) * 1099511628211 {
  (hash ^ byte_val) * 1099511628211
}
"#;

    let app_src = r#"
mod pipeline_app

fn axiom_std__clamp_u64(x: u64, lo: u64, hi: u64) -> u64 with [pure]
  req lo <= hi
  ens ret >= lo
  ens ret <= hi {
  extern_import()
}

fn geom_math__aabb_min(a: u64, b: u64) -> u64 with [pure]
  ens ret <= a
  ens ret <= b {
  extern_import()
}

fn crypto_math__fnv1a_step(hash: u64, byte_val: u64) -> u64 with [pure]
  ens ret == (hash ^ byte_val) * 1099511628211 {
  extern_import()
}

fn run_pipeline(raw_coord: u64, other_coord: u64) -> u64 with [pure] {
  let c = axiom_std__clamp_u64(raw_coord, 10, 100);
  let m = geom_math__aabb_min(c, other_coord);
  crypto_math__fnv1a_step(14695981039346656037, m)
}
"#;

    let std_wasm = compile_axiom_surface(std_src, TargetTriple::Wasm32Wasi).target_bytes;
    let geom_wasm = compile_axiom_surface(geom_src, TargetTriple::Wasm32Wasi).target_bytes;
    let crypto_wasm = compile_axiom_surface(crypto_src, TargetTriple::Wasm32Wasi).target_bytes;
    let app_wasm = compile_axiom_surface(app_src, TargetTriple::Wasm32Wasi).target_bytes;

    let deps = [
        LinkedModuleSpec {
            module_name: "axiom_std",
            wasm_bytes: &std_wasm,
            pcc_bundle_json: None,
        },
        LinkedModuleSpec {
            module_name: "geom_math",
            wasm_bytes: &geom_wasm,
            pcc_bundle_json: None,
        },
        LinkedModuleSpec {
            module_name: "crypto_math",
            wasm_bytes: &crypto_wasm,
            pcc_bundle_json: None,
        },
    ];

    let mut host =
        WitHost::from_linked_with_fuel(&app_wasm, None, &deps, false, 1_000_000).unwrap();
    let inst = host.instance_mut().unwrap();

    // raw_coord = 250 -> clamped to 100; aabb_min(100, 42) -> 42; fnv1a_step(CBF29CE484222325, 42)
    let (outs, stats) = inst
        .invoke("run_pipeline", &[WasmVal::I64(250), WasmVal::I64(42)], Some(500_000))
        .expect("Cross-module pipeline execution must succeed");

    let expected_hash = (14695981039346656037_u64 ^ 42_u64).wrapping_mul(1099511628211_u64);
    let actual_u64 = outs[0].i64().unwrap() as u64;
    assert_eq!(actual_u64, expected_hash);
    assert!(stats.fuel_consumed > 0, "Shared fuel meter must record cross-module execution gas");
}
