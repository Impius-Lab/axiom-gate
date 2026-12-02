#![forbid(unsafe_code)]

//! AXIOM v4.0 Production Readiness — Multi-Carrier Loop & Built-In Intrinsics Cross-Target Suite.
//!
//! Covers:
//! 1. Removal of legacy demo PTX template.
//! 2. Multi-carrier `loop(...)` (`LetMut`/`AssignMut` Surface desugaring AND direct `k >= 2`
//!    `core.theta` + `core.tuple`) simultaneous carrier updates across `WireInterpreter`,
//!    `Wasm32Wasi`, `NativeCdylib` (`.dll`), `X86_64Native`/`Aarch64Native` LLVM IR (`.ll`),
//!    and `CudaSm86Ptx` (`.ptx`).
//! 3. Exact IEEE-754 `f64` math intrinsics (`abs_f64`, `min_f64`, `max_f64`, `floor_f64`,
//!    `sqrt_f64`, `rsqrt_f64`, `fma_f64`, `sin_f64`, `cos_f64`, `exp_f64`) with `<= 1 ULP`
//!    deterministic cross-target parity across `WireInterpreter == Wasm == Native .dll` (and
//!    NVIDIA `sm_86` GPU via `nvcuda` when hardware is available).
//! 4. Fast shader `f32` math intrinsics, all 7 scalar casts, `pack_bgra8_f32`, typed float
//!    linear-memory intrinsics (`mem_load_f64`/`mem_store_f64`/`mem_load_f32`/`mem_store_f32`),
//!    read-only slice intrinsics (`slice_load_f32`/`slice_load_f64`), transitive `ptr_ro_slice`
//!    propagation across inlined `.axiom` helpers, and 2D SIMT grid `kernel2d__<fn>` PTX emission.

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::parser::parse_surface;
use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_ffi::{SandboxConfig, WitHost};
use axiom_mlir::targets::llvm::validate_ssa;
use axiom_mlir::{
    compile_cuda_ptx, emit_python_ctypes_wrapper, native_cdylib_extension, AxiomBackendCompiler,
    BackendCompiler, TargetTriple,
};
use axiom_runtime::{RuntimeValue, WireInterpreter};
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use wasmi::Val;

static V40_TEST_SEQ: AtomicU64 = AtomicU64::new(1);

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
    let id = V40_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("{prefix}_{}_{id}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("temp test dir creation must succeed");
    dir
}

fn compile_surface_to_wire(src: &str) -> WireModule {
    let parsed = parse_surface(src).expect("AXIOM surface parse must succeed");
    surface_to_wire(&parsed).expect("AXIOM surface_to_wire must succeed")
}

fn ulp_distance_f64(a: f64, b: f64) -> u64 {
    if a == 0.0 && b == 0.0 {
        return 0;
    }
    assert!(
        a.is_finite() && b.is_finite(),
        "Expected finite f64 values, got a={a}, b={b}"
    );
    let to_ordered = |x: f64| -> i64 {
        let bits = x.to_bits() as i64;
        if bits < 0 {
            i64::MIN - bits
        } else {
            bits
        }
    };
    (to_ordered(a) as i128 - to_ordered(b) as i128).unsigned_abs() as u64
}

fn ulp_distance_f32(a: f32, b: f32) -> u32 {
    if a == 0.0 && b == 0.0 {
        return 0;
    }
    assert!(
        a.is_finite() && b.is_finite(),
        "Expected finite f32 values, got a={a}, b={b}"
    );
    let to_ordered = |x: f32| -> i32 {
        let bits = x.to_bits() as i32;
        if bits < 0 {
            i32::MIN - bits
        } else {
            bits
        }
    };
    (to_ordered(a) as i64 - to_ordered(b) as i64).unsigned_abs() as u32
}

fn rv_to_f64(rv: &RuntimeValue) -> f64 {
    match rv {
        RuntimeValue::F64(bits) => f64::from_bits(*bits),
        other => panic!("Expected RuntimeValue::F64, got {other:?}"),
    }
}

fn rv_to_f32(rv: &RuntimeValue) -> f32 {
    rv_to_f64(rv) as f32
}

fn rv_to_u64(rv: &RuntimeValue) -> u64 {
    match rv {
        RuntimeValue::U64(v) => *v,
        RuntimeValue::I64(v) => *v as u64,
        other => panic!("Expected integer RuntimeValue, got {other:?}"),
    }
}

#[test]
fn test_v40_openworld_ptx_template_deleted() {
    let legacy_path = workspace_root()
        .join("crates")
        .join("axiom-mlir")
        .join("src")
        .join("targets")
        .join("cuda_openworld_ptx.rs");
    assert!(
        !legacy_path.exists(),
        "Legacy demo template must be deleted: {}",
        legacy_path.display()
    );
}

#[inline(never)]
fn build_raw_theta3_func() -> WireFunc {
    let raw_theta_body = WireExpr::DialectOp {
        dialect: "core".to_string(),
        op: "theta".to_string(),
        args: vec![
            WireExpr::ConstU64(0),
            WireExpr::Var(0),
            WireExpr::ConstF64((0.0_f64).to_bits()),
            WireExpr::Binary(
                "<".to_string(),
                Box::new(WireExpr::Var(2)),
                Box::new(WireExpr::Var(4)),
            ),
            WireExpr::DialectOp {
                dialect: "core".to_string(),
                op: "tuple".to_string(),
                args: vec![
                    WireExpr::Add(Box::new(WireExpr::Var(2)), Box::new(WireExpr::ConstU64(1))),
                    WireExpr::Add(
                        Box::new(WireExpr::Mul(
                            Box::new(WireExpr::Var(1)),
                            Box::new(WireExpr::ConstF64((0.875_f64).to_bits())),
                        )),
                        Box::new(WireExpr::ConstF64((0.25_f64).to_bits())),
                    ),
                    WireExpr::Add(
                        Box::new(WireExpr::Var(0)),
                        Box::new(WireExpr::Call(
                            "sin_f64".to_string(),
                            vec![WireExpr::Add(
                                Box::new(WireExpr::Var(1)),
                                Box::new(WireExpr::Call(
                                    "i64_to_f64".to_string(),
                                    vec![WireExpr::Var(2)],
                                )),
                            )],
                        )),
                    ),
                ],
                attrs: vec![],
            },
        ],
        attrs: vec![],
    };
    WireFunc::new(
        "raw_theta3_f64",
        vec!["u64".to_string(), "f64".to_string()],
        "f64",
        vec!["pure".to_string()],
        raw_theta_body,
    )
}

#[inline(never)]
fn compile_f64_parity_artifacts(wire_mod: &WireModule) -> (Vec<u8>, Vec<u8>, String) {
    let compiler = AxiomBackendCompiler::new();
    let wasm_art = compiler
        .compile_module(wire_mod, TargetTriple::Wasm32Wasi)
        .expect("Wasm32Wasi compilation must succeed");
    let cdylib_art = compiler
        .compile_module(wire_mod, TargetTriple::NativeCdylib)
        .expect("NativeCdylib compilation must succeed");
    let ptx_art = compiler
        .compile_module(wire_mod, TargetTriple::CudaSm86Ptx)
        .expect("CudaSm86Ptx compilation must succeed");

    for llvm_triple in [TargetTriple::X86_64Native, TargetTriple::Aarch64Native] {
        let llvm_art = compiler
            .compile_module(wire_mod, llvm_triple)
            .expect("LLVM IR compilation must succeed");
        let ir = llvm_art.target_text.as_ref().unwrap();
        assert!(ir.contains("theta_cond_"));
        assert!(ir.contains("theta_step_"));
        assert!(ir.contains("@__axiom_sin_f64"));
        assert!(ir.contains("@__axiom_cos_f64"));
        assert!(ir.contains("@__axiom_exp_f64"));
        validate_ssa(ir).expect("Multi-carrier theta + f64 math LLVM IR must pass SSA check");
    }

    let ptx = ptx_art.target_text.unwrap();
    assert!(ptx.contains("fma.rn.f64"));
    assert!(ptx.contains("sqrt.rn.f64"));
    assert!(ptx.contains("cvt.rmi.f64.f64"));
    assert!(ptx.contains("0d3FE45F306DC9C883"));
    (wasm_art.target_bytes, cdylib_art.target_bytes, ptx)
}

type IntegrateCases = Vec<(f64, f64, u64)>;
type RawThetaCases = Vec<(f64, u64)>;

#[inline(never)]
fn run_f64_interp_parity(wire_mod: &WireModule) -> (IntegrateCases, RawThetaCases) {
    let mut interp = WireInterpreter::new(wire_mod);
    let fib10_interp = rv_to_u64(
        &interp
            .eval_func("simultaneous_fib_swap", vec![RuntimeValue::U64(10)])
            .unwrap(),
    );
    assert_eq!(
        fib10_interp, 144,
        "10 simultaneous Fibonacci swaps from (1,1) must equal 144"
    );

    let edge_interp = rv_to_f64(
        &interp
            .eval_func(
                "edge_guards_f64",
                vec![
                    RuntimeValue::F64((-25.0_f64).to_bits()),
                    RuntimeValue::F64((1.0e16_f64).to_bits()),
                ],
            )
            .unwrap(),
    );
    assert!(
        (edge_interp - 2.0_f64).abs() == 0.0,
        "Expected 0 + 0 + 1 + 0 + 1 = 2.0, got {edge_interp}"
    );

    let test_inputs: &[(f64, f64)] = &[
        (-3.25, 0.75),
        (-0.5, -1.25),
        (0.0, 1.0),
        (1.0, 0.625),
        (std::f64::consts::TAU, 2.5),
    ];
    let mut expected_integrate = Vec::new();
    let mut expected_raw_theta = Vec::new();
    for &(t0, gain) in test_inputs {
        let iv = rv_to_f64(
            &interp
                .eval_func(
                    "integrate_multivar_64",
                    vec![
                        RuntimeValue::F64(t0.to_bits()),
                        RuntimeValue::F64(gain.to_bits()),
                    ],
                )
                .unwrap(),
        );
        expected_integrate.push((t0, gain, iv.to_bits()));

        let rv = rv_to_f64(
            &interp
                .eval_func(
                    "raw_theta3_f64",
                    vec![RuntimeValue::U64(32), RuntimeValue::F64(t0.to_bits())],
                )
                .unwrap(),
        );
        expected_raw_theta.push((t0, rv.to_bits()));
    }
    (expected_integrate, expected_raw_theta)
}

#[inline(never)]
fn run_f64_wasm_parity(
    wasm_bytes: &[u8],
    expected_integrate: &[(f64, f64, u64)],
    expected_raw_theta: &[(f64, u64)],
) {
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(16 * 1024 * 1024)
            .spawn_scoped(s, || {
                let host = WitHost::new(SandboxConfig {
                    default_fuel: 5_000_000,
                    max_fuel: 10_000_000,
                    ..SandboxConfig::default()
                });
                let mut wasm_inst = host
                    .instantiate(wasm_bytes)
                    .expect("Wasm module must instantiate");

                let (fib10_wasm_vals, _) = wasm_inst
                    .invoke("simultaneous_fib_swap", &[Val::I64(10)], Some(500_000))
                    .unwrap();
                assert_eq!(fib10_wasm_vals[0].i64().unwrap() as u64, 144);

                let (edge_wasm_vals, _) = wasm_inst
                    .invoke(
                        "edge_guards_f64",
                        &[Val::from(-25.0_f64), Val::from(1.0e16_f64)],
                        Some(500_000),
                    )
                    .unwrap();
                let edge_wasm = f64::from(edge_wasm_vals[0].f64().unwrap());
                assert_eq!(ulp_distance_f64(2.0_f64, edge_wasm), 0);

                for &(t0, gain, exp_bits) in expected_integrate {
                    let iv = f64::from_bits(exp_bits);
                    let (wv_vals, _) = wasm_inst
                        .invoke(
                            "integrate_multivar_64",
                            &[Val::from(t0), Val::from(gain)],
                            Some(2_000_000),
                        )
                        .unwrap();
                    let wv = f64::from(wv_vals[0].f64().unwrap());
                    let ulps = ulp_distance_f64(iv, wv);
                    assert!(
                        ulps <= 1,
                        "integrate_multivar_64({t0}, {gain}) ULP drift {ulps} > 1: interp={iv:?} wasm={wv:?}"
                    );
                }

                for &(t0, exp_bits) in expected_raw_theta {
                    let rv = f64::from_bits(exp_bits);
                    let (rw_vals, _) = wasm_inst
                        .invoke(
                            "raw_theta3_f64",
                            &[Val::I64(32), Val::from(t0)],
                            Some(2_000_000),
                        )
                        .unwrap();
                    let rw = f64::from(rw_vals[0].f64().unwrap());
                    let raw_ulps = ulp_distance_f64(rv, rw);
                    assert!(
                        raw_ulps <= 1,
                        "raw_theta3_f64(32, {t0}) ULP drift {raw_ulps} > 1: interp={rv:?} wasm={rw:?}"
                    );
                }
            })
            .unwrap()
            .join()
            .unwrap();
    });
}

#[test]
fn test_v40_multivar_loop_and_exact_f64_math_cross_target_parity() {
    let src = r#"mod v40_loop_and_f64_math

fn step_wave_f64(t: f64, gain: f64) -> f64 with [pure] {
  let trig = sin_f64(t) * cos_f64(t * 0.5);
  let decay = exp_f64(-abs_f64(t) * 0.125);
  let root = sqrt_f64(max_f64(t, 0.0) + 0.25) * rsqrt_f64(t * t + 1.0);
  fma_f64(trig, decay, root * gain) + floor_f64(min_f64(t, 3.75)) * 0.015625
}

fn integrate_multivar_64(t0: f64, gain: f64) -> f64 with [pure] {
  loop (i = 0, t = t0, acc = 0.0; i < 64; i + 1, fma_f64(t, 0.96875, 0.125), acc + step_wave_f64(t, gain))
}

fn simultaneous_fib_swap(steps: u64) -> u64 with [pure] {
  loop (i = 0, prev = 1, curr = 1; i < steps; i + 1, curr, prev + curr)
}

fn edge_guards_f64(neg_in: f64, huge_angle: f64) -> f64 with [pure] {
  let s_neg = sqrt_f64(neg_in);
  let r_zero = rsqrt_f64(0.0);
  let sn_huge = sin_f64(huge_angle);
  let cs_huge = cos_f64(huge_angle);
  let ex_under = exp_f64(-800.0);
  let ex_zero = exp_f64(0.0);
  s_neg + sn_huge + cs_huge + ex_under + ex_zero + min_f64(r_zero * 0.0, 0.0)
}
"#;

    let mut wire_mod = compile_surface_to_wire(src);
    wire_mod.decls.push(WireDecl::Func(build_raw_theta3_func()));

    let (wasm_bytes, cdylib_bytes, ptx) = compile_f64_parity_artifacts(&wire_mod);
    let (expected_integrate, expected_raw_theta) = run_f64_interp_parity(&wire_mod);
    run_f64_wasm_parity(&wasm_bytes, &expected_integrate, &expected_raw_theta);

    // 2. Verify Native `.dll` (`ctypes`) + optional live `nvcuda` GPU PTX `<= 1 ULP` parity!
    let temp_dir = make_temp_test_dir("axiom_v40_f64_parity");
    let lib_file = format!("v40_loop_and_f64_math.{}", native_cdylib_extension());
    fs::write(temp_dir.join(&lib_file), &cdylib_bytes).unwrap();
    fs::write(
        temp_dir.join("v40_math_ctypes.py"),
        emit_python_ctypes_wrapper(&wire_mod, &lib_file),
    )
    .unwrap();
    fs::write(temp_dir.join("v40_math.ptx"), &ptx).unwrap();
    fs::write(
        temp_dir.join("cases.json"),
        serde_json::to_string(&(expected_integrate, expected_raw_theta)).unwrap(),
    )
    .unwrap();

    let py_script = r#"
import ctypes, json, struct, sys
from pathlib import Path

d = Path(sys.argv[1])
sys.path.insert(0, str(d))
import v40_math_ctypes as m

def to_ord(bits: int) -> int:
    if bits & (1 << 63):
        return (1 << 64) - bits
    return bits + (1 << 63)

def ulp_u64(b1: int, b2: int) -> int:
    if (b1 & 0x7FFFFFFFFFFFFFFF) == 0 and (b2 & 0x7FFFFFFFFFFFFFFF) == 0:
        return 0
    return abs(to_ord(b1) - to_ord(b2))

def f64_to_bits(x: float) -> int:
    return struct.unpack("<Q", struct.pack("<d", x))[0]

assert m.simultaneous_fib_swap(10) == 144
assert m.edge_guards_f64(-25.0, 1.0e16) == 2.0

int_cases, raw_cases = json.loads((d / "cases.json").read_text())
for t0, gain, exp_bits in int_cases:
    got = m.integrate_multivar_64(t0, gain)
    diff = ulp_u64(f64_to_bits(got), exp_bits)
    assert diff <= 1, f"Native DLL integrate_multivar_64({t0}, {gain}) ULP={diff}"

for t0, exp_bits in raw_cases:
    got = m.raw_theta3_f64(32, t0)
    diff = ulp_u64(f64_to_bits(got), exp_bits)
    assert diff <= 1, f"Native DLL raw_theta3_f64(32, {t0}) ULP={diff}"

# Optional hardware PTX execution if CUDA + torch are available on this host
try:
    import torch
    if torch.cuda.is_available():
        cuda = ctypes.WinDLL("nvcuda.dll") if sys.platform == "win32" else ctypes.CDLL("libcuda.so.1")
        cuda.cuModuleLoadData.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p]
        cuda.cuModuleLoadData.restype = ctypes.c_int
        cuda.cuModuleGetFunction.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p, ctypes.c_char_p]
        cuda.cuModuleGetFunction.restype = ctypes.c_int
        cuda.cuModuleUnload.argtypes = [ctypes.c_void_p]
        cuda.cuModuleUnload.restype = ctypes.c_int
        cuda.cuLaunchKernel.argtypes = [
            ctypes.c_void_p, ctypes.c_uint, ctypes.c_uint, ctypes.c_uint,
            ctypes.c_uint, ctypes.c_uint, ctypes.c_uint, ctypes.c_uint,
            ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p), ctypes.POINTER(ctypes.c_void_p),
        ]
        cuda.cuLaunchKernel.restype = ctypes.c_int
        _ = torch.zeros(1, device="cuda:0")
        ptx_bytes = (d / "v40_math.ptx").read_bytes() + b"\x00"
        buf = ctypes.create_string_buffer(ptx_bytes)
        mod_h = ctypes.c_void_p()
        rc = cuda.cuModuleLoadData(ctypes.byref(mod_h), ctypes.cast(buf, ctypes.c_void_p))
        assert rc == 0, f"cuModuleLoadData failed with {rc}"
        fn_int = ctypes.c_void_p()
        assert cuda.cuModuleGetFunction(ctypes.byref(fn_int), mod_h, b"integrate_multivar_64") == 0
        out_t = torch.zeros(1, dtype=torch.float64, device="cuda:0")
        mem_t = torch.zeros(65536, dtype=torch.int64, device="cuda:0")
        for t0, gain, exp_bits in int_cases:
            a0 = ctypes.c_double(float(t0))
            a1 = ctypes.c_double(float(gain))
            a2 = ctypes.c_uint64(int(out_t.data_ptr()))
            a3 = ctypes.c_uint64(int(mem_t.data_ptr()))
            params = (ctypes.c_void_p * 4)(
                ctypes.addressof(a0), ctypes.addressof(a1), ctypes.addressof(a2), ctypes.addressof(a3)
            )
            rc = cuda.cuLaunchKernel(fn_int, 1, 1, 1, 1, 1, 1, 0, ctypes.c_void_p(0), params, None)
            assert rc == 0, f"cuLaunchKernel failed with {rc}"
            torch.cuda.synchronize()
            gpu_val = float(out_t.cpu().item())
            diff = ulp_u64(f64_to_bits(gpu_val), exp_bits)
            assert diff <= 1, f"CUDA PTX integrate_multivar_64({t0}, {gain}) ULP={diff}"
        cuda.cuModuleUnload(mod_h)
except ImportError:
    pass

print("V40_F64_MULTIVAR_PARITY_OK")
"#;

    let py_out = Command::new(find_python_executable())
        .arg("-c")
        .arg(py_script)
        .arg(&temp_dir)
        .output()
        .expect("Python ctypes runner must execute");
    let _ = fs::remove_dir_all(&temp_dir);

    assert!(
        py_out.status.success(),
        "v4.0 f64 & multivar parity script failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&py_out.stdout),
        String::from_utf8_lossy(&py_out.stderr)
    );
    assert!(String::from_utf8_lossy(&py_out.stdout).contains("V40_F64_MULTIVAR_PARITY_OK"));
}

#[test]
fn test_v40_f32_shader_math_casts_and_bgra8_packer_parity() {
    let src = r#"mod v40_f32_shader_and_casts

fn shader_math_f32(x: f32, y: f32) -> f32 with [pure] {
  let a = abs_f32(x);
  let mn = min_f32(x, y);
  let mx = max_f32(x, y);
  let fl = floor_f32(x);
  let sq = sqrt_f32(x);
  let rq = rsqrt_f32(a + f64_to_f32(0.25));
  let trig = fma_f32(sin_f32(x), cos_f32(y), exp_f32(x));
  f64_to_f32(f32_to_f64(mn + mx + fl + sq + rq) * 0.25) + trig
}

fn clamp_exp_and_sat_casts(big_pos: f32, big_neg: f32, i_val: i64, u32_val: u32, u64_val: u64) -> u64 with [pure] {
  let e_hi = exp_f32(big_pos);
  let e_lo = exp_f32(big_neg);
  let c1 = f32_to_u32_sat(big_neg);
  let c2 = f32_to_u32_sat(u32_to_f32(u32_val) + f64_to_f32(0.75));
  let c3 = f32_to_u64_sat(u64_to_f32(u64_val) + f64_to_f32(i64_to_f64(i_val)));
  let fin_guard = if e_hi > f64_to_f32(0.0) && e_lo >= f64_to_f32(0.0) then { 1 } else { 0 };
  c3 + c2 + c1 + fin_guard
}

fn pack_pixel_probe(r: f32, g: f32, b: f32, a: f32) -> u32 with [pure] {
  pack_bgra8_f32(r, g, b, a)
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
    let ptx = compile_cuda_ptx(&wire_mod).expect("CudaSm86Ptx compilation must succeed");

    for llvm_triple in [TargetTriple::X86_64Native, TargetTriple::Aarch64Native] {
        let llvm_art = compiler
            .compile_module(&wire_mod, llvm_triple)
            .expect("LLVM IR compilation must succeed");
        validate_ssa(llvm_art.target_text.as_ref().unwrap())
            .expect("f32 shader + casts LLVM IR must pass SSA check");
    }

    // Verify PTX uses hardware SFU instructions and BGRA8 tie-even rounding
    for ptx_inst in [
        "abs.f32",
        "min.f32",
        "max.f32",
        "cvt.rmi.f32.f32",
        "sqrt.rn.f32",
        "rsqrt.approx.f32",
        "fma.rn.f32",
        "sin.approx.f32",
        "cos.approx.f32",
        "ex2.approx.f32",
        "cvt.sat.f32.f32",
        "cvt.rni.u32.f32",
    ] {
        assert!(
            ptx.contains(ptx_inst),
            "Expected PTX instruction `{ptx_inst}` in:\n{ptx}"
        );
    }

    let mut interp = WireInterpreter::new(&wire_mod);
    let wasm_host = WitHost::new(SandboxConfig::default());
    let mut wasm_inst = wasm_host.instantiate(&wasm_art.target_bytes).unwrap();

    // Check BGRA8 bit packing: R=1.0 (0xFF), G=0.5 (127.5 -> ties-to-even 128 = 0x80), B=0.0 (0x00), A=1.0 (0xFF)
    let px_interp = rv_to_u64(
        &interp
            .eval_func(
                "pack_pixel_probe",
                vec![
                    RuntimeValue::F64((1.25_f64).to_bits()),
                    RuntimeValue::F64((0.5_f64).to_bits()),
                    RuntimeValue::F64((-0.5_f64).to_bits()),
                    RuntimeValue::F64((1.0_f64).to_bits()),
                ],
            )
            .unwrap(),
    ) as u32;
    assert_eq!(px_interp, 0xFF_FF_80_00u32);
    let (px_wasm_vals, _) = wasm_inst
        .invoke(
            "pack_pixel_probe",
            &[
                Val::from(1.25_f32),
                Val::from(0.5_f32),
                Val::from(-0.5_f32),
                Val::from(1.0_f32),
            ],
            Some(200_000),
        )
        .unwrap();
    assert_eq!(px_wasm_vals[0].i32().unwrap() as u32, 0xFF_FF_80_00u32);

    // Check exp_f32 clamp on [-500.0, +500.0] + saturating casts
    let sat_interp = rv_to_u64(
        &interp
            .eval_func(
                "clamp_exp_and_sat_casts",
                vec![
                    RuntimeValue::F64((500.0_f64).to_bits()),
                    RuntimeValue::F64((-500.0_f64).to_bits()),
                    RuntimeValue::I64(100),
                    RuntimeValue::U64(42),
                    RuntimeValue::U64(1000),
                ],
            )
            .unwrap(),
    );
    assert_eq!(sat_interp, 1143);
    let (sat_wasm_vals, _) = wasm_inst
        .invoke(
            "clamp_exp_and_sat_casts",
            &[
                Val::from(500.0_f32),
                Val::from(-500.0_f32),
                Val::I64(100),
                Val::I32(42),
                Val::I64(1000),
            ],
            Some(200_000),
        )
        .unwrap();
    assert_eq!(sat_wasm_vals[0].i64().unwrap() as u64, sat_interp);

    // Check shader_math_f32 parity across WireInterpreter, Wasm, and Native .dll
    let x_in = -0.75_f32;
    let y_in = 1.25_f32;
    let sh_interp = rv_to_f32(
        &interp
            .eval_func(
                "shader_math_f32",
                vec![
                    RuntimeValue::F64((x_in as f64).to_bits()),
                    RuntimeValue::F64((y_in as f64).to_bits()),
                ],
            )
            .unwrap(),
    );
    let (sh_wasm_vals, _) = wasm_inst
        .invoke(
            "shader_math_f32",
            &[Val::from(x_in), Val::from(y_in)],
            Some(200_000),
        )
        .unwrap();
    let sh_wasm = f32::from(sh_wasm_vals[0].f32().unwrap());
    assert!(ulp_distance_f32(sh_interp, sh_wasm) <= 1);

    let temp_dir = make_temp_test_dir("axiom_v40_f32_parity");
    let lib_file = format!("v40_f32_shader.{}", native_cdylib_extension());
    fs::write(temp_dir.join(&lib_file), &cdylib_art.target_bytes).unwrap();
    fs::write(
        temp_dir.join("v40_f32_ctypes.py"),
        emit_python_ctypes_wrapper(&wire_mod, &lib_file),
    )
    .unwrap();

    let py_script = format!(
        r#"
import struct, sys
from pathlib import Path

d = Path(sys.argv[1])
sys.path.insert(0, str(d))
import v40_f32_ctypes as m

assert m.pack_pixel_probe(1.25, 0.5, -0.5, 1.0) == 0xFFFF8000
assert m.clamp_exp_and_sat_casts(500.0, -500.0, 100, 42, 1000) == {sat_interp}
got = m.shader_math_f32(-0.75, 1.25)
b_got = struct.unpack("<I", struct.pack("<f", got))[0]
b_exp = {}
assert abs(int(b_got) - int(b_exp)) <= 1, f"f32 ULP mismatch: got={{b_got:#x}} exp={{b_exp:#x}}"
print("V40_F32_CAST_PACK_OK")
"#,
        sh_interp.to_bits()
    );

    let py_out = Command::new(find_python_executable())
        .arg("-c")
        .arg(&py_script)
        .arg(&temp_dir)
        .output()
        .expect("Python ctypes runner must execute");
    let _ = fs::remove_dir_all(&temp_dir);

    assert!(
        py_out.status.success(),
        "v4.0 f32 parity script failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&py_out.stdout),
        String::from_utf8_lossy(&py_out.stderr)
    );
    assert!(String::from_utf8_lossy(&py_out.stdout).contains("V40_F32_CAST_PACK_OK"));
}

#[test]
fn test_v40_typed_float_mem_slice_load_inlining_and_kernel2d_ptx() {
    let src = r#"mod v40_render2d_and_slices

fn sample_lut_f32(idx: u64, lut_len: u64) -> f32 with [pure] {
  slice_load_f32(idx, lut_len)
}

fn raymarch_shade(u: f32, v: f32, time: f32, lut_len: u64) -> f32 with [pure] {
  let lut_idx = f32_to_u64_sat(abs_f32(u) * f64_to_f32(7.0));
  let base_h = sample_lut_f32(lut_idx, lut_len);
  loop (step = 0, t = f64_to_f32(0.1), lum = f64_to_f32(0.0); step < 8; step + 1, t + f64_to_f32(0.25), lum + abs_f32(sin_f32(u * t + time + base_h + v * f64_to_f32(0.5))) * f64_to_f32(0.125))
}

fn render_test(px: u32, py: u32, width: u32, height: u32, time: f32, gain: f64) -> u32 with [pure] {
  let wf = max_f32(u32_to_f32(width), f64_to_f32(1.0));
  let hf = max_f32(u32_to_f32(height), f64_to_f32(1.0));
  let u = u32_to_f32(px) / wf;
  let v = u32_to_f32(py) / hf;
  let lum = raymarch_shade(u, v, time, 8) * f64_to_f32(gain);
  pack_bgra8_f32(lum, lum * f64_to_f32(0.75), v, f64_to_f32(1.0))
}

fn float_mem_and_slice_roundtrip(val64: f64, val32: f32) -> f64 with [mem] {
  let s64 = mem_store_f64(0, val64);
  let s32 = mem_store_f32(1, val32);
  let l64 = mem_load_f64(0);
  let l32 = mem_load_f32(1);
  let sl_in64 = slice_load_f64(0, 4);
  let sl_oob64 = slice_load_f64(9, 4);
  let sl_in32 = slice_load_f32(1, 4);
  let sl_oob32 = slice_load_f32(4, 4);
  (s64 - l64) + sl_in64 + sl_oob64 + f32_to_f64((s32 - l32) + sl_in32 + sl_oob32)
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
    let ptx = compile_cuda_ptx(&wire_mod).expect("CudaSm86Ptx compilation must succeed");

    for llvm_triple in [TargetTriple::X86_64Native, TargetTriple::Aarch64Native] {
        let llvm_art = compiler
            .compile_module(&wire_mod, llvm_triple)
            .expect("LLVM IR compilation must succeed");
        validate_ssa(llvm_art.target_text.as_ref().unwrap())
            .expect("render2d + slice_load LLVM IR must pass SSA check");
    }

    // 1. Validate `kernel2d__render_test` and transitive `ptr_ro_slice` in `batch__render_test`
    assert!(
        ptx.contains("// @axiom.entry_sig kernel2d__render_test params=[u32,u32,f32,f64,u64,u64,u64] ret=unit"),
        "Missing or malformed @axiom.entry_sig for kernel2d__render_test:\n{ptx}"
    );
    let k2d_marker = ".visible .entry kernel2d__render_test(";
    let k2d_pos = ptx.find(k2d_marker).expect("kernel2d__render_test must be emitted");
    let k2d_tail = &ptx[k2d_pos..];
    let k2d_sig_end = k2d_tail.find(')').unwrap();
    let k2d_sig = &k2d_tail[..k2d_sig_end];
    for expected_param in [
        ".param .u32 param_width",
        ".param .u32 param_height",
        ".param .f32 param_u4",
        ".param .f64 param_u5",
        ".param .u64 ptr_ro_slice",
        ".param .u64 param_ro_slice_len",
        ".param .u64 ptr_out",
    ] {
        assert!(
            k2d_sig.contains(expected_param),
            "Missing `{expected_param}` in kernel2d__render_test signature:\n{k2d_sig}"
        );
    }

    // Extract balanced brace body of `kernel2d__render_test` and verify 100% register inlining
    let brace_open = k2d_tail.find('{').unwrap();
    let mut depth = 0usize;
    let mut brace_close = k2d_tail.len();
    for (i, ch) in k2d_tail[brace_open..].char_indices() {
        if ch == '{' {
            depth += 1;
        } else if ch == '}' {
            depth -= 1;
            if depth == 0 {
                brace_close = brace_open + i;
                break;
            }
        }
    }
    let k2d_body = &k2d_tail[brace_open + 1..brace_close];
    assert!(
        !k2d_body.contains("call "),
        "Expected 0 `.func` calls inside fully inlined `kernel2d__render_test`, got:\n{k2d_body}"
    );
    assert!(k2d_body.contains("%ctaid.x") && k2d_body.contains("%ctaid.y"));
    assert!(k2d_body.contains("@%p") && k2d_body.contains("ret;"));
    assert!(k2d_body.contains("ld.global.ca.f32"));
    assert!(k2d_body.contains("st.global.u32"));

    // Also verify `batch__render_test` transitively received `ptr_ro_slice` & `param_ro_slice_len`
    let batch_pos = ptx
        .find(".visible .entry batch__render_test(")
        .expect("batch__render_test must exist");
    let batch_sig_end = ptx[batch_pos..].find(')').unwrap();
    let batch_sig = &ptx[batch_pos..batch_pos + batch_sig_end];
    assert!(batch_sig.contains(".param .u64 ptr_ro_slice"));
    assert!(batch_sig.contains(".param .u64 param_ro_slice_len"));

    // 2. Verify `float_mem_and_slice_roundtrip` across WireInterpreter, Wasm, and Native .dll
    let mut interp = WireInterpreter::new(&wire_mod);
    let wasm_host = WitHost::new(SandboxConfig::default());
    let mut wasm_inst = wasm_host.instantiate(&wasm_art.target_bytes).unwrap();
    let v64 = 3.125_f64;
    let v32 = -1.5_f32;
    let expected_sum = v64 + (v32 as f64);

    let rt_interp = rv_to_f64(
        &interp
            .eval_func(
                "float_mem_and_slice_roundtrip",
                vec![
                    RuntimeValue::F64(v64.to_bits()),
                    RuntimeValue::F64((v32 as f64).to_bits()),
                ],
            )
            .unwrap(),
    );
    assert_eq!(ulp_distance_f64(rt_interp, expected_sum), 0);

    let (rt_wasm_vals, _) = wasm_inst
        .invoke(
            "float_mem_and_slice_roundtrip",
            &[Val::from(v64), Val::from(v32)],
            Some(500_000),
        )
        .unwrap();
    let rt_wasm = f64::from(rt_wasm_vals[0].f64().unwrap());
    assert_eq!(ulp_distance_f64(rt_wasm, expected_sum), 0);

    // 3. Execute Native `.dll` AND live GPU `kernel2d__render_test` (when `nvcuda` + `torch.cuda` present)
    let temp_dir = make_temp_test_dir("axiom_v40_k2d_render");
    let lib_file = format!("v40_render2d.{}", native_cdylib_extension());
    fs::write(temp_dir.join(&lib_file), &cdylib_art.target_bytes).unwrap();
    fs::write(
        temp_dir.join("v40_render2d_ctypes.py"),
        emit_python_ctypes_wrapper(&wire_mod, &lib_file),
    )
    .unwrap();
    fs::write(temp_dir.join("v40_render2d.ptx"), &ptx).unwrap();

    let py_script = r#"
import ctypes, sys
from pathlib import Path

d = Path(sys.argv[1])
sys.path.insert(0, str(d))
import v40_render2d_ctypes as m

m.axiom_mem_reset()
got = m.float_mem_and_slice_roundtrip(3.125, -1.5)
assert got == 1.625, f"Expected 1.625, got {got}"

px_cpu = m.render_test(4, 3, 16, 16, 0.5, 1.0)
assert (px_cpu >> 24) == 0xFF

try:
    import torch
    if torch.cuda.is_available():
        cuda = ctypes.WinDLL("nvcuda.dll") if sys.platform == "win32" else ctypes.CDLL("libcuda.so.1")
        cuda.cuModuleLoadData.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p]
        cuda.cuModuleLoadData.restype = ctypes.c_int
        cuda.cuModuleGetFunction.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_void_p, ctypes.c_char_p]
        cuda.cuModuleGetFunction.restype = ctypes.c_int
        cuda.cuModuleUnload.argtypes = [ctypes.c_void_p]
        cuda.cuModuleUnload.restype = ctypes.c_int
        cuda.cuLaunchKernel.argtypes = [
            ctypes.c_void_p, ctypes.c_uint, ctypes.c_uint, ctypes.c_uint,
            ctypes.c_uint, ctypes.c_uint, ctypes.c_uint, ctypes.c_uint,
            ctypes.c_void_p, ctypes.POINTER(ctypes.c_void_p), ctypes.POINTER(ctypes.c_void_p),
        ]
        cuda.cuLaunchKernel.restype = ctypes.c_int
        _ = torch.zeros(1, device="cuda:0")
        ptx_bytes = (d / "v40_render2d.ptx").read_bytes() + b"\x00"
        buf = ctypes.create_string_buffer(ptx_bytes)
        mod_h = ctypes.c_void_p()
        rc = cuda.cuModuleLoadData(ctypes.byref(mod_h), ctypes.cast(buf, ctypes.c_void_p))
        assert rc == 0, f"cuModuleLoadData failed with {rc}"
        fn_k2d = ctypes.c_void_p()
        assert cuda.cuModuleGetFunction(ctypes.byref(fn_k2d), mod_h, b"kernel2d__render_test") == 0

        lut = torch.linspace(0.1, 0.8, 8, dtype=torch.float32, device="cuda:0").contiguous()
        fb = torch.zeros(16 * 16, dtype=torch.int32, device="cuda:0").contiguous()
        aw = ctypes.c_uint32(16)
        ah = ctypes.c_uint32(16)
        at = ctypes.c_float(0.5)
        ag = ctypes.c_double(1.0)
        aptr = ctypes.c_uint64(int(lut.data_ptr()))
        alen = ctypes.c_uint64(int(lut.numel()))
        aout = ctypes.c_uint64(int(fb.data_ptr()))
        params = (ctypes.c_void_p * 7)(
            ctypes.addressof(aw),
            ctypes.addressof(ah),
            ctypes.addressof(at),
            ctypes.addressof(ag),
            ctypes.addressof(aptr),
            ctypes.addressof(alen),
            ctypes.addressof(aout),
        )
        rc = cuda.cuLaunchKernel(fn_k2d, 2, 2, 1, 8, 8, 1, 0, ctypes.c_void_p(0), params, None)
        assert rc == 0, f"cuLaunchKernel(kernel2d__render_test) failed with {rc}"
        torch.cuda.synchronize()
        pixels = [int(v) & 0xFFFFFFFF for v in fb.cpu().tolist()]
        assert len(pixels) == 256
        assert all((p >> 24) == 0xFF for p in pixels), "Every rendered BGRA8 pixel must have alpha=0xFF"
        assert len(set(pixels)) > 8, "2D shader grid must produce spatially varying pixels"
        cuda.cuModuleUnload(mod_h)
except ImportError:
    pass

print("V40_KERNEL2D_AND_SLICE_OK")
"#;

    let py_out = Command::new(find_python_executable())
        .arg("-c")
        .arg(py_script)
        .arg(&temp_dir)
        .output()
        .expect("Python ctypes runner must execute");
    let _ = fs::remove_dir_all(&temp_dir);

    assert!(
        py_out.status.success(),
        "v4.0 kernel2d & slice script failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&py_out.stdout),
        String::from_utf8_lossy(&py_out.stderr)
    );
    assert!(String::from_utf8_lossy(&py_out.stdout).contains("V40_KERNEL2D_AND_SLICE_OK"));
}
