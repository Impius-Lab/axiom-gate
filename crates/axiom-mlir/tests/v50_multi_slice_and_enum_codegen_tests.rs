#![forbid(unsafe_code)]

//! AXIOM v5.0 Wave 1C — Multi-Target Multi-Slice (`&[T]` / `&mut [T]`) & Tagged `EnumDef` Codegen Suite.
//!
//! Verifies end-to-end compilation and live execution across:
//! - `Wasm32Wasi` (via `WitHost::invoke_with_slices` & `read_guest_struct_u64_fields`),
//! - `NativeCdylib` (`.dll` 100% `#![forbid(unsafe_code)]`, C header, `_ctypes.py`, & `VerifiedNativeModule`),
//! - `X86_64Native` / `Aarch64Native` SSA-validated LLVM IR (`.ll`),
//! - `CudaSm86Ptx` (`.ptx` zero-copy `(ptr, len)` descriptors + `setp.ge.u64` bounds guards + live GPU `VerifiedCudaModule`).

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_ffi::{FfiValue, WitHost};
use axiom_mlir::{
    compile_cuda_ptx, emit_c_header, emit_python_ctypes_wrapper, module_uses_multi_slices,
    native_cdylib_extension, AxiomBackendCompiler, BackendCompiler, TargetTriple,
};
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static V50_TEST_SEQ: AtomicU64 = AtomicU64::new(1);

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
    let id = V50_TEST_SEQ.fetch_add(1, Ordering::Relaxed);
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

fn theta_loop(inits: Vec<WireExpr>, cond: WireExpr, step_tuple: Vec<WireExpr>) -> WireExpr {
    let mut args = inits;
    args.push(cond);
    args.push(WireExpr::DialectOp {
        dialect: "core".to_string(),
        op: "tuple".to_string(),
        args: step_tuple,
        attrs: vec![],
    });
    WireExpr::DialectOp {
        dialect: "core".to_string(),
        op: "theta".to_string(),
        args,
        attrs: vec![],
    }
}

fn build_multi_slice_kernels_module() -> WireModule {
    // 1. axpy_f64(x: &[f64], y: &[f64], alpha: f64, out: &mut [f64]) -> u64
    //    scope inside let n = slice_len(out): [x, y, alpha, out, n]
    //    scope inside theta (i, written): [x(6), y(5), alpha(4), out(3), n(2), i(1), written(0)]
    let axpy_body = WireExpr::Let(
        Box::new(WireExpr::Call(
            "slice_len".to_string(),
            vec![WireExpr::Var(0)],
        )),
        Box::new(theta_loop(
            vec![WireExpr::ConstU64(0), WireExpr::ConstU64(0)],
            WireExpr::Binary(
                "<".to_string(),
                Box::new(WireExpr::Var(1)),
                Box::new(WireExpr::Var(2)),
            ),
            vec![
                WireExpr::Add(Box::new(WireExpr::Var(1)), Box::new(WireExpr::ConstU64(1))),
                WireExpr::Block(vec![
                    WireExpr::Call(
                        "slice_set_f64".to_string(),
                        vec![
                            WireExpr::Var(3),
                            WireExpr::Var(1),
                            WireExpr::Add(
                                Box::new(WireExpr::Mul(
                                    Box::new(WireExpr::Var(4)),
                                    Box::new(WireExpr::Call(
                                        "slice_get_f64".to_string(),
                                        vec![WireExpr::Var(6), WireExpr::Var(1)],
                                    )),
                                )),
                                Box::new(WireExpr::Call(
                                    "slice_get_f64".to_string(),
                                    vec![WireExpr::Var(5), WireExpr::Var(1)],
                                )),
                            ),
                        ],
                    ),
                    WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstU64(1))),
                ]),
            ],
        )),
    );

    // 2. dot_u64(a: &[u64], b: &[u64]) -> u64
    //    scope inside theta: [a(4), b(3), n(2), i(1), acc(0)]
    let dot_body = WireExpr::Let(
        Box::new(WireExpr::Call(
            "slice_len".to_string(),
            vec![WireExpr::Var(1)],
        )),
        Box::new(theta_loop(
            vec![WireExpr::ConstU64(0), WireExpr::ConstU64(0)],
            WireExpr::Binary(
                "<".to_string(),
                Box::new(WireExpr::Var(1)),
                Box::new(WireExpr::Var(2)),
            ),
            vec![
                WireExpr::Add(Box::new(WireExpr::Var(1)), Box::new(WireExpr::ConstU64(1))),
                WireExpr::Add(
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::Mul(
                        Box::new(WireExpr::Call(
                            "slice_get_u64".to_string(),
                            vec![WireExpr::Var(4), WireExpr::Var(1)],
                        )),
                        Box::new(WireExpr::Call(
                            "slice_get_u64".to_string(),
                            vec![WireExpr::Var(3), WireExpr::Var(1)],
                        )),
                    )),
                ),
            ],
        )),
    );

    // 3. fnv1a_u8(buf: &[u8]) -> u64
    //    scope inside theta: [buf(3), n(2), i(1), h(0)]
    let fnv_body = WireExpr::Let(
        Box::new(WireExpr::Call(
            "slice_len".to_string(),
            vec![WireExpr::Var(0)],
        )),
        Box::new(theta_loop(
            vec![
                WireExpr::ConstU64(0),
                WireExpr::ConstU64(0xcbf2_9ce4_8422_2325),
            ],
            WireExpr::Binary(
                "<".to_string(),
                Box::new(WireExpr::Var(1)),
                Box::new(WireExpr::Var(2)),
            ),
            vec![
                WireExpr::Add(Box::new(WireExpr::Var(1)), Box::new(WireExpr::ConstU64(1))),
                WireExpr::Mul(
                    Box::new(WireExpr::Binary(
                        "^".to_string(),
                        Box::new(WireExpr::Var(0)),
                        Box::new(WireExpr::Call(
                            "slice_get_u8".to_string(),
                            vec![WireExpr::Var(3), WireExpr::Var(1)],
                        )),
                    )),
                    Box::new(WireExpr::ConstU64(0x0000_0100_0000_01b3)),
                ),
            ],
        )),
    );

    // 4. xor_u8_inplace(src: &[u8], mask: u64, dst: &mut [u8]) -> u64
    //    scope inside theta: [src(5), mask(4), dst(3), n(2), i(1), written(0)]
    let xor_u8_body = WireExpr::Let(
        Box::new(WireExpr::Call(
            "slice_len".to_string(),
            vec![WireExpr::Var(0)],
        )),
        Box::new(theta_loop(
            vec![WireExpr::ConstU64(0), WireExpr::ConstU64(0)],
            WireExpr::Binary(
                "<".to_string(),
                Box::new(WireExpr::Var(1)),
                Box::new(WireExpr::Var(2)),
            ),
            vec![
                WireExpr::Add(Box::new(WireExpr::Var(1)), Box::new(WireExpr::ConstU64(1))),
                WireExpr::Block(vec![
                    WireExpr::Call(
                        "slice_set_u8".to_string(),
                        vec![
                            WireExpr::Var(3),
                            WireExpr::Var(1),
                            WireExpr::Binary(
                                "^".to_string(),
                                Box::new(WireExpr::Call(
                                    "slice_get_u8".to_string(),
                                    vec![WireExpr::Var(5), WireExpr::Var(1)],
                                )),
                                Box::new(WireExpr::Var(4)),
                            ),
                        ],
                    ),
                    WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstU64(1))),
                ]),
            ],
        )),
    );

    WireModule {
        hash: [0x50; 32],
        decls: vec![
            WireDecl::Func(WireFunc {
                name: "axpy_f64".to_string(),
                params: vec![
                    "&[f64]".to_string(),
                    "&[f64]".to_string(),
                    "f64".to_string(),
                    "&mut [f64]".to_string(),
                ],
                param_borrows: vec![],
                ret_type: "u64".to_string(),
                effects: vec!["mem".to_string()],
                requires: vec![],
                ensures: vec![],
                body: axpy_body,
            }),
            WireDecl::Func(WireFunc {
                name: "dot_u64".to_string(),
                params: vec!["&[u64]".to_string(), "&[u64]".to_string()],
                param_borrows: vec![],
                ret_type: "u64".to_string(),
                effects: vec!["pure".to_string()],
                requires: vec![],
                ensures: vec![],
                body: dot_body,
            }),
            WireDecl::Func(WireFunc {
                name: "fnv1a_u8".to_string(),
                params: vec!["&[u8]".to_string()],
                param_borrows: vec![],
                ret_type: "u64".to_string(),
                effects: vec!["pure".to_string()],
                requires: vec![],
                ensures: vec![],
                body: fnv_body,
            }),
            WireDecl::Func(WireFunc {
                name: "xor_u8_inplace".to_string(),
                params: vec![
                    "&[u8]".to_string(),
                    "u64".to_string(),
                    "&mut [u8]".to_string(),
                ],
                param_borrows: vec![],
                ret_type: "u64".to_string(),
                effects: vec!["mem".to_string()],
                requires: vec![],
                ensures: vec![],
                body: xor_u8_body,
            }),
        ],
    }
}

fn build_tagged_sum_types_module() -> WireModule {
    WireModule {
        hash: [0x51; 32],
        decls: vec![
            WireDecl::TypeDef {
                name: "OptionU64".to_string(),
                fields: vec![
                    ("__axiom_enum_tag".to_string(), "u64".to_string()),
                    ("__variant__0__None____unit".to_string(), "u64".to_string()),
                    ("__variant__1__Some__val".to_string(), "u64".to_string()),
                ],
            },
            WireDecl::TypeDef {
                name: "ResultU64".to_string(),
                fields: vec![
                    ("__axiom_enum_tag".to_string(), "u64".to_string()),
                    ("__variant__0__Ok__val".to_string(), "u64".to_string()),
                    ("__variant__1__Err__code".to_string(), "u64".to_string()),
                ],
            },
            // checked_div_opt(a: u64, b: u64) -> OptionU64
            WireDecl::Func(WireFunc {
                name: "checked_div_opt".to_string(),
                params: vec!["u64".to_string(), "u64".to_string()],
                param_borrows: vec![false, false],
                ret_type: "OptionU64".to_string(),
                effects: vec!["pure".to_string()],
                requires: vec![],
                ensures: vec![],
                body: WireExpr::Gamma(
                    Box::new(WireExpr::Eq(
                        Box::new(WireExpr::Var(0)),
                        Box::new(WireExpr::ConstU64(0)),
                    )),
                    Box::new(WireExpr::DialectOp {
                        dialect: "core".to_string(),
                        op: "ctor_OptionU64".to_string(),
                        args: vec![
                            WireExpr::ConstU64(0),
                            WireExpr::ConstU64(0),
                            WireExpr::ConstU64(0),
                        ],
                        attrs: vec![],
                    }),
                    Box::new(WireExpr::DialectOp {
                        dialect: "core".to_string(),
                        op: "ctor_OptionU64".to_string(),
                        args: vec![
                            WireExpr::ConstU64(1),
                            WireExpr::ConstU64(0),
                            WireExpr::Binary(
                                "/".to_string(),
                                Box::new(WireExpr::Var(1)),
                                Box::new(WireExpr::Var(0)),
                            ),
                        ],
                        attrs: vec![],
                    }),
                ),
            }),
            // unwrap_or_opt(opt: OptionU64, fallback: u64) -> u64
            WireDecl::Func(WireFunc {
                name: "unwrap_or_opt".to_string(),
                params: vec!["OptionU64".to_string(), "u64".to_string()],
                param_borrows: vec![true, false],
                ret_type: "u64".to_string(),
                effects: vec!["pure".to_string()],
                requires: vec![],
                ensures: vec![],
                body: WireExpr::Gamma(
                    Box::new(WireExpr::Eq(
                        Box::new(WireExpr::FieldAccess(
                            Box::new(WireExpr::Var(1)),
                            "__axiom_enum_tag".to_string(),
                        )),
                        Box::new(WireExpr::ConstU64(0)),
                    )),
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::FieldAccess(
                        Box::new(WireExpr::Var(1)),
                        "__variant__1__Some__val".to_string(),
                    )),
                ),
            }),
            // checked_div_res(a: u64, b: u64) -> ResultU64
            WireDecl::Func(WireFunc {
                name: "checked_div_res".to_string(),
                params: vec!["u64".to_string(), "u64".to_string()],
                param_borrows: vec![false, false],
                ret_type: "ResultU64".to_string(),
                effects: vec!["pure".to_string()],
                requires: vec![],
                ensures: vec![],
                body: WireExpr::Gamma(
                    Box::new(WireExpr::Eq(
                        Box::new(WireExpr::Var(0)),
                        Box::new(WireExpr::ConstU64(0)),
                    )),
                    Box::new(WireExpr::DialectOp {
                        dialect: "core".to_string(),
                        op: "ctor_ResultU64".to_string(),
                        args: vec![
                            WireExpr::ConstU64(1),
                            WireExpr::ConstU64(0),
                            WireExpr::ConstU64(500),
                        ],
                        attrs: vec![],
                    }),
                    Box::new(WireExpr::DialectOp {
                        dialect: "core".to_string(),
                        op: "ctor_ResultU64".to_string(),
                        args: vec![
                            WireExpr::ConstU64(0),
                            WireExpr::Binary(
                                "/".to_string(),
                                Box::new(WireExpr::Var(1)),
                                Box::new(WireExpr::Var(0)),
                            ),
                            WireExpr::ConstU64(0),
                        ],
                        attrs: vec![],
                    }),
                ),
            }),
        ],
    }
}

#[test]
fn test_v50_multi_slice_wasm_llvm_native_and_cuda_parity() {
    let wire_mod = build_multi_slice_kernels_module();
    assert!(module_uses_multi_slices(&wire_mod));

    let compiler = AxiomBackendCompiler::new();

    // =========================================================================
    // 1. Wasm32Wasi + WitHost execution
    // =========================================================================
    let wasm_art = compiler
        .compile_module(&wire_mod, TargetTriple::Wasm32Wasi)
        .expect("Wasm32Wasi compilation for multi-slice module must succeed");
    let wat_src = wasm_art.target_text.as_ref().unwrap();
    assert!(wat_src.contains("(export \"axiom_slice_reset\")"));
    assert!(wat_src.contains("(export \"axiom_slice_alloc\")"));
    assert!(wat_src.contains("(export \"axiom_slice_write_u64\")"));
    assert!(wat_src.contains("(export \"axiom_slice_read_u64\")"));

    let mut host = WitHost::from_wasm_bytes_with_fuel(&wasm_art.target_bytes, 50_000_000)
        .expect("WitHost instantiation must succeed");

    let x_vec: Vec<f64> = (0..19).map(|i| (i as f64) * 1.25 - 4.5).collect();
    let y_vec: Vec<f64> = (0..19).map(|i| 100.0 - (i as f64) * 0.75).collect();
    let alpha = 2.5f64;
    let expected_axpy: Vec<f64> = x_vec
        .iter()
        .zip(y_vec.iter())
        .map(|(&vx, &vy)| alpha * vx + vy)
        .collect();

    let mut wasm_axpy_args = [
        FfiValue::SliceF64(x_vec.clone()),
        FfiValue::SliceF64(y_vec.clone()),
        FfiValue::F64(alpha),
        FfiValue::SliceF64(vec![0.0; x_vec.len()]),
    ];
    let (axpy_ret, _) = host
        .invoke_with_slices("axpy_f64", &mut wasm_axpy_args, None)
        .expect("Wasm axpy_f64 must succeed");
    assert_eq!(axpy_ret[0].as_i64(), Some(19));
    let wasm_out = wasm_axpy_args[3].as_slice_f64().unwrap();
    for i in 0..19 {
        assert_eq!(wasm_out[i].to_bits(), expected_axpy[i].to_bits());
    }

    // Empty slice (`len == 0`) on Wasm
    let mut empty_args = [
        FfiValue::SliceF64(vec![]),
        FfiValue::SliceF64(vec![]),
        FfiValue::F64(alpha),
        FfiValue::SliceF64(vec![]),
    ];
    let (empty_ret, _) = host
        .invoke_with_slices("axpy_f64", &mut empty_args, None)
        .expect("Wasm empty axpy_f64 must succeed");
    assert_eq!(empty_ret[0].as_i64(), Some(0));

    // dot_u64 on Wasm
    let a_u64: Vec<u64> = (1..=17).map(|v| v * 3).collect();
    let b_u64: Vec<u64> = (1..=17).map(|v| v * 7 + 1).collect();
    let expected_dot: u64 = a_u64
        .iter()
        .zip(b_u64.iter())
        .map(|(&a, &b)| a.wrapping_mul(b))
        .sum();
    let (dot_ret, _) = host
        .call_with_slices(
            "dot_u64",
            &[
                FfiValue::SliceU64(a_u64.clone()),
                FfiValue::SliceU64(b_u64.clone()),
            ],
            None,
        )
        .expect("Wasm dot_u64 must succeed");
    assert_eq!(dot_ret[0].as_i64().unwrap() as u64, expected_dot);

    // fnv1a_u8 + xor_u8_inplace on Wasm
    let msg = b"axiom-v50-wave1c-slices".to_vec();
    let mut expected_fnv: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in &msg {
        expected_fnv ^= b as u64;
        expected_fnv = expected_fnv.wrapping_mul(0x0000_0100_0000_01b3);
    }
    let (fnv_ret, _) = host
        .call_with_slices("fnv1a_u8", &[FfiValue::SliceU8(msg.clone())], None)
        .expect("Wasm fnv1a_u8 must succeed");
    assert_eq!(fnv_ret[0].as_i64().unwrap() as u64, expected_fnv);

    let mut xor_args = [
        FfiValue::SliceU8(msg.clone()),
        FfiValue::U64(0x5A),
        FfiValue::SliceU8(vec![0u8; msg.len()]),
    ];
    let (xor_ret, _) = host
        .invoke_with_slices("xor_u8_inplace", &mut xor_args, None)
        .expect("Wasm xor_u8_inplace must succeed");
    assert_eq!(xor_ret[0].as_i64(), Some(msg.len() as i64));
    let expected_xor: Vec<u8> = msg.iter().map(|&b| b ^ 0x5A).collect();
    assert_eq!(xor_args[2].as_slice_u8().unwrap(), expected_xor.as_slice());

    // =========================================================================
    // 2. X86_64Native & Aarch64Native LLVM IR + SSA Validator
    // =========================================================================
    for triple in [TargetTriple::X86_64Native, TargetTriple::Aarch64Native] {
        let ll_art = compiler
            .compile_module(&wire_mod, triple)
            .expect("LLVM IR emission must pass validate_ssa");
        let ll_text = ll_art.target_text.unwrap();
        assert!(ll_text.contains("@__axiom_slice_mem"));
    }

    // =========================================================================
    // 3. CudaSm86Ptx codegen verification
    // =========================================================================
    let ptx = compile_cuda_ptx(&wire_mod).expect("CUDA PTX compilation must succeed");
    assert!(ptx.contains("// @axiom.entry_sig axpy_f64 params=[slice_ro_f64,slice_ro_f64,f64,slice_mut_f64] ret=u64"));
    assert!(ptx.contains(".param .u64 param_in0_ptr,"));
    assert!(ptx.contains(".param .u64 param_in0_len,"));
    assert!(ptx.contains(".param .u64 param_in1_ptr,"));
    assert!(ptx.contains(".param .u64 param_in1_len,"));
    assert!(ptx.contains(".param .f64 param_in2,"));
    assert!(ptx.contains(".param .u64 param_in3_ptr,"));
    assert!(ptx.contains(".param .u64 param_in3_len,"));
    assert!(ptx.contains("setp.ge.u64"));
    assert!(ptx.contains("ld.global.f64"));
    assert!(ptx.contains("st.global.f64"));
    assert!(ptx.contains("ld.global.u8"));
    assert!(ptx.contains("st.global.u8"));

    // =========================================================================
    // 4. NativeCdylib (100% #![forbid(unsafe_code)]) + Python SDK (Native & CUDA)
    // =========================================================================
    let cdylib_art = compiler
        .compile_module(&wire_mod, TargetTriple::NativeCdylib)
        .expect("NativeCdylib compilation must succeed");
    let rust_src = cdylib_art.target_text.as_ref().unwrap();
    assert!(rust_src.contains("#![forbid(unsafe_code)]"));
    assert!(rust_src.contains("AXIOM_SLICE_TABLE"));
    assert!(rust_src.contains("pub extern \"C\" fn axiom_slice_reset"));
    assert!(rust_src.contains("pub extern \"C\" fn axiom_slice_alloc"));
    assert!(rust_src.contains("pub extern \"C\" fn axiom_slice_write_u64"));
    assert!(rust_src.contains("pub extern \"C\" fn axiom_slice_read_u64"));
    assert_zero_standalone_forbidden_kw(rust_src);

    let c_hdr = emit_c_header(&wire_mod);
    assert!(c_hdr.contains("void axiom_slice_reset(void);"));
    assert!(c_hdr.contains("uint64_t axiom_slice_alloc(uint64_t len);"));

    let temp_dir = make_temp_test_dir("axiom_v50_slices");
    let lib_file = format!("v50_slices.{}", native_cdylib_extension());
    let dll_path = temp_dir.join(&lib_file);
    fs::write(&dll_path, &cdylib_art.target_bytes).unwrap();

    // Also write a second copy WITHOUT `_ctypes.py` or `.h` to prove embedded ABI metadata works standalone!
    let standalone_dll_path = temp_dir.join(format!("v50_standalone.{}", native_cdylib_extension()));
    fs::write(&standalone_dll_path, &cdylib_art.target_bytes).unwrap();

    let py_wrapper = emit_python_ctypes_wrapper(&wire_mod, &lib_file);
    assert!(py_wrapper.contains("FUNCTION_SIGNATURES"));
    fs::write(temp_dir.join("v50_slices_ctypes.py"), &py_wrapper).unwrap();
    fs::write(temp_dir.join("v50_slices.ptx"), &ptx).unwrap();
    fs::write(
        temp_dir.join("valid.pcc.json"),
        r#"{"manifest":{"manifest_id":"v50_test","formal_invariants":[]},"proofs":[]}"#,
    )
    .unwrap();
    fs::write(
        temp_dir.join("tampered.pcc.json"),
        r#"{"manifest":{"manifest_id":"TAMPERED"},"proofs":[]}"#,
    )
    .unwrap();

    let ws_root = workspace_root();
    let py_script = r#"
import json
import sys
from pathlib import Path

d = Path(sys.argv[1])
ws = Path(sys.argv[2])
dll_name = sys.argv[3]
standalone_name = sys.argv[4]
expected_dot = int(sys.argv[5])
expected_fnv = int(sys.argv[6])

sys.path.insert(0, str(ws / "python"))
from axiom_sdk.client import TamperedCertificateError, VerifiedCudaModule, VerifiedNativeModule

class MockDaemon:
    def verify_bundle(self, pcc_path):
        txt = Path(pcc_path).read_text(encoding="utf-8")
        if "TAMPERED" in txt:
            raise TamperedCertificateError("Tampered PCC rejected")
        return {"status": "ACCEPTED", "manifest_id": "v50_test", "trust_tier": 3}

daemon = MockDaemon()

# 1. Fail-closed tampered PCC rejection
try:
    VerifiedNativeModule.load(d / dll_name, d / "tampered.pcc.json", daemon_client=daemon)
    raise AssertionError("Tampered PCC must be rejected")
except TamperedCertificateError:
    pass

# 2. VerifiedNativeModule WITH companion _ctypes.py AND standalone (embedded ABI metadata only)
for target_dll in (d / dll_name, d / standalone_name):
    with VerifiedNativeModule.load(target_dll, d / "valid.pcc.json", daemon_client=daemon) as mod:
        assert mod.has_slice_table is True
        x = [i * 1.25 - 4.5 for i in range(19)]
        y = [100.0 - i * 0.75 for i in range(19)]
        out = [0.0] * 19
        n_ret = mod.axpy_f64(x, y, 2.5, out)
        assert n_ret == 19
        for i in range(19):
            assert out[i] == 2.5 * x[i] + y[i]

        # Empty slices
        empty_out = []
        assert mod.axpy_f64([], [], 2.5, empty_out) == 0
        assert empty_out == []

        # dot_u64 & fnv1a_u8 & xor_u8_inplace
        a = [v * 3 for v in range(1, 18)]
        b = [v * 7 + 1 for v in range(1, 18)]
        assert mod.dot_u64(a, b) == expected_dot

        payload = b"axiom-v50-wave1c-slices"
        assert mod.fnv1a_u8(payload) == expected_fnv
        buf_mut = bytearray(len(payload))
        assert mod.xor_u8_inplace(payload, 0x5A, buf_mut) == len(payload)
        assert bytes(buf_mut) == bytes(ch ^ 0x5A for ch in payload)

        # 500 sequential calls without memory leak
        for it in range(500):
            o4 = [0.0, 0.0, 0.0, 0.0]
            assert mod.axpy_f64([1.0, 2.0, 3.0, 4.0], [5.0, 6.0, 7.0, 8.0], float(it), o4) == 4
            assert o4[3] == float(it) * 4.0 + 8.0

        try:
            import numpy as np
            nx = np.array(x, dtype=np.float64)
            ny = np.array(y, dtype=np.float64)
            nout = np.zeros_like(nx)
            assert mod.axpy_f64(nx, ny, 2.5, nout) == 19
            assert np.allclose(nout, 2.5 * nx + ny, rtol=0.0, atol=0.0)
        except ImportError:
            pass

# 3. Live CUDA PTX execution via VerifiedCudaModule (when CUDA GPU is available)
try:
    import torch
    has_cuda = torch.cuda.is_available()
except ImportError:
    has_cuda = False

if has_cuda:
    with VerifiedCudaModule.load(d / "v50_slices.ptx", d / "valid.pcc.json", daemon_client=daemon) as cmod:
        gx = torch.tensor([i * 1.25 - 4.5 for i in range(19)], dtype=torch.float64, device="cuda:0")
        gy = torch.tensor([100.0 - i * 0.75 for i in range(19)], dtype=torch.float64, device="cuda:0")
        gout = torch.zeros(19, dtype=torch.float64, device="cuda:0")
        ptr_before = gout.data_ptr()
        ret_n = cmod.axpy_f64(gx, gy, 2.5, gout)
        assert ret_n == 19
        assert gout.data_ptr() == ptr_before, "CUDA tensor slice binding must be zero-copy in-place"
        assert torch.allclose(gout, 2.5 * gx + gy, rtol=0.0, atol=1e-12)

        # Empty CUDA slices
        ez = torch.empty(0, dtype=torch.float64, device="cuda:0")
        assert cmod.axpy_f64(ez, ez, 2.5, ez) == 0

        # dot_u64 & fnv1a_u8 & xor_u8_inplace on GPU
        ga = torch.tensor([v * 3 for v in range(1, 18)], dtype=torch.int64, device="cuda:0")
        gb = torch.tensor([v * 7 + 1 for v in range(1, 18)], dtype=torch.int64, device="cuda:0")
        assert cmod.dot_u64(ga, gb) == expected_dot

        payload = b"axiom-v50-wave1c-slices"
        assert cmod.fnv1a_u8(payload) == expected_fnv
        g_dst = bytearray(len(payload))
        assert cmod.xor_u8_inplace(payload, 0x5A, g_dst) == len(payload)
        assert bytes(g_dst) == bytes(ch ^ 0x5A for ch in payload)

print("V50_MULTI_SLICE_PARITY_OK")
"#;

    let py_out = Command::new(find_python_executable())
        .arg("-c")
        .arg(py_script)
        .arg(&temp_dir)
        .arg(&ws_root)
        .arg(&lib_file)
        .arg(standalone_dll_path.file_name().unwrap())
        .arg(expected_dot.to_string())
        .arg(expected_fnv.to_string())
        .output()
        .expect("Python test script must run");
    let _ = fs::remove_dir_all(&temp_dir);

    assert!(
        py_out.status.success(),
        "v5.0 multi-slice Python/CUDA test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&py_out.stdout),
        String::from_utf8_lossy(&py_out.stderr)
    );
    assert!(String::from_utf8_lossy(&py_out.stdout).contains("V50_MULTI_SLICE_PARITY_OK"));
}

#[test]
fn test_v50_tagged_sum_types_option_and_result_across_wasm_native_and_cuda() {
    let wire_mod = build_tagged_sum_types_module();
    let compiler = AxiomBackendCompiler::new();

    // 1. Wasm32Wasi execution + guest struct inspection
    let wasm_art = compiler
        .compile_module(&wire_mod, TargetTriple::Wasm32Wasi)
        .expect("Wasm32Wasi compilation for OptionU64/ResultU64 must succeed");
    let mut host = WitHost::from_wasm_bytes_with_fuel(&wasm_art.target_bytes, 10_000_000)
        .expect("WitHost instantiation must succeed");

    let (none_out, _) = host
        .invoke_scalar_strings("checked_div_opt", &["84".to_string(), "0".to_string()], None)
        .unwrap();
    let none_ptr = none_out[0].as_i64().unwrap() as i32;
    let none_fields = host.read_guest_struct_u64_fields(none_ptr, 3).unwrap();
    assert_eq!(none_fields[0], 0, "None tag must be 0");

    let (some_out, _) = host
        .invoke_scalar_strings("checked_div_opt", &["84".to_string(), "2".to_string()], None)
        .unwrap();
    let some_ptr = some_out[0].as_i64().unwrap() as i32;
    let some_fields = host.read_guest_struct_u64_fields(some_ptr, 3).unwrap();
    assert_eq!(some_fields[0], 1, "Some tag must be 1");
    assert_eq!(some_fields[2], 42, "Some payload must be 42");

    let (unwrap_none, _) = host
        .invoke_scalar_strings(
            "unwrap_or_opt",
            &[none_ptr.to_string(), "999".to_string()],
            None,
        )
        .unwrap();
    assert_eq!(unwrap_none[0].as_i64(), Some(999));

    let (unwrap_some, _) = host
        .invoke_scalar_strings(
            "unwrap_or_opt",
            &[some_ptr.to_string(), "999".to_string()],
            None,
        )
        .unwrap();
    assert_eq!(unwrap_some[0].as_i64(), Some(42));

    // 2. CudaSm86Ptx compilation
    let ptx = compile_cuda_ptx(&wire_mod).expect("CUDA PTX compilation for sum types must succeed");
    assert!(ptx.contains(".visible .entry checked_div_opt"));
    assert!(ptx.contains(".visible .entry checked_div_res"));

    // 3. NativeCdylib #[repr(C)] struct + C header + Python VerifiedNativeModule
    let cdylib_art = compiler
        .compile_module(&wire_mod, TargetTriple::NativeCdylib)
        .expect("NativeCdylib compilation for sum types must succeed");
    let rust_src = cdylib_art.target_text.as_ref().unwrap();
    assert!(rust_src.contains("#[repr(C)]"));
    assert!(rust_src.contains("pub struct OptionU64"));
    assert!(rust_src.contains("pub struct ResultU64"));
    assert_zero_standalone_forbidden_kw(rust_src);

    let c_hdr = emit_c_header(&wire_mod);
    assert!(c_hdr.contains("OptionU64 checked_div_opt(uint64_t arg0, uint64_t arg1);"));
    assert!(c_hdr.contains("ResultU64 checked_div_res(uint64_t arg0, uint64_t arg1);"));

    let temp_dir = make_temp_test_dir("axiom_v50_enums");
    let lib_file = format!("v50_enums.{}", native_cdylib_extension());
    let dll_path = temp_dir.join(&lib_file);
    fs::write(&dll_path, &cdylib_art.target_bytes).unwrap();
    fs::write(
        temp_dir.join("valid.pcc.json"),
        r#"{"manifest":{"manifest_id":"v50_enum_test","formal_invariants":[]},"proofs":[]}"#,
    )
    .unwrap();

    let ws_root = workspace_root();
    let py_script = r#"
import sys
from pathlib import Path

d = Path(sys.argv[1])
ws = Path(sys.argv[2])
dll_name = sys.argv[3]

sys.path.insert(0, str(ws / "python"))
from axiom_sdk.client import VerifiedNativeModule

class MockDaemon:
    def verify_bundle(self, pcc_path):
        return {"status": "ACCEPTED", "manifest_id": "v50_enum_test", "trust_tier": 3}

# Loaded WITHOUT _ctypes.py to verify embedded ABI struct/enum reconstruction!
with VerifiedNativeModule.load(d / dll_name, d / "valid.pcc.json", daemon_client=MockDaemon()) as mod:
    r_none = mod.checked_div_opt(84, 0)
    assert r_none.__axiom_enum_tag == 0
    assert r_none.tag == 0
    assert r_none.variant == "None"
    assert r_none.to_dict() == {"tag": 0, "variant": "None"}
    assert mod.unwrap_or_opt(r_none, 777) == 777

    r_some = mod.checked_div_opt(84, 2)
    assert r_some.__axiom_enum_tag == 1
    assert r_some.tag == 1
    assert r_some.variant == "Some"
    assert r_some.val == 42
    assert r_some.to_dict() == {"tag": 1, "variant": "Some", "val": 42}
    assert mod.unwrap_or_opt(r_some, 777) == 42

    res_err = mod.checked_div_res(10, 0)
    assert res_err.to_dict() == {"tag": 1, "variant": "Err", "code": 500}

    res_ok = mod.checked_div_res(90, 3)
    assert res_ok.to_dict() == {"tag": 0, "variant": "Ok", "val": 30}

print("V50_ENUM_PARITY_OK")
"#;

    let py_out = Command::new(find_python_executable())
        .arg("-c")
        .arg(py_script)
        .arg(&temp_dir)
        .arg(&ws_root)
        .arg(&lib_file)
        .output()
        .expect("Python enum test script must run");
    let _ = fs::remove_dir_all(&temp_dir);

    assert!(
        py_out.status.success(),
        "v5.0 enum Python test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&py_out.stdout),
        String::from_utf8_lossy(&py_out.stderr)
    );
    assert!(String::from_utf8_lossy(&py_out.stdout).contains("V50_ENUM_PARITY_OK"));
}

#[test]
fn test_v50_i64_and_f32_multi_slices_across_wasm_native_and_cuda() {
    // scale_i64_and_f32(xi: &[i64], out_i: &mut [i64], xf: &[f32], out_f: &mut [f32]) -> i64
    // scope inside let n = slice_len(out_i): [xi, out_i, xf, out_f, n]
    // scope inside theta (i, sum_i): [xi(6), out_i(5), xf(4), out_f(3), n(2), i(1), sum_i(0)]
    let body = WireExpr::Let(
        Box::new(WireExpr::Call(
            "slice_len".to_string(),
            vec![WireExpr::Var(2)],
        )),
        Box::new(theta_loop(
            vec![WireExpr::ConstU64(0), WireExpr::ConstI64(0)],
            WireExpr::Binary(
                "<".to_string(),
                Box::new(WireExpr::Var(1)),
                Box::new(WireExpr::Var(2)),
            ),
            vec![
                WireExpr::Add(Box::new(WireExpr::Var(1)), Box::new(WireExpr::ConstU64(1))),
                WireExpr::Block(vec![
                    WireExpr::Call(
                        "slice_set_f32".to_string(),
                        vec![
                            WireExpr::Var(3),
                            WireExpr::Var(1),
                            WireExpr::Mul(
                                Box::new(WireExpr::Call(
                                    "slice_get_f32".to_string(),
                                    vec![WireExpr::Var(4), WireExpr::Var(1)],
                                )),
                                Box::new(WireExpr::Call(
                                    "f64_to_f32".to_string(),
                                    vec![WireExpr::ConstF64(2.0f64.to_bits())],
                                )),
                            ),
                        ],
                    ),
                    WireExpr::Add(
                        Box::new(WireExpr::Var(0)),
                        Box::new(WireExpr::Call(
                            "slice_set_i64".to_string(),
                            vec![
                                WireExpr::Var(5),
                                WireExpr::Var(1),
                                WireExpr::Sub(
                                    Box::new(WireExpr::ConstI64(0)),
                                    Box::new(WireExpr::Call(
                                        "slice_get_i64".to_string(),
                                        vec![WireExpr::Var(6), WireExpr::Var(1)],
                                    )),
                                ),
                            ],
                        )),
                    ),
                ]),
            ],
        )),
    );

    let wire_mod = WireModule {
        hash: [0x52; 32],
        decls: vec![WireDecl::Func(WireFunc {
            name: "scale_i64_and_f32".to_string(),
            params: vec![
                "&[i64]".to_string(),
                "&mut [i64]".to_string(),
                "&[f32]".to_string(),
                "&mut [f32]".to_string(),
            ],
            param_borrows: vec![],
            ret_type: "i64".to_string(),
            effects: vec!["mem".to_string()],
            requires: vec![],
            ensures: vec![],
            body,
        })],
    };

    let compiler = AxiomBackendCompiler::new();
    let _ll = compiler
        .compile_module(&wire_mod, TargetTriple::X86_64Native)
        .expect("LLVM IR for i64/f32 slices must pass validate_ssa");

    let wasm_art = compiler
        .compile_module(&wire_mod, TargetTriple::Wasm32Wasi)
        .expect("Wasm compilation for i64/f32 slices must succeed");
    let mut host = WitHost::from_wasm_bytes_with_fuel(&wasm_art.target_bytes, 10_000_000).unwrap();
    let mut w_args = [
        FfiValue::SliceI64(vec![-10, 25, -40, 5]),
        FfiValue::SliceI64(vec![0; 4]),
        FfiValue::SliceF32(vec![1.5, -2.25, 0.5, 4.0]),
        FfiValue::SliceF32(vec![0.0; 4]),
    ];
    let (w_ret, _) = host
        .invoke_with_slices("scale_i64_and_f32", &mut w_args, None)
        .unwrap();
    assert_eq!(w_ret[0].as_i64(), Some(10 - 25 + 40 - 5));
    assert_eq!(w_args[1].as_slice_i64(), Some(&[10, -25, 40, -5][..]));
    assert_eq!(w_args[3].as_slice_f32(), Some(&[3.0, -4.5, 1.0, 8.0][..]));

    // Also verify negative signed `i64` return (`-376584`) on Wasm
    let mut w_neg_args = [
        FfiValue::SliceI64(vec![300_000, 100_000, -23_416, 0]),
        FfiValue::SliceI64(vec![0; 4]),
        FfiValue::SliceF32(vec![1.0; 4]),
        FfiValue::SliceF32(vec![0.0; 4]),
    ];
    let (w_neg_ret, _) = host
        .invoke_with_slices("scale_i64_and_f32", &mut w_neg_args, None)
        .unwrap();
    assert_eq!(w_neg_ret[0].as_i64(), Some(-376_584));

    let ptx = compile_cuda_ptx(&wire_mod).expect("CUDA PTX for i64/f32 slices must succeed");
    assert!(ptx.contains("ld.global.s64"));
    assert!(ptx.contains("st.global.s64"));
    assert!(ptx.contains("ld.global.f32"));
    assert!(ptx.contains("st.global.f32"));

    let cdylib_art = compiler
        .compile_module(&wire_mod, TargetTriple::NativeCdylib)
        .expect("NativeCdylib for i64/f32 slices must succeed");
    assert_zero_standalone_forbidden_kw(cdylib_art.target_text.as_ref().unwrap());

    let temp_dir = make_temp_test_dir("axiom_v50_i64_f32");
    let lib_file = format!("v50_if.{}", native_cdylib_extension());
    fs::write(temp_dir.join(&lib_file), &cdylib_art.target_bytes).unwrap();
    fs::write(temp_dir.join("v50_if.ptx"), &ptx).unwrap();
    fs::write(
        temp_dir.join("valid.pcc.json"),
        r#"{"manifest":{"manifest_id":"v50_if_test","formal_invariants":[]},"proofs":[]}"#,
    )
    .unwrap();

    let ws_root = workspace_root();
    let py_script = r#"
import sys
from pathlib import Path

d = Path(sys.argv[1])
ws = Path(sys.argv[2])
dll_name = sys.argv[3]

sys.path.insert(0, str(ws / "python"))
from axiom_sdk.client import VerifiedCudaModule, VerifiedNativeModule

class MockDaemon:
    def verify_bundle(self, pcc_path):
        return {"status": "ACCEPTED", "manifest_id": "v50_if_test", "trust_tier": 3}

daemon = MockDaemon()
with VerifiedNativeModule.load(d / dll_name, d / "valid.pcc.json", daemon_client=daemon) as mod:
    out_i = [0, 0, 0, 0]
    out_f = [0.0, 0.0, 0.0, 0.0]
    s = mod.scale_i64_and_f32([-10, 25, -40, 5], out_i, [1.5, -2.25, 0.5, 4.0], out_f)
    assert s == 20
    assert out_i == [10, -25, 40, -5]
    assert out_f == [3.0, -4.5, 1.0, 8.0]
    out_i_neg = [0, 0, 0, 0]
    assert mod.scale_i64_and_f32([300000, 100000, -23416, 0], out_i_neg, [1.0]*4, out_f) == -376584
    assert out_i_neg == [-300000, -100000, 23416, 0]

try:
    import torch
    has_cuda = torch.cuda.is_available()
except ImportError:
    has_cuda = False

if has_cuda:
    with VerifiedCudaModule.load(d / "v50_if.ptx", d / "valid.pcc.json", daemon_client=daemon) as cmod:
        xi = torch.tensor([-10, 25, -40, 5], dtype=torch.int64, device="cuda:0")
        oi = torch.zeros(4, dtype=torch.int64, device="cuda:0")
        xf = torch.tensor([1.5, -2.25, 0.5, 4.0], dtype=torch.float32, device="cuda:0")
        of = torch.zeros(4, dtype=torch.float32, device="cuda:0")
        gs = cmod.scale_i64_and_f32(xi, oi, xf, of)
        assert gs == 20
        assert oi.cpu().tolist() == [10, -25, 40, -5]
        assert of.cpu().tolist() == [3.0, -4.5, 1.0, 8.0]
        # Verify negative signed i64 return (`[P1-BACKEND-01]` regression guard)
        xi_neg = torch.tensor([300000, 100000, -23416, 0], dtype=torch.int64, device="cuda:0")
        oi_neg = torch.zeros(4, dtype=torch.int64, device="cuda:0")
        gs_neg = cmod.scale_i64_and_f32(xi_neg, oi_neg, xf, of)
        assert gs_neg == -376584, f"Expected signed -376584, got {gs_neg}"
        assert oi_neg.cpu().tolist() == [-300000, -100000, 23416, 0]

print("V50_I64_F32_OK")
"#;

    let py_out = Command::new(find_python_executable())
        .arg("-c")
        .arg(py_script)
        .arg(&temp_dir)
        .arg(&ws_root)
        .arg(&lib_file)
        .output()
        .unwrap();
    let _ = fs::remove_dir_all(&temp_dir);
    assert!(
        py_out.status.success(),
        "i64/f32 slice test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&py_out.stdout),
        String::from_utf8_lossy(&py_out.stderr)
    );
    assert!(String::from_utf8_lossy(&py_out.stdout).contains("V50_I64_F32_OK"));
}

#[test]
fn test_v50_end_to_end_surface_parse_slices_and_match_enums() {
    use axiom_codec::isomorphism::surface_to_wire;
    use axiom_codec::parser::parse_surface;

    let src = r#"mod v50_e2e_surface

type OptionU64 = None | Some { val: u64 }

fn axpy_surface(x: &[f64], y: &[f64], alpha: f64, out: &mut [f64]) -> u64 with [mem] {
  let n: u64 = slice_len(out)
  loop (i = 0, cnt = 0; i < n; i + 1, {
    let vx: f64 = slice_get_f64(x, i)
    let vy: f64 = slice_get_f64(y, i)
    let _w: f64 = slice_set_f64(out, i, alpha * vx + vy)
    cnt + 1
  })
}

fn safe_head_u64(xs: &[u64]) -> OptionU64 with [pure] {
  if slice_len(xs) == 0 then None else Some { val: slice_get_u64(xs, 0) }
}

fn unwrap_head_or(xs: &[u64], fallback: u64) -> u64 with [pure] {
  let h: OptionU64 = safe_head_u64(xs)
  match h {
    case None => fallback
    case Some { val: v } => v + 10
  }
}
"#;

    let parsed = parse_surface(src).expect("v5.0 AXIOM-Surface parse must succeed");
    let wire_mod = surface_to_wire(&parsed).expect("surface_to_wire must succeed");

    let compiler = AxiomBackendCompiler::new();
    let wasm_art = compiler
        .compile_module(&wire_mod, TargetTriple::Wasm32Wasi)
        .expect("End-to-end surface->Wasm32Wasi compilation must succeed");
    let mut host = WitHost::from_wasm_bytes_with_fuel(&wasm_art.target_bytes, 20_000_000).unwrap();

    let mut axpy_args = [
        FfiValue::SliceF64(vec![2.0, 4.0, 6.0]),
        FfiValue::SliceF64(vec![1.0, 3.0, 5.0]),
        FfiValue::F64(10.0),
        FfiValue::SliceF64(vec![0.0; 3]),
    ];
    let (ret, _) = host
        .invoke_with_slices("axpy_surface", &mut axpy_args, None)
        .unwrap();
    assert_eq!(ret[0].as_i64(), Some(3));
    assert_eq!(axpy_args[3].as_slice_f64(), Some(&[21.0, 43.0, 65.0][..]));

    let (empty_h, _) = host
        .call_with_slices(
            "unwrap_head_or",
            &[FfiValue::SliceU64(vec![]), FfiValue::U64(99)],
            None,
        )
        .unwrap();
    assert_eq!(empty_h[0].as_i64(), Some(99));

    let (nonempty_h, _) = host
        .call_with_slices(
            "unwrap_head_or",
            &[FfiValue::SliceU64(vec![32, 64]), FfiValue::U64(99)],
            None,
        )
        .unwrap();
    assert_eq!(nonempty_h[0].as_i64(), Some(42));

    let cdylib_art = compiler
        .compile_module(&wire_mod, TargetTriple::NativeCdylib)
        .expect("End-to-end surface->NativeCdylib compilation must succeed");
    assert_zero_standalone_forbidden_kw(cdylib_art.target_text.as_ref().unwrap());

    let ptx = compile_cuda_ptx(&wire_mod).expect("End-to-end surface->CudaSm86Ptx must succeed");
    assert!(ptx.contains(".visible .entry axpy_surface"));
    assert!(ptx.contains(".visible .entry unwrap_head_or"));
}
