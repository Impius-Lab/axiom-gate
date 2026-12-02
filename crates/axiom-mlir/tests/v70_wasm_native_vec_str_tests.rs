#![forbid(unsafe_code)]

//! AXIOM `v7.0` Wasm32-WASI & Safe-Rust Native `.dll` Integration Tests (`crates/axiom-mlir`).
//!
//! Verifies:
//! 1. Legacy concrete Wasm modules remain 100% deterministic with zero `v7.0` overhead.
//! 2. `Wasm32Wasi` live `wasmi` execution of all 10 `Vec<T>` and 10 `Str` intrinsics (including
//!    `Vec<f64>`, `Vec<Point>`, zero-copy `vec_as_slice`, RFC-3629 UTF-8 validation, FBIP/COW
//!    `str_concat`, `O(1)` region teardown) matches `axiom_runtime::WireInterpreter` bit-for-bit.
//! 3. `Wasm32Wasi` live WASI 0.2 sandbox execution of all 7 `"axiom_wasi"` host imports against a
//!    real jailed temp directory and real loopback HTTP/1.1 server, plus fail-closed capability,
//!    path-traversal, and host-allowlist rejection.
//! 4. Safe-Rust Native `.dll` (`#![forbid(unsafe_code)]`) compilation, C header, Python `ctypes`
//!    bindings, all 26 `V70_NATIVE_EXPORTS`, zero-copy `axiom_vec_as_slice` readback, and live
//!    execution via Python `ctypes` matching Wasm & `WireInterpreter` bit-for-bit.

use axiom_codec::{monomorphize_surface_module, parse_surface, surface_to_wire, WireModule};
use axiom_ffi::{CapabilitySandboxPolicy, FfiError, SandboxConfig, WitHost};
use axiom_mlir::targets::wasm::WasmCompiler;
use axiom_mlir::{
    emit_c_header, emit_python_ctypes_wrapper, emit_rust_source, AxiomBackendCompiler,
    BackendCompiler, TargetTriple, V70_NATIVE_EXPORTS,
};
use axiom_runtime::{RuntimeValue, WireInterpreter};
use std::io::{Read, Write};
use std::net::TcpListener;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use wasmi::Val;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

fn unique_temp_dir(prefix: &str) -> PathBuf {
    let id = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "axiom_v70_mlir_{prefix}_{}_{}",
        std::process::id(),
        id
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

fn parse_to_wire(src: &str) -> WireModule {
    let ast = parse_surface(src).unwrap_or_else(|e| panic!("surface parse failed: {e:?}\n{src}"));
    let mono = monomorphize_surface_module(&ast)
        .unwrap_or_else(|e| panic!("monomorphize failed: {e:?}\n{src}"));
    surface_to_wire(&mono).unwrap_or_else(|e| panic!("surface_to_wire failed: {e:?}\n{src}"))
}

fn eval_wire_u64(module: &WireModule, fn_name: &str, args: &[RuntimeValue]) -> u64 {
    let mut perceus_mod = module.clone();
    axiom_perceus::pipeline::run_memory_passes(&mut perceus_mod)
        .expect("Perceus memory passes for WireInterpreter");
    let mut interp = WireInterpreter::new(&perceus_mod);
    let val = interp
        .eval_func(fn_name, args.to_vec())
        .unwrap_or_else(|e| panic!("WireInterpreter::{fn_name} failed: {e:?}"));
    match val {
        RuntimeValue::U64(n) => n,
        RuntimeValue::I64(n) => n as u64,
        RuntimeValue::Bool(b) => u64::from(b),
        other => panic!("expected u64/i64/bool from {fn_name}, got {other:?}"),
    }
}

fn eval_wire_f64(module: &WireModule, fn_name: &str, args: &[RuntimeValue]) -> f64 {
    let mut perceus_mod = module.clone();
    axiom_perceus::pipeline::run_memory_passes(&mut perceus_mod)
        .expect("Perceus memory passes for WireInterpreter");
    let mut interp = WireInterpreter::new(&perceus_mod);
    let val = interp
        .eval_func(fn_name, args.to_vec())
        .unwrap_or_else(|e| panic!("WireInterpreter::{fn_name} failed: {e:?}"));
    match val {
        RuntimeValue::F64(bits) => f64::from_bits(bits),
        other => panic!("expected f64 from {fn_name}, got {other:?}"),
    }
}

fn run_wasm_u64(wasm: &[u8], fn_name: &str, args: &[Val]) -> u64 {
    let compiler = WasmCompiler::new();
    let (res, _) = compiler
        .execute_live(wasm, fn_name, args, Some(50_000_000))
        .unwrap_or_else(|e| panic!("Wasm execute_live({fn_name}) failed: {e:?}"));
    match res.first() {
        Some(Val::I64(n)) => *n as u64,
        Some(Val::I32(n)) => (*n as u32) as u64,
        other => panic!("expected i64/i32 from Wasm {fn_name}, got {other:?}"),
    }
}

fn run_wasm_f64(wasm: &[u8], fn_name: &str, args: &[Val]) -> f64 {
    let compiler = WasmCompiler::new();
    let (res, _) = compiler
        .execute_live(wasm, fn_name, args, Some(50_000_000))
        .unwrap_or_else(|e| panic!("Wasm execute_live({fn_name}) failed: {e:?}"));
    match res.first() {
        Some(Val::F64(v)) => f64::from(*v),
        other => panic!("expected f64 from Wasm {fn_name}, got {other:?}"),
    }
}

/// Starts a real single-shot-per-connection loopback HTTP/1.1 server handling `max_requests` requests.
/// Routes:
/// - `GET /ping` -> `200 OK`, body `"pong-v70"`
/// - `POST /echo` -> `200 OK`, echoes request body verbatim
fn spawn_loopback_http_server(max_requests: usize) -> (String, thread::JoinHandle<()>) {
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback HTTP server");
    let addr = listener.local_addr().expect("local_addr").to_string();
    let handle = thread::spawn(move || {
        for _ in 0..max_requests {
            let Ok((mut stream, _)) = listener.accept() else {
                break;
            };
            let _ = stream.set_read_timeout(Some(std::time::Duration::from_secs(5)));
            let mut req_buf = Vec::new();
            let mut tmp = [0u8; 4096];
            let mut header_end = None;
            let mut content_len = 0usize;
            loop {
                match stream.read(&mut tmp) {
                    Ok(0) => break,
                    Ok(n) => {
                        req_buf.extend_from_slice(&tmp[..n]);
                        if header_end.is_none() {
                            if let Some(pos) = req_buf.windows(4).position(|w| w == b"\r\n\r\n") {
                                header_end = Some(pos + 4);
                                let hdr_str = String::from_utf8_lossy(&req_buf[..pos]);
                                for line in hdr_str.lines() {
                                    if let Some((k, v)) = line.split_once(':') {
                                        if k.trim().eq_ignore_ascii_case("content-length") {
                                            content_len = v.trim().parse().unwrap_or(0);
                                        }
                                    }
                                }
                            }
                        }
                        if let Some(he) = header_end {
                            if req_buf.len() >= he + content_len {
                                break;
                            }
                        }
                    }
                    Err(_) => break,
                }
            }
            let req_line = String::from_utf8_lossy(&req_buf)
                .lines()
                .next()
                .unwrap_or("")
                .to_string();
            let body_out: Vec<u8> = if req_line.starts_with("POST /echo") {
                if let Some(he) = header_end {
                    let end = (he + content_len).min(req_buf.len());
                    req_buf[he..end].to_vec()
                } else {
                    Vec::new()
                }
            } else if req_line.starts_with("GET /ping") {
                b"pong-v70".to_vec()
            } else {
                b"not-found".to_vec()
            };
            let status = if req_line.starts_with("GET /ping") || req_line.starts_with("POST /echo")
            {
                "200 OK"
            } else {
                "404 Not Found"
            };
            let resp = format!(
                "HTTP/1.1 {status}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                body_out.len()
            );
            let _ = stream.write_all(resp.as_bytes());
            let _ = stream.write_all(&body_out);
            let _ = stream.flush();
        }
    });
    (addr, handle)
}

// ============================================================================
// 1. Legacy Concrete Wasm Zero-Overhead & Byte-Identity Regression
// ============================================================================

#[test]
fn test_v70_legacy_concrete_wasm_zero_overhead_and_deterministic() {
    let src = r#"
mod legacy_arith

fn add_pair(a: i64, b: i64) -> i64 with [pure] {
    a + b
}
"#;
    let wire = parse_to_wire(src);
    let backend = AxiomBackendCompiler::new();
    let art1 = backend
        .compile_module(&wire, TargetTriple::Wasm32Wasi)
        .expect("compile legacy Wasm 1");
    let art2 = backend
        .compile_module(&wire, TargetTriple::Wasm32Wasi)
        .expect("compile legacy Wasm 2");
    assert_eq!(art1.target_bytes, art2.target_bytes);
    let wat = art1.target_text.as_deref().expect("WAT text");
    assert!(wat.contains("(memory (export \"memory\") 4 64)"));
    assert!(!wat.contains("axiom_wasi"));
    assert!(!wat.contains("$__v70_"));
    assert!(!wat.contains("$axiom_vec_alloc"));
    assert_eq!(
        run_wasm_u64(&art1.target_bytes, "add_pair", &[Val::I64(19), Val::I64(23)]),
        42
    );
}

// ============================================================================
// 2. Wasm32 Vec<T> Lifecycle (u64, f64, Struct, Zero-Copy Slice, OOB Trap)
// ============================================================================

#[test]
fn test_v70_wasm_vec_lifecycle_and_wire_interpreter_parity() {
    let src = r#"
mod v70_vec_e2e
type Point = { x: u64, y: u64 }
type Option<T> = None | Some { val: T }

fn test_vec_u64_ops() -> u64 with [pure] {
    let mut v: Vec<u64> = vec_new<u64>(0)
    let c0 = vec_cap(v)
    let _p1 = vec_push(v, 10)
    let _p2 = vec_push(v, 20)
    let _p3 = vec_push(v, 30)
    let _p4 = vec_push(v, 40)
    let c4 = vec_cap(v)
    let _p5 = vec_push(v, 50)
    let c8 = vec_cap(v)
    let _s1 = vec_set(v, 1, 200)
    let sl = vec_as_slice(v)
    let sl_sum = slice_len(sl) + slice_get_u64(sl, 1) + slice_get_u64(sl, 4)
    let popped = match vec_pop(v) {
        case None => 0
        case Some { val: x } => x
    }
    let len_after_pop = vec_len(v)
    let cap_res = vec_reserve(v, 10)
    let _clr = vec_clear(v)
    let empty_pop = match vec_pop(v) {
        case None => 999
        case Some { val: x } => x
    }
    c0 + c4 + c8 + sl_sum + popped + len_after_pop + cap_res + vec_len(v) + empty_pop
}

fn test_vec_f64_ops() -> f64 with [pure] {
    let mut v: Vec<f64> = vec_new<f64>(2)
    let _p1 = vec_push(v, 1.5)
    let _p2 = vec_push(v, 2.25)
    let _p3 = vec_push(v, 3.75)
    let _s0 = vec_set(v, 0, 4.5)
    let sl = vec_as_slice(v)
    let s0 = slice_get_f64(sl, 0)
    let popped = match vec_pop(v) {
        case None => 0.0
        case Some { val: x } => x
    }
    s0 + vec_get(v, 1) + popped
}

fn test_vec_struct_ops() -> u64 with [pure] {
    let mut v: Vec<Point> = vec_new<Point>(2)
    let _p1 = vec_push(v, Point { x: 11, y: 22 })
    let _p2 = vec_push(v, Point { x: 33, y: 44 })
    let p0 = vec_get(v, 0)
    let p1 = match vec_pop(v) {
        case None => Point { x: 0, y: 0 }
        case Some { val: pt } => pt
    }
    p0.x + p0.y + p1.x + p1.y
}

fn test_vec_oob_trap() -> u64 with [pure] {
    let mut v: Vec<u64> = vec_new<u64>(2)
    let _p1 = vec_push(v, 7)
    vec_get(v, 5)
}
"#;
    let wire = parse_to_wire(src);
    let backend = AxiomBackendCompiler::new();
    let art = backend
        .compile_module(&wire, TargetTriple::Wasm32Wasi)
        .expect("compile v7.0 Vec Wasm");

    // 1. Vec<u64> full lifecycle parity:
    // c0(0) + c4(4) + c8(8) + sl_sum(5 + 200 + 50 = 255) + popped(50) + len_after_pop(4) + cap_res(16) + len(0) + empty_pop(999) = 1336
    let expected_u64 = eval_wire_u64(&wire, "test_vec_u64_ops", &[]);
    let wasm_u64 = run_wasm_u64(&art.target_bytes, "test_vec_u64_ops", &[]);
    assert_eq!(expected_u64, 1336);
    assert_eq!(wasm_u64, expected_u64);

    // 2. Vec<f64> bit-exact parity: 4.5 + 2.25 + 3.75 = 10.5
    let expected_f64 = eval_wire_f64(&wire, "test_vec_f64_ops", &[]);
    let wasm_f64 = run_wasm_f64(&art.target_bytes, "test_vec_f64_ops", &[]);
    assert_eq!(expected_f64.to_bits(), (10.5f64).to_bits());
    assert_eq!(wasm_f64.to_bits(), expected_f64.to_bits());

    // 3. Vec<Point> struct element parity: 11 + 22 + 33 + 44 = 110
    let expected_pt = eval_wire_u64(&wire, "test_vec_struct_ops", &[]);
    let wasm_pt = run_wasm_u64(&art.target_bytes, "test_vec_struct_ops", &[]);
    assert_eq!(expected_pt, 110);
    assert_eq!(wasm_pt, expected_pt);

    // 4. Fail-closed OOB trap
    let oob_res = WasmCompiler::new().execute_live(
        &art.target_bytes,
        "test_vec_oob_trap",
        &[],
        Some(10_000_000),
    );
    assert!(oob_res.is_err(), "vec_get OOB must trap fail-closed in Wasm");
}

// ============================================================================
// 3. Wasm32 Str Lifecycle (All 10 Intrinsics, RFC-3629 UTF-8, COW/FBIP, Trap)
// ============================================================================

#[test]
fn test_v70_wasm_str_lifecycle_utf8_and_wire_interpreter_parity() {
    let src = r#"
mod v70_str_e2e
type Option<T> = None | Some { val: T }
type Result<T, E> = Ok { val: T } | Err { err: E }

fn test_str_core_ops() -> u64 with [pure] {
    let a = "hello"
    let b = "_world"
    let c = str_concat(a, b)
    let d = str_concat(c, "!")
    let eq_ok = if str_eq(d, "hello_world!") then 1 else 0
    let eq_no = if str_eq(a, b) then 100 else 0
    let sw_ok = if str_starts_with(d, "hello_") then 2 else 0
    let sub = str_slice(d, 6, 11)
    let sub_ok = if str_eq(sub, "world") then 4 else 0
    let f_pos = match str_find(d, "wor") {
        case None => 999
        case Some { val: idx } => idx
    }
    let f_none = match str_find(d, "zzz") {
        case None => 77
        case Some { val: idx } => idx
    }
    let f_empty = match str_find(d, "") {
        case None => 88
        case Some { val: idx } => idx
    }
    let b0 = str_byte_at(a, 0)
    let n_str = str_from_u64(123456)
    let parsed_ok = match str_parse_u64(n_str) {
        case Ok { val: v } => v
        case Err { err: e } => e
    }
    let err_empty = match str_parse_u64("") {
        case Ok { val: v } => v
        case Err { err: e } => e
    }
    let err_bad = match str_parse_u64("12a4") {
        case Ok { val: v } => v
        case Err { err: e } => e
    }
    let err_ovf = match str_parse_u64("18446744073709551616") {
        case Ok { val: v } => v
        case Err { err: e } => e
    }
    let zero_ok = if str_eq(str_from_u64(0), "0") then 8 else 0
    eq_ok + eq_no + sw_ok + sub_ok + f_pos + f_none + f_empty + b0 + parsed_ok + err_empty + err_bad + err_ovf + zero_ok + str_len(d)
}

fn test_str_cow_shared() -> u64 with [pure] {
    let base = str_concat("ax", "iom")
    let shared_copy = base
    let grown = str_concat(base, "_v7")
    str_len(shared_copy) * 100 + str_len(grown)
}

fn test_str_utf8_validation() -> u64 with [pure] {
    let mut ok_bytes: Vec<u8> = vec_new<u8>(10)
    let _b0 = vec_push(ok_bytes, 65)
    let _b1 = vec_push(ok_bytes, 195)
    let _b2 = vec_push(ok_bytes, 169)
    let _b3 = vec_push(ok_bytes, 226)
    let _b4 = vec_push(ok_bytes, 130)
    let _b5 = vec_push(ok_bytes, 172)
    let _b6 = vec_push(ok_bytes, 240)
    let _b7 = vec_push(ok_bytes, 159)
    let _b8 = vec_push(ok_bytes, 154)
    let _b9 = vec_push(ok_bytes, 128)
    let ok_len = match str_from_utf8(vec_as_slice(ok_bytes)) {
        case Ok { val: s } => str_len(str_slice(s, 1, 6))
        case Err { err: off } => 900 + off
    }

    let mut overlong: Vec<u8> = vec_new<u8>(3)
    let _o0 = vec_push(overlong, 65)
    let _o1 = vec_push(overlong, 192)
    let _o2 = vec_push(overlong, 175)
    let err_overlong = match str_from_utf8(vec_as_slice(overlong)) {
        case Ok { val: s } => 800 + str_len(s)
        case Err { err: off } => off
    }

    let mut surrogate: Vec<u8> = vec_new<u8>(5)
    let _s0 = vec_push(surrogate, 65)
    let _s1 = vec_push(surrogate, 66)
    let _s2 = vec_push(surrogate, 237)
    let _s3 = vec_push(surrogate, 160)
    let _s4 = vec_push(surrogate, 128)
    let err_surr = match str_from_utf8(vec_as_slice(surrogate)) {
        case Ok { val: s } => 800 + str_len(s)
        case Err { err: off } => off
    }

    let mut trunc: Vec<u8> = vec_new<u8>(3)
    let _t0 = vec_push(trunc, 65)
    let _t1 = vec_push(trunc, 226)
    let _t2 = vec_push(trunc, 130)
    let err_trunc = match str_from_utf8(vec_as_slice(trunc)) {
        case Ok { val: s } => 800 + str_len(s)
        case Err { err: off } => off
    }

    ok_len * 1000 + err_overlong * 100 + err_surr * 10 + err_trunc
}

fn test_str_slice_mid_codepoint_trap() -> u64 with [pure] {
    let mut bytes: Vec<u8> = vec_new<u8>(2)
    let _b0 = vec_push(bytes, 195)
    let _b1 = vec_push(bytes, 169)
    match str_from_utf8(vec_as_slice(bytes)) {
        case Ok { val: s } => str_len(str_slice(s, 0, 1))
        case Err { err: off } => off
    }
}
"#;
    let wire = parse_to_wire(src);
    let backend = AxiomBackendCompiler::new();
    let art = backend
        .compile_module(&wire, TargetTriple::Wasm32Wasi)
        .expect("compile v7.0 Str Wasm");

    // 1. Core Str ops parity
    let exp_core = eval_wire_u64(&wire, "test_str_core_ops", &[]);
    let wasm_core = run_wasm_u64(&art.target_bytes, "test_str_core_ops", &[]);
    assert_eq!(wasm_core, exp_core);

    // 2. COW safety on shared Str (5 * 100 + 8 = 508)
    let exp_cow = eval_wire_u64(&wire, "test_str_cow_shared", &[]);
    let wasm_cow = run_wasm_u64(&art.target_bytes, "test_str_cow_shared", &[]);
    assert_eq!(exp_cow, 508);
    assert_eq!(wasm_cow, exp_cow);

    // 3. RFC-3629 UTF-8 valid + invalid offsets: ok_len=5, err_overlong=1, err_surr=2, err_trunc=1 -> 5121
    let exp_utf8 = eval_wire_u64(&wire, "test_str_utf8_validation", &[]);
    let wasm_utf8 = run_wasm_u64(&art.target_bytes, "test_str_utf8_validation", &[]);
    assert_eq!(exp_utf8, 5121);
    assert_eq!(wasm_utf8, exp_utf8);

    // 4. Mid-codepoint str_slice traps fail-closed
    let trap = WasmCompiler::new().execute_live(
        &art.target_bytes,
        "test_str_slice_mid_codepoint_trap",
        &[],
        Some(10_000_000),
    );
    assert!(
        trap.is_err(),
        "str_slice on mid-UTF-8 continuation byte must trap in Wasm"
    );
}

// ============================================================================
// 4. Wasm32 O(1) Region Teardown Under 500-Iteration Allocation Loop
// ============================================================================

#[test]
fn test_v70_wasm_region_o1_bulk_teardown_under_loop() {
    let src = r#"
mod v70_region_teardown

fn region_loop_sum(n: u64) -> u64 with [pure] {
    let mut acc: u64 = 0
    let _final_i = loop(i = 0; i < n; {
        let step = reg scratch {
            let mut v: Vec<u64> = vec_new<u64>(16)
            let _p = vec_push(v, i)
            let s = str_concat("row_", str_from_u64(i))
            vec_get(v, 0) + str_len(s)
        }
        acc = acc + step
        i + 1
    })
    acc
}
"#;
    let wire = parse_to_wire(src);
    let backend = AxiomBackendCompiler::new();
    let art = backend
        .compile_module(&wire, TargetTriple::Wasm32Wasi)
        .expect("compile region teardown Wasm");

    // 500 iterations allocating Vec + 3 Str handles per iteration would consume 2000+ headers & MBs
    // without O(1) region teardown; with O(1) teardown, it runs inside 10 initial pages cleanly!
    let expected = eval_wire_u64(&wire, "region_loop_sum", &[RuntimeValue::U64(500)]);
    let wasm_val = run_wasm_u64(&art.target_bytes, "region_loop_sum", &[Val::I64(500)]);
    assert_eq!(wasm_val, expected);
}

// ============================================================================
// 5. Wasm32 WASI 0.2 All 7 Host Imports Live Sandbox E2E + Fail-Closed Checks
// ============================================================================

#[test]
fn test_v70_wasm_wasi_all_seven_intrinsics_sandbox_e2e_and_fail_closed() {
    let jail_dir = unique_temp_dir("wasm_wasi_jail");
    let (http_addr, server_handle) = spawn_loopback_http_server(2);
    let ping_url = format!("http://{http_addr}/ping");
    let echo_url = format!("http://{http_addr}/echo");

    let src = format!(
        r#"
mod v70_wasi_live
type Result<T, E> = Ok {{ val: T }} | Err {{ err: E }}

fn run_all_wasi(
    c_clk: Cap<"clock">,
    c_io: Cap<"io">,
    c_fw: Cap<"fs.write">,
    c_fr: Cap<"fs.read">,
    c_http: Cap<"net.http">
) -> u64 with [clock, io, fs.write, fs.read, net.http] {{
    let t0 = clock_now_ms(c_clk)
    let printed = io_print(c_io, "axiom-v70-stdout")
    let stdin_len = match io_read_line(c_io) {{
        case Ok {{ val: line }} => if str_eq(line, "hello-stdin") then str_len(line) else 0
        case Err {{ err: e }} => 9000 + e
    }}
    let wrote = match fs_write_str(c_fw, "notes/demo.txt", "verified-payload") {{
        case Ok {{ val: n }} => n
        case Err {{ err: e }} => 8000 + e
    }}
    let read_ok = match fs_read_str(c_fr, "notes/demo.txt") {{
        case Ok {{ val: txt }} => if str_eq(txt, "verified-payload") then str_len(txt) else 0
        case Err {{ err: e }} => 7000 + e
    }}
    let get_ok = match http_get(c_http, "{ping_url}") {{
        case Ok {{ val: body }} => if str_eq(body, "pong-v70") then str_len(body) else 0
        case Err {{ err: e }} => 6000 + e
    }}
    let post_ok = match http_post(c_http, "{echo_url}", "echo-body-123") {{
        case Ok {{ val: body }} => if str_eq(body, "echo-body-123") then str_len(body) else 0
        case Err {{ err: e }} => 5000 + e
    }}
    t0 + printed + stdin_len + wrote + read_ok + get_ok + post_ok
}}

fn try_fs_escape(c_fr: Cap<"fs.read">) -> u64 with [fs.read] {{
    match fs_read_str(c_fr, "../outside_secret.txt") {{
        case Ok {{ val: s }} => 1000 + str_len(s)
        case Err {{ err: code }} => code
    }}
}}

fn try_http_blocked(c_http: Cap<"net.http">) -> u64 with [net.http] {{
    match http_get(c_http, "http://127.0.0.1:1/forbidden") {{
        case Ok {{ val: s }} => 1000 + str_len(s)
        case Err {{ err: code }} => code
    }}
}}
"#
    );

    let wire = parse_to_wire(&src);
    let backend = AxiomBackendCompiler::new();
    let art = backend
        .compile_module(&wire, TargetTriple::Wasm32Wasi)
        .expect("compile WASI 0.2 Wasm module");
    let wat = art.target_text.as_deref().expect("WAT text");
    for imp in [
        "clock_now_ms",
        "io_print",
        "io_read_line",
        "fs_read_str",
        "fs_write_str",
        "http_get",
        "http_post",
    ] {
        assert!(
            wat.contains(&format!("(import \"axiom_wasi\" \"{imp}\"")),
            "WAT must import axiom_wasi::{imp}"
        );
    }

    // 1. Authorized execution with full sandbox policy
    let mut policy = CapabilitySandboxPolicy::deny_all()
        .with_allow_dir(&jail_dir)
        .with_allow_host(&http_addr)
        .with_capability("clock")
        .with_capability("io")
        .with_capability("fs.write")
        .with_capability("fs.read")
        .with_capability("net.http");
    policy.deterministic_clock_start_ms = Some(1000);

    let cfg = SandboxConfig {
        default_fuel: 50_000_000,
        max_fuel: 50_000_000,
        ..Default::default()
    };
    let host = WitHost::new(cfg.clone())
        .with_capability_policy(policy.clone())
        .with_stdin_lines(["hello-stdin"]);
    let mut inst = host
        .instantiate(&art.target_bytes)
        .expect("instantiate WASI Wasm module");

    let (outs, _stats) = inst
        .invoke(
            "run_all_wasi",
            &[
                Val::I64(1),
                Val::I64(2),
                Val::I64(3),
                Val::I64(4),
                Val::I64(5),
            ],
            Some(50_000_000),
        )
        .expect("authorized WASI invocation must succeed");
    // Expected: t0(1000) + printed(16) + stdin_len(11) + wrote(16) + read_ok(16) + get_ok(8) + post_ok(13) = 1080
    assert_eq!(outs[0].i64(), Some(1080));
    assert_eq!(inst.wasi_host().captured_stdout(), &["axiom-v70-stdout"]);
    let written_on_disk =
        std::fs::read_to_string(jail_dir.join("notes").join("demo.txt")).expect("read jailed file");
    assert_eq!(written_on_disk, "verified-payload");

    // 2. Path traversal escape returns Err(2) (`PathEscape`)
    let (esc_outs, _) = inst
        .invoke("try_fs_escape", &[Val::I64(4)], Some(10_000_000))
        .expect("path traversal must return Result::Err(2)");
    assert_eq!(esc_outs[0].i64(), Some(2));

    // 3. Disallowed HTTP host returns Err(6) (`HostNotAllowed`)
    let (blk_outs, _) = inst
        .invoke("try_http_blocked", &[Val::I64(5)], Some(10_000_000))
        .expect("disallowed HTTP host must return Result::Err(6)");
    assert_eq!(blk_outs[0].i64(), Some(6));

    // 4. Fail-closed unauthorized capability trap under `deny_all()`
    let deny_host = WitHost::new(cfg).with_capability_policy(CapabilitySandboxPolicy::deny_all());
    let mut deny_inst = deny_host
        .instantiate(&art.target_bytes)
        .expect("instantiate under deny_all");
    let deny_err = deny_inst
        .invoke("try_fs_escape", &[Val::I64(4)], Some(10_000_000))
        .expect_err("deny_all MUST reject unauthorized fs.read call");
    assert!(
        matches!(deny_err, FfiError::MissingCapability { ref interface, .. } if interface == "fs.read"),
        "expected FfiError::MissingCapability(fs.read), got: {deny_err:?}"
    );
    let deny_http = deny_inst
        .invoke("try_http_blocked", &[Val::I64(5)], Some(10_000_000))
        .expect_err("deny_all MUST reject unauthorized net.http call");
    assert!(
        matches!(deny_http, FfiError::MissingCapability { ref interface, .. } if interface == "net.http"),
        "expected FfiError::MissingCapability(net.http), got: {deny_http:?}"
    );

    let _ = server_handle.join();
    let _ = std::fs::remove_dir_all(&jail_dir);
}

// ============================================================================
// 6. Native Safe-Rust `.dll` Codegen, ABI Headers & Live Execution Parity
// ============================================================================

#[test]
fn test_v70_native_cdylib_safe_rust_abi_and_live_execution() {
    let src = r#"
mod v70_native_e2e
type Option<T> = None | Some { val: T }
type Result<T, E> = Ok { val: T } | Err { err: E }

fn vec_and_str_compute(seed: u64) -> u64 with [pure] {
    let mut v: Vec<u64> = vec_new<u64>(2)
    let _p1 = vec_push(v, seed)
    let _p2 = vec_push(v, seed + 10)
    let _p3 = vec_push(v, seed + 20)
    let _s1 = vec_set(v, 1, seed + 100)
    let sl = vec_as_slice(v)
    let sl_len = slice_len(sl)
    let s = str_concat("v70_", str_from_u64(slice_get_u64(sl, 1)))
    let parsed = match str_parse_u64(str_slice(s, 4, str_len(s))) {
        case Ok { val: n } => n
        case Err { err: e } => e
    }
    let popped = match vec_pop(v) {
        case None => 0
        case Some { val: val } => val
    }
    sl_len + parsed + popped + vec_len(v)
}

fn native_wasi_probe(
    c_clk: Cap<"clock">,
    c_fw: Cap<"fs.write">,
    c_fr: Cap<"fs.read">
) -> u64 with [clock, fs.write, fs.read] {
    let t = clock_now_ms(c_clk)
    let w = match fs_write_str(c_fw, "native.txt", "safe-cdylib-ok") {
        case Ok { val: n } => n
        case Err { err: e } => ret 1000 + e
    }
    let r = match fs_read_str(c_fr, "native.txt") {
        case Ok { val: s } => str_len(s)
        case Err { err: e } => ret 2000 + e
    }
    t + w + r
}
"#;
    let wire = parse_to_wire(src);
    let rust_src = emit_rust_source(&wire, false).expect("emit_rust_source");
    let forbidden_kw = concat!("un", "safe");
    assert!(rust_src.starts_with("#![forbid(unsafe_code)]"));
    assert!(
        !rust_src.contains("no_mangle"),
        "generated Rust cdylib must use #[export_name], never no_mangle"
    );
    // Verify zero forbidden keyword occurrences outside `forbid(unsafe_code)`
    let stripped = rust_src.replace("forbid(unsafe_code)", "");
    assert!(
        !stripped.contains(forbidden_kw),
        "generated Native cdylib source must contain zero forbidden keyword occurrences"
    );

    // Verify all 26 V70_NATIVE_EXPORTS appear in generated Rust, C header, and Python ctypes wrapper
    let c_hdr = emit_c_header(&wire);
    let py_wrap = emit_python_ctypes_wrapper(&wire, "v70_native_e2e");
    assert_eq!(V70_NATIVE_EXPORTS.len(), 26);
    for &sym in V70_NATIVE_EXPORTS {
        assert!(
            rust_src.contains(&format!("fn {sym}(")),
            "generated Rust missing v7.0 export {sym}"
        );
        assert!(c_hdr.contains(sym), "C header missing v7.0 export {sym}");
        assert!(
            py_wrap.contains(sym),
            "Python ctypes wrapper missing v7.0 export {sym}"
        );
    }

    // Compile BOTH Wasm32Wasi and real NativeCdylib (.dll / .so)
    let backend = AxiomBackendCompiler::new();
    let wasm_art = backend
        .compile_module(&wire, TargetTriple::Wasm32Wasi)
        .expect("compile Wasm32Wasi");
    let native_art = backend
        .compile_module(&wire, TargetTriple::NativeCdylib)
        .expect("compile NativeCdylib");
    assert!(!native_art.target_bytes.is_empty());

    // Expected parity value for seed = 7:
    // v = [7, 107, 27], sl_len = 3, parsed = 107, popped = 27, vec_len = 2 -> 3 + 107 + 27 + 2 = 139
    let wire_val = eval_wire_u64(&wire, "vec_and_str_compute", &[RuntimeValue::U64(7)]);
    let wasm_val = run_wasm_u64(&wasm_art.target_bytes, "vec_and_str_compute", &[Val::I64(7)]);
    assert_eq!(wire_val, 139);
    assert_eq!(wasm_val, wire_val);

    // Live Native `.dll` execution via workspace Python `.venv` (verifying real ABI + zero-copy + WASI policy!)
    let tmp_dir = unique_temp_dir("native_dll_exec");
    let jail_dir = tmp_dir.join("jail");
    std::fs::create_dir_all(&jail_dir).expect("create native jail dir");
    let dll_ext = axiom_mlir::native_cdylib_extension();
    let dll_path = tmp_dir.join(format!("v70_native_e2e.{dll_ext}"));
    std::fs::write(&dll_path, &native_art.target_bytes).expect("write compiled cdylib");

    let venv_py = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("experiments")
        .join(".venv")
        .join("Scripts")
        .join("python.exe");
    let python_exe = if venv_py.exists() {
        venv_py
    } else {
        PathBuf::from("python")
    };

    let py_script = r#"
import ctypes, sys
dll_path, jail_dir = sys.argv[1], sys.argv[2]
lib = ctypes.CDLL(dll_path)

lib.axiom_v70_reset.argtypes = []
lib.axiom_v70_reset.restype = ctypes.c_uint64
lib.axiom_vec_alloc.argtypes = [ctypes.c_uint64]
lib.axiom_vec_alloc.restype = ctypes.c_uint64
lib.axiom_vec_push_u64.argtypes = [ctypes.c_uint64, ctypes.c_uint64]
lib.axiom_vec_push_u64.restype = ctypes.c_uint64
lib.axiom_vec_as_slice.argtypes = [ctypes.c_uint64]
lib.axiom_vec_as_slice.restype = ctypes.c_uint64
lib.axiom_slice_read_u64.argtypes = [ctypes.c_uint64, ctypes.c_uint64]
lib.axiom_slice_read_u64.restype = ctypes.c_uint64
lib.vec_and_str_compute.argtypes = [ctypes.c_uint64]
lib.vec_and_str_compute.restype = ctypes.c_uint64
lib.native_wasi_probe.argtypes = [ctypes.c_uint64, ctypes.c_uint64, ctypes.c_uint64]
lib.native_wasi_probe.restype = ctypes.c_uint64
lib.axiom_str_alloc_bytes4096.argtypes = [ctypes.POINTER(ctypes.c_uint8 * 4096), ctypes.c_uint64]
lib.axiom_str_alloc_bytes4096.restype = ctypes.c_uint64
lib.axiom_wasi_reset.argtypes = []
lib.axiom_wasi_reset.restype = ctypes.c_uint64
lib.axiom_wasi_grant_capability.argtypes = [ctypes.c_uint64]
lib.axiom_wasi_grant_capability.restype = ctypes.c_uint64
lib.axiom_wasi_allow_dir.argtypes = [ctypes.c_uint64]
lib.axiom_wasi_allow_dir.restype = ctypes.c_uint64
lib.axiom_wasi_set_clock_ms.argtypes = [ctypes.c_uint64]
lib.axiom_wasi_set_clock_ms.restype = ctypes.c_uint64
CLOCK_HOOK = ctypes.CFUNCTYPE(ctypes.c_uint64)
lib.axiom_wasi_register_clock_hook.argtypes = [ctypes.c_void_p]
lib.axiom_wasi_register_clock_hook.restype = ctypes.c_uint64

def stage_str(text: str) -> int:
    b = text.encode("utf-8")
    buf = (ctypes.c_uint8 * 4096)()
    for i, byte in enumerate(b):
        buf[i] = byte
    return lib.axiom_str_alloc_bytes4096(ctypes.byref(buf), len(b))

lib.axiom_v70_reset()
# 1. Pure compute parity with Wasm & WireInterpreter
res_compute = lib.vec_and_str_compute(7)
assert res_compute == 139, f"expected 139, got {res_compute}"

# 2. Zero-copy vec_as_slice -> axiom_slice_read_u64 parity
vh = lib.axiom_vec_alloc(4)
lib.axiom_vec_push_u64(vh, 111)
lib.axiom_vec_push_u64(vh, 222)
sh = lib.axiom_vec_as_slice(vh)
assert (sh & 0xFFFFFFFF) == 2
assert lib.axiom_slice_read_u64(sh, 0) == 111
assert lib.axiom_slice_read_u64(sh, 1) == 222

# 3. Default-deny WASI rejects fs_write_str with Err(1) -> 1001
lib.axiom_wasi_reset()
denied = lib.native_wasi_probe(1, 2, 3)
assert denied == 1001, f"expected default-deny 1001, got {denied}"

# 4. Authorized jailed FS + custom C clock callback hook (returns 5000)
lib.axiom_wasi_grant_capability(stage_str("clock"))
lib.axiom_wasi_grant_capability(stage_str("fs.write"))
lib.axiom_wasi_grant_capability(stage_str("fs.read"))
lib.axiom_wasi_allow_dir(stage_str(jail_dir))
@CLOCK_HOOK
def custom_clock():
    return 5000
lib.axiom_wasi_register_clock_hook(ctypes.cast(custom_clock, ctypes.c_void_p))
authorized = lib.native_wasi_probe(1, 2, 3)
# Expected: clock(5000) + wrote(14) + read(14) = 5028
assert authorized == 5028, f"expected 5028, got {authorized}"
print("NATIVE_V70_OK")
"#;

    let out = Command::new(&python_exe)
        .args(["-c", py_script, dll_path.to_str().unwrap(), jail_dir.to_str().unwrap()])
        .output()
        .expect("spawn python ctypes native cdylib verifier");
    assert!(
        out.status.success(),
        "Native cdylib ctypes live execution failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("NATIVE_V70_OK"));
    let disk_txt =
        std::fs::read_to_string(jail_dir.join("native.txt")).expect("read native jailed file");
    assert_eq!(disk_txt, "safe-cdylib-ok");

    let _ = std::fs::remove_dir_all(&tmp_dir);
}

#[test]
fn test_v70_native_wasi_security_parity_url_injection_nested_dir_and_exact_caps() {
    // Real loopback HTTP server verifying:
    // 1. POST /redir -> 303 See Other /after-redir -> must arrive as GET with empty body!
    // 2. URL space injection must NEVER connect to the listener (returns Err(9) pre-connect).
    let listener = TcpListener::bind("127.0.0.1:0").expect("bind loopback redirect server");
    let http_addr = listener.local_addr().expect("local_addr").to_string();
    let redir_url = format!("http://{http_addr}/redir");
    let injected_url = format!("http://{http_addr}/ok HTTP/1.1");

    let srv = thread::spawn(move || {
        // Expect exactly 2 connections from the POST->303->GET redirect test (0 from injected URL!).
        for step in 0..2 {
            let Ok((mut stream, _)) = listener.accept() else {
                break;
            };
            let _ = stream.set_read_timeout(Some(std::time::Duration::from_secs(5)));
            let mut buf = [0u8; 4096];
            let n = stream.read(&mut buf).unwrap_or(0);
            let req = String::from_utf8_lossy(&buf[..n]).to_string();
            let first_line = req.lines().next().unwrap_or("").to_string();
            if step == 0 {
                assert!(
                    first_line.starts_with("POST /redir "),
                    "expected initial POST /redir, got: {first_line}"
                );
                let resp = "HTTP/1.1 303 See Other\r\nLocation: /after-redir\r\nContent-Length: 0\r\nConnection: close\r\n\r\n";
                let _ = stream.write_all(resp.as_bytes());
            } else {
                assert!(
                    first_line.starts_with("GET /after-redir "),
                    "303 redirect from POST must downgrade to GET /after-redir, got: {first_line}"
                );
                let resp = "HTTP/1.1 200 OK\r\nContent-Length: 10\r\nConnection: close\r\n\r\nget-ok-303";
                let _ = stream.write_all(resp.as_bytes());
            }
            let _ = stream.flush();
        }
    });

    let src = format!(
        r#"
mod v70_native_wasi_sec
type Result<T, E> = Ok {{ val: T }} | Err {{ err: E }}

fn write_nested(c_fw: Cap<"fs.write">, c_fr: Cap<"fs.read">) -> u64 with [fs.write, fs.read] {{
    let w = match fs_write_str(c_fw, "sub/deep/nested.txt", "hello") {{
        case Ok {{ val: n }} => n
        case Err {{ err: e }} => ret 1000 + e
    }}
    let r = match fs_read_str(c_fr, "sub/deep/nested.txt") {{
        case Ok {{ val: s }} => if str_eq(s, "hello") then str_len(s) else 0
        case Err {{ err: e }} => ret 2000 + e
    }}
    w * 100 + r
}}

fn probe_url_injection(c_http: Cap<"net.http">) -> u64 with [net.http] {{
    match http_get(c_http, "{injected_url}") {{
        case Ok {{ val: s }} => 1000 + str_len(s)
        case Err {{ err: code }} => code
    }}
}}

fn probe_post_303_redirect(c_http: Cap<"net.http">) -> u64 with [net.http] {{
    match http_post(c_http, "{redir_url}", "secret-post-body") {{
        case Ok {{ val: s }} => if str_eq(s, "get-ok-303") then str_len(s) else 0
        case Err {{ err: code }} => 9000 + code
    }}
}}
"#
    );

    let wire = parse_to_wire(&src);
    let backend = AxiomBackendCompiler::new();
    let native_art = backend
        .compile_module(&wire, TargetTriple::NativeCdylib)
        .expect("compile security parity NativeCdylib");

    let tmp_dir = unique_temp_dir("native_wasi_sec");
    let jail_dir = tmp_dir.join("jail");
    std::fs::create_dir_all(&jail_dir).expect("create jail dir");
    let dll_ext = axiom_mlir::native_cdylib_extension();
    let dll_path = tmp_dir.join(format!("v70_native_wasi_sec.{dll_ext}"));
    std::fs::write(&dll_path, &native_art.target_bytes).expect("write cdylib");

    let venv_py = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("experiments")
        .join(".venv")
        .join("Scripts")
        .join("python.exe");
    let python_exe = if venv_py.exists() {
        venv_py
    } else {
        PathBuf::from("python")
    };

    let py_script = r#"
import ctypes, sys
dll_path, jail_dir, http_addr = sys.argv[1], sys.argv[2], sys.argv[3]
lib = ctypes.CDLL(dll_path)

for name in ("axiom_v70_reset", "axiom_wasi_reset"):
    fn = getattr(lib, name)
    fn.argtypes = []
    fn.restype = ctypes.c_uint64
for name in ("axiom_wasi_grant_capability", "axiom_wasi_allow_dir", "axiom_wasi_allow_host", "probe_url_injection", "probe_post_303_redirect"):
    fn = getattr(lib, name)
    fn.argtypes = [ctypes.c_uint64]
    fn.restype = ctypes.c_uint64
lib.write_nested.argtypes = [ctypes.c_uint64, ctypes.c_uint64]
lib.write_nested.restype = ctypes.c_uint64
lib.axiom_str_alloc_bytes4096.argtypes = [ctypes.POINTER(ctypes.c_uint8 * 4096), ctypes.c_uint64]
lib.axiom_str_alloc_bytes4096.restype = ctypes.c_uint64

def stage_str(text: str) -> int:
    b = text.encode("utf-8")
    buf = (ctypes.c_uint8 * 4096)()
    for i, byte in enumerate(b):
        buf[i] = byte
    return lib.axiom_str_alloc_bytes4096(ctypes.byref(buf), len(b))

lib.axiom_v70_reset()
lib.axiom_wasi_reset()
lib.axiom_wasi_allow_dir(stage_str(jail_dir))

# 1. Wildcard/prefix caps ("fs", "all") MUST NOT grant "fs.write" or "fs.read"
lib.axiom_wasi_grant_capability(stage_str("fs"))
lib.axiom_wasi_grant_capability(stage_str("all"))
assert lib.write_nested(1, 2) == 1001, "wildcard 'fs'/'all' must be rejected with Err(1)"

# 2. Wildcard/malformed hosts MUST be rejected by axiom_wasi_allow_host (returns 0)
assert lib.axiom_wasi_allow_host(stage_str("*.example.com")) == 0
assert lib.axiom_wasi_allow_host(stage_str("http://127.0.0.1:80")) == 0
assert lib.axiom_wasi_allow_host(stage_str("127.0.0.1:80 extra")) == 0

# 3. Exact capabilities + nested jailed subdir creation ("sub/deep/nested.txt") succeeds (5*100 + 5 = 505)
lib.axiom_wasi_grant_capability(stage_str("fs.write"))
lib.axiom_wasi_grant_capability(stage_str("fs.read"))
assert lib.write_nested(1, 2) == 505, "nested jailed subdir write/read must return 505"

# 4. HTTP URL space injection MUST return Err(9) before connecting
lib.axiom_wasi_grant_capability(stage_str("net.http"))
assert lib.axiom_wasi_allow_host(stage_str(http_addr)) == 1
assert lib.probe_url_injection(3) == 9, "URL space injection must return Err(9) pre-connect"

# 5. POST -> 303 redirect MUST downgrade to GET and return len("get-ok-303") == 10
assert lib.probe_post_303_redirect(3) == 10, "POST 303 redirect must return 10"
print("NATIVE_WASI_SEC_OK")
"#;

    let out = Command::new(&python_exe)
        .args([
            "-c",
            py_script,
            dll_path.to_str().unwrap(),
            jail_dir.to_str().unwrap(),
            &http_addr,
        ])
        .output()
        .expect("spawn python native security verifier");
    assert!(
        out.status.success(),
        "Native WASI security parity test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(String::from_utf8_lossy(&out.stdout).contains("NATIVE_WASI_SEC_OK"));
    let disk_txt = std::fs::read_to_string(jail_dir.join("sub").join("deep").join("nested.txt"))
        .expect("read nested jailed file");
    assert_eq!(disk_txt, "hello");

    srv.join().expect("loopback HTTP server assertions must pass");
    let _ = std::fs::remove_dir_all(&tmp_dir);
}
