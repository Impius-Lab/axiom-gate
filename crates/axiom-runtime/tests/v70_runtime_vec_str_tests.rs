#![forbid(unsafe_code)]

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::monomorphize::monomorphize_surface_module;
use axiom_codec::parser::parse_surface;
use axiom_perceus::run_memory_passes;
use axiom_runtime::{
    validate_utf8_rfc3629, EvalError, FbipHeap, HeapError, RuntimeValue, WasiRuntimeHooks,
    WireInterpreter,
};

fn compile_for_runtime(src: &str) -> axiom_codec::wire::ast::WireModule {
    let parsed = parse_surface(src).expect("surface module must parse");
    let mono = monomorphize_surface_module(&parsed).expect("surface module must monomorphize");
    let mut wire = surface_to_wire(&mono).expect("surface_to_wire must succeed");
    run_memory_passes(&mut wire).expect("Perceus memory passes must succeed");
    wire
}

#[test]
fn test_v70_vec_handle_generation_safety_fbip_reuse_growth_and_cow() {
    let mut heap = FbipHeap::new().with_collection_limits(32, 64);

    // 1. Allocate Vec with capacity 8 -> 1 allocation
    let v = heap.alloc_vec("u64", 8).expect("alloc_vec(8) must succeed");
    assert_eq!(heap.vec_rc(v).unwrap(), 1);
    assert_eq!(heap.vec_len(v).unwrap(), 0);
    assert_eq!(heap.vec_cap(v).unwrap(), 8);
    assert_eq!(heap.telemetry().heap_allocations, 1);

    // 2. Push 8 items within capacity -> 0 extra heap allocations (100% FBIP in-place reuse!)
    for i in 0..8u64 {
        let len = heap.try_vec_push(v, RuntimeValue::U64(i * 10)).unwrap();
        assert_eq!(len, (i + 1) as usize);
    }
    assert_eq!(
        heap.telemetry().heap_allocations,
        1,
        "RC == 1 push within capacity must incur 0 extra allocations"
    );
    assert_eq!(heap.telemetry().in_place_reuses, 8);
    assert_eq!(heap.try_vec_get(v, 7).unwrap(), RuntimeValue::U64(70));
    assert!(matches!(
        heap.try_vec_get(v, 8),
        Err(HeapError::IndexOutOfBounds { .. })
    ));

    // 3. Push 9th item -> geometric 2x growth to cap 16 (+1 alloc), then 7 more in-place (0 allocs)
    assert_eq!(heap.try_vec_push(v, RuntimeValue::U64(80)).unwrap(), 9);
    assert_eq!(heap.vec_cap(v).unwrap(), 16);
    assert_eq!(heap.telemetry().heap_allocations, 2);
    for i in 9..16u64 {
        heap.try_vec_push(v, RuntimeValue::U64(i * 10)).unwrap();
    }
    assert_eq!(heap.telemetry().heap_allocations, 2);
    assert_eq!(heap.telemetry().in_place_reuses, 15);

    // 4. In-place vec_set & vec_clear retain capacity with 0 extra allocations
    assert_eq!(heap.try_vec_set(v, 0, RuntimeValue::U64(999)).unwrap(), 16);
    assert_eq!(heap.try_vec_get(v, 0).unwrap(), RuntimeValue::U64(999));
    assert_eq!(heap.try_vec_clear(v).unwrap(), 0);
    assert_eq!(heap.vec_len(v).unwrap(), 0);
    assert_eq!(heap.vec_cap(v).unwrap(), 16);
    assert_eq!(heap.telemetry().heap_allocations, 2);

    // 5. Capacity bound enforcement (max_vec_capacity = 32)
    assert_eq!(heap.try_vec_reserve(v, 32).unwrap(), 32);
    assert!(matches!(
        heap.try_vec_reserve(v, 33),
        Err(HeapError::CapacityExceeded { .. })
    ));

    // 6. Shared mutation rejected by try_vec_push; COW handled by try_vec_push_cow
    heap.try_vec_push(v, RuntimeValue::U64(1)).unwrap();
    heap.try_dup_vec(v).unwrap();
    assert_eq!(heap.vec_rc(v).unwrap(), 2);
    assert!(matches!(
        heap.try_vec_push(v, RuntimeValue::U64(2)),
        Err(HeapError::SharedMutation { rc: 2, .. })
    ));
    let (v_cow, cow_len) = heap.try_vec_push_cow(v, RuntimeValue::U64(2)).unwrap();
    assert_ne!(v_cow, v);
    assert_eq!(cow_len, 2);
    assert_eq!(heap.vec_rc(v).unwrap(), 1);
    assert_eq!(heap.vec_len(v).unwrap(), 1); // original untouched!

    // 7. Generation-checked stale handle trap across drop + slot reuse
    heap.try_drop_vec(v_cow).unwrap();
    heap.try_drop_vec(v).unwrap();
    assert_eq!(heap.vec_len(v), Err(HeapError::StaleVecHandle(v)));
    let v_recycled = heap.alloc_vec("u64", 4).unwrap();
    assert_eq!(v_recycled.index, v.index, "Free list reuses freed slot index");
    assert_ne!(
        v_recycled.generation, v.generation,
        "Recycled slot must bump generation"
    );
    assert_eq!(
        heap.vec_len(v),
        Err(HeapError::StaleVecHandle(v)),
        "Old VecHandle must fail closed even after slot index reuse"
    );

    heap.try_drop_vec(v_recycled).unwrap();
    heap.assert_no_leaks().expect("heap must be 100% leak-free");
}

#[test]
fn test_v70_str_rfc3629_utf8_boundaries_fbip_concat_and_stale_handles() {
    // 1. Strict RFC-3629 UTF-8 validation
    assert_eq!(validate_utf8_rfc3629(b""), Ok(""));
    assert_eq!(validate_utf8_rfc3629("a€🚀ش".as_bytes()), Ok("a€🚀ش"));
    // Overlong encoding of '/' (0xC0 0xAF) at offset 2
    assert_eq!(validate_utf8_rfc3629(&[b'o', b'k', 0xC0, 0xAF]), Err(2));
    // UTF-16 surrogate U+D800 (0xED 0xA0 0x80) at offset 0
    assert_eq!(validate_utf8_rfc3629(&[0xED, 0xA0, 0x80]), Err(0));
    // Above U+10FFFF (0xF4 0x90 0x80 0x80) at offset 1
    assert_eq!(validate_utf8_rfc3629(&[b'x', 0xF4, 0x90, 0x80, 0x80]), Err(1));
    // Truncated 3-byte Euro sign at offset 1
    assert_eq!(validate_utf8_rfc3629(&[b'z', 0xE2, 0x82]), Err(1));

    let mut heap = FbipHeap::new();

    // 2. Invalid UTF-8 allocates 0 Str handles and returns exact byte offset
    let allocs_before = heap.telemetry().heap_allocations;
    assert_eq!(
        heap.try_alloc_str_from_utf8(&[b'a', b'b', 0xED, 0xA0, 0x80])
            .unwrap(),
        Err(2)
    );
    assert_eq!(heap.telemetry().heap_allocations, allocs_before);

    // 3. Valid multibyte Str + char-boundary str_slice checks
    let multi = heap
        .try_alloc_str_from_utf8("a€🚀b".as_bytes())
        .unwrap()
        .expect("valid UTF-8 must succeed");
    assert_eq!(heap.str_len(multi).unwrap(), 9); // 1 + 3 + 4 + 1
    let euro = heap.try_str_slice(multi, 1, 4).unwrap();
    assert_eq!(heap.try_str_as_str(euro).unwrap(), "€");
    let rocket = heap.try_str_slice(multi, 4, 8).unwrap();
    assert_eq!(heap.try_str_as_str(rocket).unwrap(), "🚀");
    // Mid-codepoint boundaries rejected!
    assert!(matches!(
        heap.try_str_slice(multi, 2, 4),
        Err(HeapError::InvalidUtf8Boundary { index: 2, len: 9 })
    ));
    assert!(matches!(
        heap.try_str_slice(multi, 1, 6),
        Err(HeapError::InvalidUtf8Boundary { index: 6, len: 9 })
    ));

    // 4. FBIP in-place str_concat (RC == 1 with headroom -> 0 extra allocs)
    let a = heap.alloc_str_with_capacity("hello", 16).unwrap();
    let b = heap.alloc_str(" world").unwrap();
    let allocs_pre_concat = heap.telemetry().heap_allocations;
    let reuses_pre = heap.telemetry().in_place_reuses;
    let c = heap.try_str_concat(a, b).unwrap();
    assert_eq!(c, a, "RC == 1 str_concat must reuse LHS handle in place");
    assert_eq!(
        heap.telemetry().heap_allocations,
        allocs_pre_concat,
        "RC == 1 str_concat within capacity must incur 0 extra allocations"
    );
    assert_eq!(heap.telemetry().in_place_reuses, reuses_pre + 1);
    assert_eq!(heap.try_str_as_str(c).unwrap(), "hello world");

    // 5. COW fallback on shared Str (RC == 2) leaves original untouched
    heap.try_dup_str(c).unwrap();
    assert_eq!(heap.str_rc(c).unwrap(), 2);
    let d = heap.try_str_concat(c, b).unwrap();
    assert_ne!(d, c, "Shared Str must take COW path");
    assert_eq!(heap.str_rc(c).unwrap(), 1);
    assert_eq!(heap.try_str_as_str(c).unwrap(), "hello world");
    assert_eq!(heap.try_str_as_str(d).unwrap(), "hello world world");

    // 6. Strict u64 parsing & formatting
    let s_max = heap.alloc_str_from_u64(u64::MAX).unwrap();
    assert_eq!(heap.try_str_parse_u64(s_max).unwrap(), Ok(u64::MAX));
    let s_ovf = heap.alloc_str("18446744073709551616").unwrap();
    assert_eq!(heap.try_str_parse_u64(s_ovf).unwrap(), Err(3));
    let s_empty = heap.alloc_str("").unwrap();
    assert_eq!(heap.try_str_parse_u64(s_empty).unwrap(), Err(1));
    let s_bad = heap.alloc_str("12x4").unwrap();
    assert_eq!(heap.try_str_parse_u64(s_bad).unwrap(), Err(2));

    // 7. Generation-checked stale StrHandle trap after drop + slot reuse
    heap.try_drop_str(s_bad).unwrap();
    let s_new = heap.alloc_str("fresh").unwrap();
    assert_eq!(s_new.index, s_bad.index);
    assert_ne!(s_new.generation, s_bad.generation);
    assert_eq!(heap.str_len(s_bad), Err(HeapError::StaleStrHandle(s_bad)));

    for h in [multi, euro, rocket, b, c, d, s_max, s_ovf, s_empty, s_new] {
        heap.try_drop_str(h).unwrap();
    }
    heap.assert_no_leaks().expect("heap must be 100% leak-free");
}

#[test]
fn test_v70_cross_container_deep_drop_zero_leaks() {
    let mut heap = FbipHeap::new();
    let outer = heap.alloc_vec("Str", 2_048).unwrap();
    for i in 0..2_048u64 {
        let s = heap.alloc_str_from_u64(i).unwrap();
        let cell = heap.alloc_ctor("Wrap", vec![RuntimeValue::StrHandle(s)]);
        heap.try_vec_push(outer, RuntimeValue::HeapPtr(cell)).unwrap();
    }
    // Overwriting an element via vec_set must drop the old element's subtree cleanly
    let replacement = heap.alloc_str("replaced").unwrap();
    let rep_cell = heap.alloc_ctor("Wrap", vec![RuntimeValue::StrHandle(replacement)]);
    heap.try_vec_set(outer, 0, RuntimeValue::HeapPtr(rep_cell))
        .unwrap();

    // Dropping outer Vec iteratively reclaims all 2,048 cells + 2,048 Strs
    heap.try_drop_vec(outer).unwrap();
    heap.assert_no_leaks()
        .expect("Iterative cross-container drop must leave 0 leaks");
}

#[test]
fn test_v70_end_to_end_surface_perceus_interpreter_vec_and_str() {
    let src = r#"
mod v70_e2e_runtime
type Option<T> = None | Some { val: T }
type Result<T, E> = Ok { val: T } | Err { err: E }

fn run_vec_suite() -> u64 with [pure] {
    let mut v: Vec<u64> = vec_new<u64>(4)
    let _p1 = vec_push(v, 10)
    let _p2 = vec_push(v, 20)
    let _p3 = vec_push(v, 30)
    let _set = vec_set(v, 1, 25)
    let s = vec_as_slice(v)
    let sl = slice_len(s)
    let s1 = slice_get_u64(s, 1)
    let popped = match vec_pop(v) {
        case None => 0
        case Some { val: x } => x
    }
    let cap_before = vec_cap(v)
    let cap_after = vec_reserve(v, 10)
    let g0 = vec_get(v, 0)
    let _clr = vec_clear(v)
    let final_len = vec_len(v)
    sl + s1 + popped + cap_before + cap_after + g0 + final_len
}

fn run_str_suite() -> u64 with [pure] {
    let mut bytes: Vec<u8> = vec_new<u8>(8)
    let _b0 = vec_push(bytes, 104)
    let _b1 = vec_push(bytes, 105)
    let _b2 = vec_push(bytes, 58)
    let raw = vec_as_slice(bytes)
    let prefix = match str_from_utf8(raw) {
        case Ok { val: s } => s
        case Err { err: _e } => str_from_u64(0)
    }
    let num = str_from_u64(42)
    let combined = str_concat(prefix, num)
    let sw = str_starts_with(combined, num)
    let eq_num = str_eq(num, str_slice(combined, 3, 5))
    let b0 = str_byte_at(combined, 0)
    let found = match str_find(combined, num) {
        case None => 999
        case Some { val: idx } => idx
    }
    let parsed = match str_parse_u64(num) {
        case Ok { val: n } => n
        case Err { err: _c } => 0
    }
    let total = str_len(combined) + b0 + found + parsed
    if !sw && eq_num then total else 0
}
"#;
    let wire = compile_for_runtime(src);
    let mut interp = WireInterpreter::new(&wire);

    let (vec_res, vec_tel) = interp
        .eval_func_with_telemetry("run_vec_suite", vec![])
        .expect("run_vec_suite must evaluate cleanly");
    // sl=3, s1=25, popped=30, cap_before=4, cap_after=16, g0=10, final_len=0 -> 88
    assert_eq!(vec_res, RuntimeValue::U64(88));
    assert!(vec_tel.in_place_reuses >= 5, "Expected FBIP in-place Vec ops");
    interp
        .heap
        .assert_no_leaks()
        .expect("run_vec_suite must leak 0 heap handles");

    let (str_res, _str_tel) = interp
        .eval_func_with_telemetry("run_str_suite", vec![])
        .expect("run_str_suite must evaluate cleanly");
    // combined="hi:42" (len 5), b0='h'(104), found=3, parsed=42 -> 154
    assert_eq!(str_res, RuntimeValue::U64(154));
    interp
        .heap
        .assert_no_leaks()
        .expect("run_str_suite must leak 0 heap handles");
}

#[test]
fn test_v70_end_to_end_wasi_02_capabilities_and_fail_closed_denial() {
    let src = r#"
mod v70_wasi_e2e
type Result<T, E> = Ok { val: T } | Err { err: E }

fn pipeline(
    c_read: Cap<"fs.read">,
    c_write: Cap<"fs.write">,
    c_http: Cap<"net.http">,
    c_io: Cap<"io">,
    c_clk: Cap<"clock">
) -> u64 with [fs.read, fs.write, net.http, io, clock] {
    let t0 = clock_now_ms(c_clk)
    let line = match io_read_line(c_io) {
        case Ok { val: s } => s
        case Err { err: _e } => str_from_u64(0)
    }
    let written = match fs_write_str(c_write, "/data/in.txt", line) {
        case Ok { val: n } => n
        case Err { err: _e } => 0
    }
    let read_back = match fs_read_str(c_read, "/data/in.txt") {
        case Ok { val: s } => s
        case Err { err: _e } => str_from_u64(0)
    }
    let g = match http_get(c_http, "https://api.local/ping") {
        case Ok { val: s } => s
        case Err { err: _e } => str_from_u64(0)
    }
    let p = match http_post(c_http, "https://api.local/echo", read_back) {
        case Ok { val: s } => s
        case Err { err: _e } => str_from_u64(0)
    }
    let printed = io_print(c_io, p)
    t0 + written + str_len(g) + printed
}
"#;
    let wire = compile_for_runtime(src);
    let mut hooks = WasiRuntimeHooks {
        clock_ms: 1_700_000_000,
        ..Default::default()
    };
    hooks.stdin_lines.push_back("hello-wasi".to_string());
    hooks
        .http_get_routes
        .insert("https://api.local/ping".into(), "pong".into());
    hooks
        .http_post_routes
        .insert("https://api.local/echo".into(), "ok:200".into());

    let mut interp = WireInterpreter::new(&wire).with_wasi_hooks(hooks);
    let res = interp
        .eval_func(
            "pipeline",
            vec![
                RuntimeValue::CapToken("fs.read".into()),
                RuntimeValue::CapToken("fs.write".into()),
                RuntimeValue::CapToken("net.http".into()),
                RuntimeValue::CapToken("io".into()),
                RuntimeValue::CapToken("clock".into()),
            ],
        )
        .expect("Authorized WASI 0.2 pipeline must succeed");

    // t0=1_700_000_000 + written=10 ("hello-wasi") + len("pong")=4 + printed=6 ("ok:200")
    assert_eq!(res, RuntimeValue::U64(1_700_000_020));
    assert_eq!(interp.wasi.fs_files.get("/data/in.txt").map(String::as_str), Some("hello-wasi"));
    assert_eq!(interp.wasi.stdout_log, vec!["ok:200".to_string()]);
    assert_eq!(
        interp.wasi.http_post_log,
        vec![("https://api.local/echo".to_string(), "hello-wasi".to_string())]
    );
    interp
        .heap
        .assert_no_leaks()
        .expect("WASI pipeline must leave 0 leaked handles");

    // Fail-closed capability denial: passing Cap<"io"> where Cap<"clock"> is required MUST trap!
    let denied = interp
        .eval_func(
            "pipeline",
            vec![
                RuntimeValue::CapToken("fs.read".into()),
                RuntimeValue::CapToken("fs.write".into()),
                RuntimeValue::CapToken("net.http".into()),
                RuntimeValue::CapToken("io".into()),
                RuntimeValue::CapToken("io".into()), // forged / wrong capability!
            ],
        )
        .expect_err("Forged capability token must be denied fail-closed");
    assert!(matches!(
        denied,
        EvalError::CapabilityDenied {
            ref intrinsic,
            ref required,
            ref found,
        } if intrinsic == "clock_now_ms" && required == "clock" && found == "io"
    ));
}

#[test]
fn test_v70_end_to_end_str_concat_cow_and_vec_of_str_heap_elements_zero_leaks() {
    let src = r#"
mod v70_cow_and_nested_vec
fn str_cow_and_vec_str() -> u64 with [pure] {
    let s1 = str_from_u64(123)
    let s2 = str_from_u64(4567)
    let s3 = str_concat(s1, s2)
    let mut vs: Vec<Str> = vec_new<Str>(4)
    let _p1 = vec_push(vs, s1)
    let _p2 = vec_push(vs, s3)
    let borrowed_copy = vec_get(vs, 0)
    let direct_len = str_len(vec_get(vs, 1))
    str_len(borrowed_copy) + direct_len
}
"#;
    let wire = compile_for_runtime(src);
    let mut interp = WireInterpreter::new(&wire);
    let res = interp
        .eval_func("str_cow_and_vec_str", vec![])
        .expect("str_concat COW + Vec<Str> heap element projection must succeed");
    // s1="123" (len 3), s3="1234567" (len 7) -> 10
    assert_eq!(res, RuntimeValue::U64(10));
    interp
        .heap
        .assert_no_leaks()
        .expect("COW str_concat and Vec<Str> projection must leave 0 leaks and 0 double-frees");
}
