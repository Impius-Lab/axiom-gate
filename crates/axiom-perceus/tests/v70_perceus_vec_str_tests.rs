#![forbid(unsafe_code)]

use axiom_codec::isomorphism::surface_to_wire;
use axiom_codec::monomorphize::monomorphize_surface_module;
use axiom_codec::parser::parse_surface;
use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_perceus::{
    check_mvs_exclusivity, check_region_escape, infer_borrow_parameters, run_memory_passes,
    LayoutTable, MemoryError, E0401_REGION_ESCAPE, E0402_EXCLUSIVITY_VIOLATION,
    E0403_IMMUTABLE_MUTATION, E0404_BORROW_VIOLATION,
};

fn parse_mono_wire(src: &str) -> WireModule {
    let parsed = parse_surface(src).expect("surface module must parse");
    let mono = monomorphize_surface_module(&parsed).expect("surface module must monomorphize");
    surface_to_wire(&mono).expect("surface_to_wire must succeed")
}

fn make_wire_module(decls: Vec<WireDecl>) -> WireModule {
    WireModule {
        hash: [0u8; 32],
        decls,
    }
}

#[test]
fn test_v70_region_escape_rejects_vec_str_and_slice_view_escapes_e0401() {
    // 1. Vec<u64> @ r escaping region scope via tail return
    let m_vec_escape = make_wire_module(vec![WireDecl::Func(WireFunc::new(
        "leak_vec",
        vec![],
        "Vec<u64>",
        vec!["alloc".into()],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::RegionAlloc(
                "r".into(),
                "Vec<u64>".into(),
                vec![WireExpr::ConstU64(4)],
            )),
        ),
    ))]);
    let err = check_region_escape(&m_vec_escape).expect_err("Vec<u64> @ r tail return must fail");
    assert_eq!(err.error_code(), E0401_REGION_ESCAPE);

    // 2. Str @ r escaping region scope via early Ret
    let m_str_escape = make_wire_module(vec![WireDecl::Func(WireFunc::new(
        "leak_str",
        vec![],
        "Str",
        vec!["alloc".into()],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Ret(Box::new(WireExpr::RegionAlloc(
                "r".into(),
                "Str".into(),
                vec![],
            )))),
        ),
    ))]);
    let err = check_region_escape(&m_str_escape).expect_err("Str @ r Ret escape must fail");
    assert_eq!(err.error_code(), E0401_REGION_ESCAPE);

    // 3. Storing region-allocated element into heap Vec via vec_push -> E0401
    let m_vec_store = make_wire_module(vec![
        WireDecl::TypeDef {
            name: "Node".into(),
            fields: vec![("id".into(), "u64".into())],
        },
        WireDecl::Func(WireFunc::new(
            "store_reg_in_heap_vec",
            vec!["mut Vec<Node>".into()],
            "u64",
            vec!["alloc".into()],
            WireExpr::RegionScope(
                "r".into(),
                Box::new(WireExpr::Let(
                    Box::new(WireExpr::RegionAlloc(
                        "r".into(),
                        "Node".into(),
                        vec![WireExpr::ConstU64(7)],
                    )),
                    Box::new(WireExpr::Call(
                        "vec_push".into(),
                        vec![WireExpr::Var(1), WireExpr::Var(0)],
                    )),
                )),
            ),
        )),
    ]);
    let err = check_region_escape(&m_vec_store)
        .expect_err("Storing region Node into heap Vec via vec_push must fail E0401");
    assert_eq!(err.error_code(), E0401_REGION_ESCAPE);

    // 4. Returning vec_as_slice(reg_vec) out of region scope -> E0401
    let m_slice_escape = make_wire_module(vec![WireDecl::Func(WireFunc::new(
        "leak_vec_slice",
        vec![],
        "&[u64]",
        vec!["alloc".into()],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::RegionAlloc(
                    "r".into(),
                    "Vec<u64>".into(),
                    vec![WireExpr::ConstU64(4)],
                )),
                Box::new(WireExpr::Call(
                    "vec_as_slice".into(),
                    vec![WireExpr::Var(0)],
                )),
            )),
        ),
    ))]);
    let err = check_region_escape(&m_slice_escape)
        .expect_err("vec_as_slice of region Vec escaping scope must fail E0401");
    assert_eq!(err.error_code(), E0401_REGION_ESCAPE);

    // 5. No field-name heuristics: fields named `val: Str` and `len: Vec<u64>` are NON-SCALAR -> E0401
    let m_field_escape = make_wire_module(vec![
        WireDecl::TypeDef {
            name: "Holder".into(),
            fields: vec![
                ("val".into(), "Str".into()),
                ("len".into(), "Vec<u64>".into()),
            ],
        },
        WireDecl::Func(WireFunc::new(
            "leak_str_named_val",
            vec![],
            "Str",
            vec!["alloc".into()],
            WireExpr::RegionScope(
                "r".into(),
                Box::new(WireExpr::Let(
                    Box::new(WireExpr::RegionAlloc(
                        "r".into(),
                        "Holder".into(),
                        vec![],
                    )),
                    Box::new(WireExpr::FieldAccess(
                        Box::new(WireExpr::Var(0)),
                        "val".into(),
                    )),
                )),
            ),
        )),
    ]);
    let err = check_region_escape(&m_field_escape)
        .expect_err("Non-scalar Str field named 'val' must not get Scalar Immunity");
    assert_eq!(err.error_code(), E0401_REGION_ESCAPE);
}

#[test]
fn test_v70_region_scalar_immunity_for_vec_len_and_str_len() {
    // Extracting scalar `vec_len` / `str_len` from region-scoped collections MUST PASS
    let m = make_wire_module(vec![WireDecl::Func(WireFunc::new(
        "measure_in_region",
        vec![],
        "u64",
        vec!["alloc".into()],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::RegionAlloc(
                    "r".into(),
                    "Vec<u64>".into(),
                    vec![WireExpr::ConstU64(4)],
                )),
                Box::new(WireExpr::Let(
                    Box::new(WireExpr::RegionAlloc("r".into(), "Str".into(), vec![])),
                    Box::new(WireExpr::Add(
                        Box::new(WireExpr::Call(
                            "vec_len".into(),
                            vec![WireExpr::Var(1)],
                        )),
                        Box::new(WireExpr::Call(
                            "str_len".into(),
                            vec![WireExpr::Var(0)],
                        )),
                    )),
                )),
            )),
        ),
    ))]);
    let summary = check_region_escape(&m).expect("Scalar vec_len/str_len inside reg r must pass");
    assert_eq!(summary.regions_checked, 1);
    assert_eq!(summary.allocations_verified, 2);
}

#[test]
fn test_v70_borrow_inference_on_vec_str_and_wasi_params() {
    let src = r#"
mod v70_borrow
type Option<T> = None | Some { val: T }
type Result<T, E> = Ok { val: T } | Err { err: E }

fn read_vec_metrics(v: Vec<u64>) -> u64 with [pure] {
    vec_len(v) + vec_cap(v) + vec_get(v, 0)
}

fn read_str_ops(hay: Str, needle: Str) -> bool with [pure] {
    let n = str_len(hay)
    let _idx = str_find(hay, needle)
    let eq = str_eq(hay, needle)
    if n > 0 then eq else str_starts_with(hay, needle)
}

fn concat_owner_and_borrow(a: Str, b: Str) -> Str with [pure] {
    str_concat(a, b)
}

fn mut_vec_param(v: mut Vec<u64>, x: u64) -> u64 with [pure] {
    vec_push(v, x)
}

fn read_file_cap(c: Cap<"fs.read">, path: Str) -> Result<Str, u64> with [fs.read] {
    fs_read_str(c, path)
}
"#;
    let mut wire = parse_mono_wire(src);
    let summary = infer_borrow_parameters(&mut wire).expect("borrow inference must succeed");

    assert_eq!(summary.per_function_borrows["read_vec_metrics"], vec![true]);
    assert_eq!(summary.per_function_borrows["read_str_ops"], vec![true, true]);
    // `a` is consumed by `str_concat` (owned for RC==1 FBIP reuse), `b` is inferred @borrow!
    assert_eq!(
        summary.per_function_borrows["concat_owner_and_borrow"],
        vec![false, true]
    );
    // `mut Vec<u64>` carries param_borrows = false (exclusive in-place mut borrow)
    assert_eq!(summary.per_function_borrows["mut_vec_param"], vec![false, true]);
    // WASI `path: Str` is read-only -> inferred @borrow!
    assert_eq!(summary.per_function_borrows["read_file_cap"], vec![true, true]);

    // Explicit `&a: Str` passed to `str_concat` arg 0 (OwnedConsume) MUST fail with E0404
    let bad_src = r#"
mod bad_borrow
fn bad_concat(&a: Str, &b: Str) -> Str with [pure] {
    str_concat(a, b)
}
"#;
    let mut bad_wire = parse_mono_wire(bad_src);
    let err = infer_borrow_parameters(&mut bad_wire)
        .expect_err("Passing &a: Str as owned LHS of str_concat must fail E0404");
    assert_eq!(err.error_code(), E0404_BORROW_VIOLATION);

    // Explicit `&v: Vec<u64>` passed to `vec_push` MUST fail with E0404
    let bad_vec_borrow = r#"
mod bad_vec_borrow
fn bad_push(&v: Vec<u64>, x: u64) -> u64 with [pure] {
    vec_push(v, x)
}
"#;
    let mut bad_vec_wire = parse_mono_wire(bad_vec_borrow);
    let err2 = infer_borrow_parameters(&mut bad_vec_wire)
        .expect_err("Passing &Vec<u64> to vec_push must fail E0404");
    assert_eq!(err2.error_code(), E0404_BORROW_VIOLATION);
}

#[test]
fn test_v70_mvs_exclusivity_vec_as_slice_and_vec_push_e0402_e0403() {
    // 1. Simultaneous `vec_as_slice(v)` + `vec_push(v, x)` in the same call -> E0402
    let bad_simul = r#"
mod mvs_simul
fn sink(s: &[u64], n: u64) -> u64 with [pure] {
    slice_len(s) + n
}
fn bad_call(v: mut Vec<u64>) -> u64 with [pure] {
    sink(vec_as_slice(v), vec_push(v, 42))
}
"#;
    let wire_simul = parse_mono_wire(bad_simul);
    let err = check_mvs_exclusivity(&wire_simul)
        .expect_err("Simultaneous vec_as_slice(v) + vec_push(v, 42) must fail E0402");
    assert_eq!(err.error_code(), E0402_EXCLUSIVITY_VIOLATION);

    // 2. Nested `vec_as_slice(v)` inside `vec_push(v, slice_len(vec_as_slice(v)))` -> E0402
    let bad_nested = r#"
mod mvs_nested
fn bad_push_self_slice(v: mut Vec<u64>) -> u64 with [pure] {
    vec_push(v, slice_len(vec_as_slice(v)))
}
"#;
    let wire_nested = parse_mono_wire(bad_nested);
    let err = check_mvs_exclusivity(&wire_nested)
        .expect_err("vec_push(v, slice_len(vec_as_slice(v))) must fail E0402");
    assert_eq!(err.error_code(), E0402_EXCLUSIVITY_VIOLATION);

    // 3. Let-bound `vec_as_slice(v)` used AFTER `vec_push(v, 1)` -> E0402
    let bad_uaf_slice = r#"
mod mvs_invalidated_slice
fn bad_use_after_push(v: mut Vec<u64>) -> u64 with [pure] {
    let s = vec_as_slice(v)
    let _n = vec_push(v, 99)
    slice_len(s)
}
"#;
    let wire_uaf = parse_mono_wire(bad_uaf_slice);
    let err = check_mvs_exclusivity(&wire_uaf)
        .expect_err("Reading let-bound vec_as_slice after vec_push must fail E0402");
    assert_eq!(err.error_code(), E0402_EXCLUSIVITY_VIOLATION);

    // 4. NLL-safe sequential usage: read `s` BEFORE `vec_push`, never touch `s` again -> PASS!
    let good_nll = r#"
mod mvs_nll_safe
fn good_seq(v: mut Vec<u64>) -> u64 with [pure] {
    let s = vec_as_slice(v)
    let before = slice_len(s)
    let after = vec_push(v, before)
    after
}
"#;
    let mut wire_nll = parse_mono_wire(good_nll);
    run_memory_passes(&mut wire_nll).expect("Sequential vec_as_slice before vec_push must pass");

    // 5. Aliased `mut Vec<u64>` parameters (`two_mut(v, v)`) -> E0402
    let bad_alias = r#"
mod mvs_alias_mut_vec
fn two_mut(a: mut Vec<u64>, b: mut Vec<u64>) -> u64 with [pure] {
    let n1 = vec_push(a, 1)
    let n2 = vec_push(b, 2)
    n1 + n2
}
fn caller(v: mut Vec<u64>) -> u64 with [pure] {
    two_mut(v, v)
}
"#;
    let wire_alias = parse_mono_wire(bad_alias);
    let err = check_mvs_exclusivity(&wire_alias)
        .expect_err("Aliased mut Vec<u64> arguments must fail E0402");
    assert_eq!(err.error_code(), E0402_EXCLUSIVITY_VIOLATION);

    // 6. Immutable `let v = vec_new<u64>(4)` mutated via `vec_push` -> E0403
    let bad_imm_vec = r#"
mod mvs_imm_vec
fn bad_imm() -> u64 with [pure] {
    let v: Vec<u64> = vec_new<u64>(4)
    vec_push(v, 10)
}
"#;
    let wire_imm = parse_mono_wire(bad_imm_vec);
    let err = check_mvs_exclusivity(&wire_imm)
        .expect_err("vec_push on immutable let Vec must fail E0403");
    assert_eq!(err.error_code(), E0403_IMMUTABLE_MUTATION);

    // 7. Writing into `vec_as_slice(v)` via `slice_set_u64` -> E0403 (slice view is immutable &[T])
    let bad_slice_write = r#"
mod mvs_imm_slice_view
fn bad_write(v: mut Vec<u64>) -> u64 with [pure] {
    let s = vec_as_slice(v)
    slice_set_u64(s, 0, 77)
}
"#;
    let wire_sw = parse_mono_wire(bad_slice_write);
    let err = check_mvs_exclusivity(&wire_sw)
        .expect_err("slice_set_u64 on vec_as_slice view must fail E0403");
    assert_eq!(err.error_code(), E0403_IMMUTABLE_MUTATION);

    // 8. Passing immutable `Vec<u64>` param to `mut Vec<u64>` callee -> E0403
    let bad_launder = r#"
mod mvs_launder_vec
fn push_one(v: mut Vec<u64>) -> u64 with [pure] {
    vec_push(v, 1)
}
fn caller(v: Vec<u64>) -> u64 with [pure] {
    push_one(v)
}
"#;
    let wire_launder = parse_mono_wire(bad_launder);
    let err = check_mvs_exclusivity(&wire_launder)
        .expect_err("Passing immutable Vec to mut Vec<u64> parameter must fail E0403");
    assert!(matches!(err, MemoryError::ImmutableMutation { .. }));
}

#[test]
fn test_v70_fbip_zero_dup_and_exact_drop_on_vec_str_and_zero_rc_on_cap() {
    let src = r#"
mod v70_fbip_rc
fn build_vec_and_measure(c: Cap<"clock">) -> u64 with [clock] {
    let mut v: Vec<u64> = vec_new<u64>(4)
    let _p1 = vec_push(v, 10)
    let _p2 = vec_push(v, 20)
    let _s = vec_set(v, 0, 30)
    let n = vec_len(v)
    let t = clock_now_ms(c)
    n + t
}
"#;
    let mut wire = parse_mono_wire(src);
    let layout = LayoutTable::from_module(&wire);
    assert!(layout.is_heap_type("Vec<u64>"));
    assert!(layout.is_heap_type("Str"));
    assert!(!layout.is_heap_type("Cap<\"clock\">"));
    assert_eq!(LayoutTable::type_size_and_align("Cap<\"clock\">"), (0, 1));
    assert_eq!(LayoutTable::type_size_and_align("Vec<u64>"), (24, 8));
    assert_eq!(LayoutTable::type_size_and_align("Str"), (24, 8));

    let summary = run_memory_passes(&mut wire).expect("full memory passes must succeed");
    assert_eq!(
        summary.dups_inserted, 0,
        "In-place vec_push/vec_set/vec_len must insert 0 Dups so RC stays 1 for FBIP reuse"
    );
    assert_eq!(
        summary.drops_inserted, 1,
        "Exactly 1 Drop for local Vec<u64> and 0 Drops for Cap<\"clock\">"
    );
}

#[test]
fn test_v70_surface_parsed_scoped_region_vec_str_stringlit_escapes_e0401_and_scalar_immunity() {
    // Repro 1: Surface-parsed `vec_new<u64>` inside `reg scratch` escaping via tail return -> E0401
    let leak_vec_src = r#"
mod r1_leak_vec
fn leak_vec() -> Vec<u64> with [alloc] {
    reg scratch {
        let v: Vec<u64> @ scratch = vec_new<u64>(4)
        v
    }
}
"#;
    let mut w_leak_vec = parse_mono_wire(leak_vec_src);
    let err = run_memory_passes(&mut w_leak_vec)
        .expect_err("Surface-parsed vec_new<u64> escaping reg scratch must fail E0401");
    assert_eq!(err.error_code(), E0401_REGION_ESCAPE);

    // Repro 2: Surface-parsed `str_concat` inside `reg scratch` escaping via tail return -> E0401
    let leak_str_src = r#"
mod r1_leak_str
fn leak_s() -> Str with [alloc] {
    reg scratch {
        let s = str_concat("hello-", "world")
        s
    }
}
"#;
    let mut w_leak_str = parse_mono_wire(leak_str_src);
    let err = run_memory_passes(&mut w_leak_str)
        .expect_err("Surface-parsed str_concat escaping reg scratch must fail E0401");
    assert_eq!(err.error_code(), E0401_REGION_ESCAPE);

    // Repro 3: Surface-parsed `StringLit` inside `reg scratch` escaping via tail return -> E0401
    let leak_lit_src = r#"
mod r1_leak_lit
fn leak_lit() -> Str with [alloc] {
    reg scratch {
        "hello"
    }
}
"#;
    let mut w_leak_lit = parse_mono_wire(leak_lit_src);
    let err = run_memory_passes(&mut w_leak_lit)
        .expect_err("Surface-parsed StringLit escaping reg scratch must fail E0401");
    assert_eq!(err.error_code(), E0401_REGION_ESCAPE);

    // Additional surface-parsed allocating v7.0 intrinsics escaping `reg scratch` -> E0401
    let extra_escape_cases = [
        (
            "str_from_u64",
            r#"
mod r1_leak_from_u64
fn f() -> Str with [alloc] {
    reg scratch {
        str_from_u64(42)
    }
}
"#,
        ),
        (
            "str_slice",
            r#"
mod r1_leak_slice
fn f(&s: Str) -> Str with [alloc] {
    reg scratch {
        str_slice(s, 0, 2)
    }
}
"#,
        ),
        (
            "str_from_utf8",
            r#"
mod r1_leak_utf8
type Result<T, E> = Ok { val: T } | Err { err: E }
fn f(b: &[u8]) -> Result<Str, u64> with [alloc] {
    reg scratch {
        str_from_utf8(b)
    }
}
"#,
        ),
        (
            "fs_read_str",
            r#"
mod r1_leak_fs
type Result<T, E> = Ok { val: T } | Err { err: E }
fn f(c: Cap<"fs.read">, &p: Str) -> Result<Str, u64> with [fs.read, alloc] {
    reg scratch {
        fs_read_str(c, p)
    }
}
"#,
        ),
        (
            "http_get",
            r#"
mod r1_leak_http_get
type Result<T, E> = Ok { val: T } | Err { err: E }
fn f(c: Cap<"net.http">, &u: Str) -> Result<Str, u64> with [net.http, alloc] {
    reg scratch {
        http_get(c, u)
    }
}
"#,
        ),
        (
            "http_post",
            r#"
mod r1_leak_http_post
type Result<T, E> = Ok { val: T } | Err { err: E }
fn f(c: Cap<"net.http">, &u: Str, &b: Str) -> Result<Str, u64> with [net.http, alloc] {
    reg scratch {
        http_post(c, u, b)
    }
}
"#,
        ),
        (
            "io_read_line",
            r#"
mod r1_leak_io_read
type Result<T, E> = Ok { val: T } | Err { err: E }
fn f(c: Cap<"io">) -> Result<Str, u64> with [io, alloc] {
    reg scratch {
        io_read_line(c)
    }
}
"#,
        ),
        (
            "outer_assign_mut_str",
            r#"
mod r1_leak_assign
fn f() -> Str with [alloc] {
    let mut out = str_from_u64(1)
    let _k = reg scratch {
        out = str_concat("a", "b")
        0
    }
    out
}
"#,
        ),
    ];

    for (label, src) in extra_escape_cases {
        let mut w = parse_mono_wire(src);
        let err = match run_memory_passes(&mut w) {
            Ok(_) => panic!("Surface-parsed {label} escaping reg scratch must fail E0401"),
            Err(e) => e,
        };
        assert_eq!(
            err.error_code(),
            E0401_REGION_ESCAPE,
            "Expected E0401 for {label}, got {err:?}"
        );
    }

    // Legal scalar extraction inside `reg scratch` MUST PASS via Scalar Immunity!
    let legal_scalar_src = r#"
mod r1_legal_scalar
fn measure_scratch() -> u64 with [alloc] {
    reg scratch {
        let mut v: Vec<u64> @ scratch = vec_new<u64>(4)
        let _p1 = vec_push(v, 10)
        let _p2 = vec_push(v, 20)
        let s = str_concat("hello-", "world")
        let eq = str_eq(s, "hello-world")
        let n = vec_len(v) + vec_get(v, 1) + str_len(s)
        if eq then n else 0
    }
}
"#;
    let mut w_legal = parse_mono_wire(legal_scalar_src);
    let summary = run_memory_passes(&mut w_legal)
        .expect("Scalar extraction from region-scoped Vec/Str/StringLit must pass via Scalar Immunity");
    assert_eq!(summary.regions_checked, 1);
}
