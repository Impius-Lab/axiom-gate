#![forbid(unsafe_code)]

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_perceus::error::{
    MemoryError, E0402_EXCLUSIVITY_VIOLATION, E0403_IMMUTABLE_MUTATION,
};
use axiom_perceus::{check_mvs_exclusivity, run_memory_passes};

fn make_module(decls: Vec<WireDecl>) -> WireModule {
    WireModule {
        hash: [0x50u8; 32],
        decls,
    }
}

#[test]
fn test_v50_aliased_mut_slices_rejected_with_e0402() {
    // 1. Write+write alias: swap_slices(buf, buf) where swap_slices(a: &mut [u64], b: &mut [u64])
    let swap_fn = WireFunc::new(
        "swap_slices",
        vec!["&mut [u64]".into(), "&mut [u64]".into()],
        "u64",
        vec!["mem".into()],
        WireExpr::ConstU64(0),
    );
    let bad_caller_ww = WireFunc::new(
        "bad_caller_ww",
        vec!["&mut [u64]".into()],
        "u64",
        vec!["mem".into()],
        WireExpr::Call(
            "swap_slices".into(),
            vec![WireExpr::Var(0), WireExpr::Var(0)],
        ),
    );
    let mod_ww = make_module(vec![WireDecl::Func(swap_fn), WireDecl::Func(bad_caller_ww)]);
    let err_ww = check_mvs_exclusivity(&mod_ww).expect_err("swap_slices(buf, buf) must fail E0402");
    assert_eq!(err_ww.error_code(), E0402_EXCLUSIVITY_VIOLATION);

    // 2. Read+write alias: axpy(buf, y, buf) where axpy(x: &[f64], y: &[f64], out: &mut [f64])
    let mut axpy_fn = WireFunc::new(
        "axpy",
        vec!["&[f64]".into(), "&[f64]".into(), "&mut [f64]".into()],
        "u64",
        vec!["mem".into()],
        WireExpr::ConstU64(0),
    );
    axpy_fn.param_borrows = vec![true, true, false];

    let mut bad_caller_rw = WireFunc::new(
        "bad_caller_rw",
        vec!["&mut [f64]".into(), "&[f64]".into()],
        "u64",
        vec!["mem".into()],
        // Params: p0 = buf (&mut [f64], Var(1)), p1 = y (&[f64], Var(0))
        WireExpr::Call(
            "axpy".into(),
            vec![WireExpr::Var(1), WireExpr::Var(0), WireExpr::Var(1)],
        ),
    );
    bad_caller_rw.param_borrows = vec![false, true];
    let mut mod_rw = make_module(vec![
        WireDecl::Func(axpy_fn.clone()),
        WireDecl::Func(bad_caller_rw),
    ]);
    let err_rw = run_memory_passes(&mut mod_rw).expect_err("axpy(buf, y, buf) must fail E0402");
    assert_eq!(err_rw.error_code(), E0402_EXCLUSIVITY_VIOLATION);

    // 3. `let alias = buf; axpy(buf, y, alias)` must NOT bypass E0402!
    let bad_alias_caller = WireFunc::new(
        "bad_alias_caller",
        vec!["&mut [f64]".into(), "&[f64]".into()],
        "u64",
        vec!["mem".into()],
        // Under Let(Var(1)): Var(0) = alias, Var(1) = y, Var(2) = buf
        WireExpr::Let(
            Box::new(WireExpr::Var(1)),
            Box::new(WireExpr::Call(
                "axpy".into(),
                vec![WireExpr::Var(2), WireExpr::Var(1), WireExpr::Var(0)],
            )),
        ),
    );
    let mod_alias = make_module(vec![WireDecl::Func(axpy_fn), WireDecl::Func(bad_alias_caller)]);
    let err_alias =
        check_mvs_exclusivity(&mod_alias).expect_err("let-aliased &mut [f64] must fail E0402");
    assert_eq!(err_alias.error_code(), E0402_EXCLUSIVITY_VIOLATION);
}

#[test]
fn test_v50_slice_set_on_immutable_slice_rejected_with_e0403() {
    // Direct `slice_set_u64(s, 0, 42)` on immutable `s: &[u64]` -> E0403
    let mut bad_imm = WireFunc::new(
        "bad_imm_write",
        vec!["&[u64]".into()],
        "u64",
        vec!["mem".into()],
        WireExpr::Call(
            "slice_set_u64".into(),
            vec![
                WireExpr::Var(0),
                WireExpr::ConstU64(0),
                WireExpr::ConstU64(42),
            ],
        ),
    );
    bad_imm.param_borrows = vec![true];
    let mut mod_imm = make_module(vec![WireDecl::Func(bad_imm)]);
    let err = run_memory_passes(&mut mod_imm).expect_err("slice_set_u64 on &[u64] must fail E0403");
    assert!(matches!(err, MemoryError::ImmutableMutation { .. }));
    assert_eq!(err.error_code(), E0403_IMMUTABLE_MUTATION);

    // Rebinding `let mut s2 = s; slice_set_u64(s2, 0, 42)` on `s: &[u64]` -> still E0403!
    let bad_rebind = WireFunc::new(
        "bad_rebind_write",
        vec!["&[u64]".into()],
        "u64",
        vec!["mem".into()],
        WireExpr::LetMut(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::Call(
                "slice_set_u64".into(),
                vec![
                    WireExpr::Var(0),
                    WireExpr::ConstU64(0),
                    WireExpr::ConstU64(42),
                ],
            )),
        ),
    );
    let err2 = check_mvs_exclusivity(&make_module(vec![WireDecl::Func(bad_rebind)]))
        .expect_err("let mut rebinding of &[u64] must still fail E0403");
    assert_eq!(err2.error_code(), E0403_IMMUTABLE_MUTATION);
}

#[test]
fn test_v50_distinct_slices_and_theta_inplace_pass_with_zero_rc_ops() {
    // 1. Valid multi-slice `axpy(x, y, out)` + `dot(x, x)` + in-place `Theta` update
    //    must pass all 4 memory passes with 0 `dup`/`drop` inserted and preserve `param_borrows`!
    let mut dot_fn = WireFunc::new(
        "dot_read",
        vec!["&[f64]".into(), "&[f64]".into()],
        "f64",
        vec!["pure".into()],
        WireExpr::Mul(
            Box::new(WireExpr::Call(
                "slice_get_f64".into(),
                vec![WireExpr::Var(1), WireExpr::ConstU64(0)],
            )),
            Box::new(WireExpr::Call(
                "slice_get_f64".into(),
                vec![WireExpr::Var(0), WireExpr::ConstU64(0)],
            )),
        ),
    );
    dot_fn.param_borrows = vec![true, true];

    let mut axpy_fn = WireFunc::new(
        "axpy_kernel",
        vec!["&[f64]".into(), "&[f64]".into(), "&mut [f64]".into()],
        "f64",
        vec!["mem".into()],
        // Params: x = Var(2), y = Var(1), out = Var(0)
        WireExpr::Block(vec![
            // Simultaneous read `dot_read(x, x)` is allowed
            WireExpr::Call(
                "dot_read".into(),
                vec![WireExpr::Var(2), WireExpr::Var(2)],
            ),
            WireExpr::Call(
                "slice_set_f64".into(),
                vec![
                    WireExpr::Var(0),
                    WireExpr::ConstU64(0),
                    WireExpr::Add(
                        Box::new(WireExpr::Call(
                            "slice_get_f64".into(),
                            vec![WireExpr::Var(2), WireExpr::ConstU64(0)],
                        )),
                        Box::new(WireExpr::Call(
                            "slice_get_f64".into(),
                            vec![WireExpr::Var(1), WireExpr::ConstU64(0)],
                        )),
                    ),
                ],
            ),
        ]),
    );
    axpy_fn.param_borrows = vec![true, true, false];

    // Theta loop mutating `buf: &mut [u64]` in place: `buf[i] = buf[i] + 1`
    let mut inplace_loop = WireFunc::new(
        "inplace_inc",
        vec!["&mut [u64]".into()],
        "u64",
        vec!["mem".into()],
        // Theta with 1 carrier `i = 0`: inside cond/step, Var(0) = i, Var(1) = buf
        WireExpr::DialectOp {
            dialect: "core".into(),
            op: "theta".into(),
            args: vec![
                WireExpr::ConstU64(0),
                WireExpr::Binary(
                    "<".into(),
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::Call("slice_len".into(), vec![WireExpr::Var(1)])),
                ),
                WireExpr::Block(vec![
                    WireExpr::Call(
                        "slice_set_u64".into(),
                        vec![
                            WireExpr::Var(1),
                            WireExpr::Var(0),
                            WireExpr::Add(
                                Box::new(WireExpr::Call(
                                    "slice_get_u64".into(),
                                    vec![WireExpr::Var(1), WireExpr::Var(0)],
                                )),
                                Box::new(WireExpr::ConstU64(1)),
                            ),
                        ],
                    ),
                    WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstU64(1))),
                ]),
            ],
            attrs: vec![],
        },
    );
    inplace_loop.param_borrows = vec![false];

    let mut caller = WireFunc::new(
        "valid_caller",
        vec!["&[f64]".into(), "&[f64]".into(), "&mut [f64]".into()],
        "f64",
        vec!["mem".into()],
        WireExpr::Call(
            "axpy_kernel".into(),
            vec![WireExpr::Var(2), WireExpr::Var(1), WireExpr::Var(0)],
        ),
    );
    caller.param_borrows = vec![true, true, false];

    let mut module = make_module(vec![
        WireDecl::Func(dot_fn),
        WireDecl::Func(axpy_fn),
        WireDecl::Func(inplace_loop),
        WireDecl::Func(caller),
    ]);

    let summary = run_memory_passes(&mut module).expect("Valid multi-slice module must pass");
    assert_eq!(summary.dups_inserted, 0, "Slice handles must emit 0 dups");
    assert_eq!(summary.drops_inserted, 0, "Slice handles must emit 0 drops");

    if let WireDecl::Func(f_axpy) = &module.decls[1] {
        assert_eq!(f_axpy.param_borrows, vec![true, true, false]);
    } else {
        panic!("expected Func");
    }
}

#[test]
fn test_v50_surface_parsed_slices_and_enums_memory_passes() {
    use axiom_codec::isomorphism::surface_to_wire;
    use axiom_codec::parser::parse_surface;

    // 1. Valid Surface module with `use axiom_std`, `EnumDef`, `match`, and distinct slices
    let ok_src = r#"
mod seam_ok
use axiom_std

type OptionU64 = None | Some { val: u64 }

fn unwrap_or(opt: OptionU64, fallback: u64) -> u64 with [pure] {
  match opt {
    case None => fallback,
    case Some { val } => val,
  }
}

fn axpy(x: &[f64], y: &[f64], out: &mut [f64]) -> u64 with [mem] {
  slice_len(out)
}

fn run_distinct(a: &[f64], b: &[f64], dst: &mut [f64]) -> u64 with [mem] {
  axpy(a, b, dst)
}
"#;
    let parsed_ok = parse_surface(ok_src).expect("parse ok_src");
    let mut wire_ok = surface_to_wire(&parsed_ok).expect("surface_to_wire ok_src");
    run_memory_passes(&mut wire_ok).expect("Valid surface module with slices & enums must pass");

    // 2. Aliased `axpy(buf, y, buf)` parsed from Surface -> E0402
    let bad_alias_src = r#"
mod seam_bad_alias
fn axpy(x: &[f64], y: &[f64], out: &mut [f64]) -> u64 with [mem] {
  slice_len(out)
}
fn caller(buf: &mut [f64], y: &[f64]) -> u64 with [mem] {
  axpy(buf, y, buf)
}
"#;
    let mut wire_bad_alias =
        surface_to_wire(&parse_surface(bad_alias_src).expect("parse bad_alias_src"))
            .expect("surface_to_wire bad_alias_src");
    let err_alias = run_memory_passes(&mut wire_bad_alias)
        .expect_err("Surface axpy(buf, y, buf) must fail E0402");
    assert_eq!(err_alias.error_code(), E0402_EXCLUSIVITY_VIOLATION);

    // 3. Passing immutable `&[f64]` to `&mut [f64]` parameter -> E0403
    let bad_imm_arg_src = r#"
mod seam_bad_imm
fn mutate_buf(out: &mut [f64]) -> u64 with [mem] {
  slice_len(out)
}
fn caller(ro: &[f64]) -> u64 with [mem] {
  mutate_buf(ro)
}
"#;
    let mut wire_bad_imm =
        surface_to_wire(&parse_surface(bad_imm_arg_src).expect("parse bad_imm_arg_src"))
            .expect("surface_to_wire bad_imm_arg_src");
    let err_imm = run_memory_passes(&mut wire_bad_imm)
        .expect_err("Passing &[f64] to &mut [f64] must fail E0403");
    assert_eq!(err_imm.error_code(), E0403_IMMUTABLE_MUTATION);
}

#[test]
fn test_v50_gamma_and_assign_mut_slice_laundering_rejected() {
    use axiom_codec::isomorphism::surface_to_wire;
    use axiom_codec::parser::parse_surface;

    for src in [
        "mod m1\nfn f(s: &[u64], c: bool) -> u64 with [mem] { slice_set_u64(if c then s else s, 0, 1) }\n",
        "mod m2\nfn f(s: &[u64], c: bool) -> u64 with [mem] { let mut a = if c then s else s; slice_set_u64(a, 0, 1) }\n",
        "mod m3\nfn f(rw: &mut [u64], ro: &[u64]) -> u64 with [mem] { let mut cur = rw; cur = ro; slice_set_u64(cur, 0, 1) }\n",
        "mod m4\nfn sink(m: &mut [u64]) -> u64 with [mem] { 0 }\nfn f(s: &[u64], c: bool) -> u64 with [mem] { sink(if c then s else s) }\n",
    ] {
        let mut w = surface_to_wire(&parse_surface(src).expect("parse")).expect("lower");
        assert_eq!(
            run_memory_passes(&mut w).expect_err(src).error_code(),
            E0403_IMMUTABLE_MUTATION
        );
    }

    for src in [
        "mod a1\nfn sw(a: &mut [u64], b: &mut [u64]) -> u64 with [mem] { 0 }\nfn f(buf: &mut [u64], c: bool) -> u64 with [mem] { let b2 = if c then buf else buf; sw(buf, b2) }\n",
        "mod a2\nfn sw(a: &mut [u64], b: &mut [u64]) -> u64 with [mem] { 0 }\nfn f(buf: &mut [u64], other: &mut [u64]) -> u64 with [mem] { let mut x = other; x = buf; sw(buf, x) }\n",
    ] {
        let mut w = surface_to_wire(&parse_surface(src).expect("parse")).expect("lower");
        assert_eq!(
            run_memory_passes(&mut w).expect_err(src).error_code(),
            E0402_EXCLUSIVITY_VIOLATION
        );
    }
}

#[test]
fn test_v50_record_and_enum_field_slice_laundering_rejected() {
    use axiom_codec::isomorphism::surface_to_wire;
    use axiom_codec::parser::parse_surface;

    for src in [
        "mod r1\ntype RoHolder = { s: &[u64] }\nfn f(h: RoHolder) -> u64 with [mem] { slice_set_u64(h.s, 0, 999) }\n",
        "mod r2\ntype RoHolder = { s: &[u64] }\nfn f(ro: &[u64]) -> u64 with [mem] { let h = RoHolder { s: ro }; slice_set_u64(h.s, 0, 999) }\n",
    ] {
        let w = surface_to_wire(&parse_surface(src).expect("parse")).expect("lower");
        assert_eq!(
            check_mvs_exclusivity(&w).expect_err(src).error_code(),
            E0403_IMMUTABLE_MUTATION
        );
    }

    let alias_ctor = "mod r3\ntype PairMut = { a: &mut [u64], b: &mut [u64] }\nfn sw(x: &mut [u64], y: &mut [u64]) -> u64 with [mem] { 0 }\nfn f(buf: &mut [u64]) -> u64 with [mem] { let p = PairMut { a: buf, b: buf }; sw(p.a, p.b) }\n";
    let w_alias =
        surface_to_wire(&parse_surface(alias_ctor).expect("parse")).expect("lower");
    assert_eq!(
        check_mvs_exclusivity(&w_alias)
            .expect_err(alias_ctor)
            .error_code(),
        E0402_EXCLUSIVITY_VIOLATION
    );
    assert_eq!(axiom_perceus::fbip::LayoutTable::type_size_and_align("&[u64]"), (16, 8));
    assert_eq!(axiom_perceus::fbip::LayoutTable::type_size_and_align("&mut [f64]"), (16, 8));
}
