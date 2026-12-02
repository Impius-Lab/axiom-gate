#![forbid(unsafe_code)]

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_runtime::eval::{EvalError, Frame, RuntimeValue, WireInterpreter};
use axiom_runtime::heap::{FbipHeap, HeapAddr, HeapError};
use axiom_runtime::region::{LinearRegion, StaleHandleError};

#[test]
fn test_swm_009_projection_dup_prevents_uaf_and_slot_type_confusion_in_runtime() {
    // Perceus-lowered SWM-009 scenario:
    // let leaf = Leaf { val: 42 };
    // let parent = Box { child: leaf };
    // let tmp = (let proj = parent.child in { dup(proj); proj });
    // drop(tmp);
    // let evil = Other { val: 9999 };
    // let res = parent.child.val + evil.val;
    // drop(evil); drop(parent); res  ==> 10041 with 0 leaks!
    let main_fn = WireFunc::new(
        "exploit_probe",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::Let(
            Box::new(WireExpr::DialectOp {
                dialect: "core".into(),
                op: "ctor_Leaf".into(),
                args: vec![WireExpr::ConstI64(42)],
                attrs: vec![],
            }),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::DialectOp {
                    dialect: "core".into(),
                    op: "ctor_Box".into(),
                    args: vec![WireExpr::Var(0)],
                    attrs: vec![],
                }),
                Box::new(WireExpr::Let(
                    // Perceus projection Dup on `parent.child`:
                    Box::new(WireExpr::Let(
                        Box::new(WireExpr::FieldAccess(
                            Box::new(WireExpr::Var(0)),
                            "child".into(),
                        )),
                        Box::new(WireExpr::Block(vec![
                            WireExpr::Dup(0),
                            WireExpr::Var(0),
                        ])),
                    )),
                    Box::new(WireExpr::Block(vec![
                        WireExpr::Drop(0), // dropping `tmp` decrements rc(leaf) 2 -> 1, keeping `leaf` alive!
                        WireExpr::Let(
                            Box::new(WireExpr::DialectOp {
                                dialect: "core".into(),
                                op: "ctor_Other".into(),
                                args: vec![WireExpr::ConstI64(9999)],
                                attrs: vec![],
                            }),
                            Box::new(WireExpr::Let(
                                Box::new(WireExpr::Add(
                                    Box::new(WireExpr::FieldAccess(
                                        Box::new(WireExpr::FieldAccess(
                                            Box::new(WireExpr::Var(2)),
                                            "child".into(),
                                        )),
                                        "val".into(),
                                    )),
                                    Box::new(WireExpr::FieldAccess(
                                        Box::new(WireExpr::Var(0)),
                                        "val".into(),
                                    )),
                                )),
                                Box::new(WireExpr::Block(vec![
                                    WireExpr::Drop(1), // drop(evil)
                                    WireExpr::Drop(3), // drop(parent) -> cascades drop(leaf)!
                                    WireExpr::Var(0),
                                ])),
                            )),
                        ),
                    ])),
                )),
            )),
        ),
    );

    let module = WireModule {
        hash: [0x09; 32],
        decls: vec![
            WireDecl::TypeDef {
                name: "Leaf".into(),
                fields: vec![("val".into(), "i64".into())],
            },
            WireDecl::TypeDef {
                name: "Other".into(),
                fields: vec![("val".into(), "i64".into())],
            },
            WireDecl::TypeDef {
                name: "Box".into(),
                fields: vec![("child".into(), "Leaf".into())],
            },
            WireDecl::Func(main_fn),
        ],
    };

    let mut interp = WireInterpreter::new(&module);
    let res1 = interp.eval_func("exploit_probe", vec![]).expect("SWM-009 probe must not UAF");
    assert_eq!(res1, RuntimeValue::I64(10041));
    interp.heap.assert_no_leaks().expect("SWM-009 execution must be 100% leak-free");
}

#[test]
fn test_swm_027_try_drop_reuse_reclaims_child_subtrees() {
    let mut heap = FbipHeap::new();

    // Build a 100-node child list owned exclusively by `parent` (rc == 1)
    let mut sub = HeapAddr::NULL;
    for i in 0..100 {
        sub = heap.alloc_ctor("Cons", vec![RuntimeValue::I64(i), RuntimeValue::HeapPtr(sub)]);
    }
    let parent = heap.alloc_ctor(
        "Parent",
        vec![RuntimeValue::I64(1), RuntimeValue::HeapPtr(sub)],
    );
    assert_eq!(heap.telemetry().current_live_cells, 101);

    // Recycle `parent` in-place with scalar replacement fields: all 100 child Cons cells must be freed!
    let tok = heap.try_drop_reuse(parent).unwrap();
    assert!(tok.is_some());
    assert_eq!(heap.telemetry().current_live_cells, 0);

    let reused = heap
        .try_reuse(tok, "Parent", vec![RuntimeValue::I64(2), RuntimeValue::U64(0)])
        .unwrap();
    assert_eq!(reused, parent);
    assert_eq!(heap.telemetry().current_live_cells, 1);

    heap.try_drop(reused).unwrap();
    heap.assert_no_leaks().expect("try_drop_reuse must not orphan child subtrees");
}

#[test]
fn test_swm_030_same_offset_nested_regions_zero_byte_slices_and_arena_field_access() {
    // 1. Direct LinearRegion test: two marks taken at the EXACT same bump offset (0) + 0-byte slice rollback
    let mut region = LinearRegion::new(4096);
    let m_outer = region.mark();
    let m_inner = region.mark();
    assert_eq!(m_outer.offset(), 0);
    assert_eq!(m_inner.offset(), 0);

    let zero_slice = region.alloc(0, 1).unwrap();
    let _payload = region.alloc(16, 8).unwrap();

    region
        .rollback(m_inner)
        .expect("Inner rollback at offset 0 must succeed");
    assert!(
        matches!(
            region.get(&zero_slice),
            Err(StaleHandleError::StaleGeneration { .. })
        ),
        "0-byte slice inside rolled-back scope must trap with StaleGeneration"
    );
    region
        .rollback(m_outer)
        .expect("SWM-030: Outer rollback at identical offset 0 must NOT fail with StaleMark!");

    // 2. WireInterpreter: nested same-offset `reg r` + `RegionAlloc` + `FieldAccess` + multi-region isolation
    let module = WireModule {
        hash: [0x30; 32],
        decls: vec![WireDecl::TypeDef {
            name: "Item".into(),
            fields: vec![("a".into(), "i64".into()), ("b".into(), "i64".into())],
        }],
    };
    let mut interp = WireInterpreter::new(&module);
    let mut frame = Frame::new();

    // reg r { let inner_sum = reg r { let p = alloc_reg(r, Item, [19, 23]); p.a + p.b }; inner_sum }
    let same_offset_expr = WireExpr::RegionScope(
        "r".into(),
        Box::new(WireExpr::Let(
            Box::new(WireExpr::RegionScope(
                "r".into(),
                Box::new(WireExpr::Let(
                    Box::new(WireExpr::RegionAlloc(
                        "r".into(),
                        "Item".into(),
                        vec![WireExpr::ConstI64(19), WireExpr::ConstI64(23)],
                    )),
                    Box::new(WireExpr::Add(
                        Box::new(WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "a".into())),
                        Box::new(WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "b".into())),
                    )),
                )),
            )),
            Box::new(WireExpr::Var(0)),
        )),
    );
    assert_eq!(interp.eval_expr(&same_offset_expr, &mut frame), Ok(RuntimeValue::I64(42)));

    // Escaped ArenaPtr dereference after scope exit MUST fail with EvalError::StaleHandle
    let escaped_expr = WireExpr::Let(
        Box::new(WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::RegionAlloc(
                "r".into(),
                "Item".into(),
                vec![WireExpr::ConstI64(1), WireExpr::ConstI64(2)],
            )),
        )),
        Box::new(WireExpr::FieldAccess(Box::new(WireExpr::Var(0)), "a".into())),
    );
    assert!(matches!(
        interp.eval_expr(&escaped_expr, &mut frame),
        Err(EvalError::StaleHandle { .. })
    ));
}

#[test]
fn test_swm_031_u64_ops_short_circuit_ret_theta_outer_frame_and_uaf_propagation() {
    // Single-var theta counting up to outer `limit` using outer `let step = 2u64`
    let count_up = WireFunc::new(
        "count_up",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        WireExpr::Let(
            Box::new(WireExpr::ConstU64(2)), // outer let step = 2 -> Var(0); param limit -> Var(1)
            Box::new(WireExpr::DialectOp {
                dialect: "core".into(),
                op: "theta".into(),
                args: vec![
                    WireExpr::ConstU64(0), // s = 0 -> inside loop: s=Var(0), step=Var(1), limit=Var(2)
                    WireExpr::Binary(
                        "<".into(),
                        Box::new(WireExpr::Var(0)),
                        Box::new(WireExpr::Var(2)),
                    ),
                    WireExpr::Add(Box::new(WireExpr::Var(0)), Box::new(WireExpr::Var(1))),
                ],
                attrs: vec![],
            }),
        ),
    );

    // Early `Ret` unwinding across `RegionScope`, `Let`, `Gamma`, and `Block`
    let early_ret = WireFunc::new(
        "early_ret",
        vec!["u64".into()],
        "u64",
        vec![],
        WireExpr::RegionScope(
            "r".into(),
            Box::new(WireExpr::Let(
                Box::new(WireExpr::ConstU64(10)),
                Box::new(WireExpr::Block(vec![
                    WireExpr::RegionAlloc("r".into(), "Box".into(), vec![WireExpr::ConstU64(5)]),
                    WireExpr::Gamma(
                        Box::new(WireExpr::ConstBool(true)),
                        Box::new(WireExpr::Ret(Box::new(WireExpr::Add(
                            Box::new(WireExpr::Var(1)),
                            Box::new(WireExpr::Var(0)),
                        )))),
                        Box::new(WireExpr::ConstU64(0)),
                    ),
                    // Unreachable trailing division by zero proves Block actually short-circuited!
                    WireExpr::Binary(
                        "/".into(),
                        Box::new(WireExpr::ConstU64(1)),
                        Box::new(WireExpr::ConstU64(0)),
                    ),
                ])),
            )),
        ),
    );

    let module = WireModule {
        hash: [0x31; 32],
        decls: vec![
            WireDecl::TypeDef {
                name: "Box".into(),
                fields: vec![("v".into(), "u64".into())],
            },
            WireDecl::Func(count_up),
            WireDecl::Func(early_ret),
        ],
    };

    let mut interp = WireInterpreter::new(&module);
    let mut frame = Frame::new();

    // 1. U64 operators: / % < > >= & | ^ << >> ~
    let eval_bin = |interp: &mut WireInterpreter<'_>, op: &str, a: u64, b: u64| {
        interp.eval_expr(
            &WireExpr::Binary(
                op.into(),
                Box::new(WireExpr::ConstU64(a)),
                Box::new(WireExpr::ConstU64(b)),
            ),
            &mut Frame::new(),
        )
    };
    assert_eq!(eval_bin(&mut interp, "/", 100, 7), Ok(RuntimeValue::U64(14)));
    assert_eq!(eval_bin(&mut interp, "%", 100, 7), Ok(RuntimeValue::U64(2)));
    assert_eq!(eval_bin(&mut interp, "/", 1, 0), Err(EvalError::DivisionByZero));
    assert_eq!(eval_bin(&mut interp, ">", u64::MAX, 5), Ok(RuntimeValue::Bool(true)));
    assert_eq!(eval_bin(&mut interp, "<", u64::MAX, 5), Ok(RuntimeValue::Bool(false)));
    assert_eq!(eval_bin(&mut interp, ">=", u64::MAX, u64::MAX), Ok(RuntimeValue::Bool(true)));
    assert_eq!(eval_bin(&mut interp, "&", 0xF0, 0x3C), Ok(RuntimeValue::U64(0x30)));
    assert_eq!(eval_bin(&mut interp, "|", 0xF0, 0x0F), Ok(RuntimeValue::U64(0xFF)));
    assert_eq!(eval_bin(&mut interp, "^", 0xFF, 0x0F), Ok(RuntimeValue::U64(0xF0)));
    assert_eq!(eval_bin(&mut interp, "<<", 1, 63), Ok(RuntimeValue::U64(1u64 << 63)));
    assert_eq!(eval_bin(&mut interp, ">>", u64::MAX, 60), Ok(RuntimeValue::U64(0xF)));

    // 2. Outer frame preservation in `core.theta`
    assert_eq!(
        interp.eval_func("count_up", vec![RuntimeValue::U64(10)]),
        Ok(RuntimeValue::U64(10))
    );

    // 3. Early `Ret` unwinding across `Block`/`Let`/`Gamma`/`RegionScope` (and rolling back region `r`!)
    assert_eq!(
        interp.eval_func("early_ret", vec![RuntimeValue::U64(32)]),
        Ok(RuntimeValue::U64(42))
    );
    assert_eq!(interp.regions.get("r").unwrap().used_bytes(), 0);

    // 4. Double-free & Dup-after-free must propagate `HeapError::UseAfterFree` -> `EvalError::FreedCellAccess`
    let addr = interp.heap.alloc_ctor("Box", vec![RuntimeValue::U64(1)]);
    assert_eq!(interp.heap.try_drop(addr), Ok(()));
    assert_eq!(interp.heap.try_drop(addr), Err(HeapError::UseAfterFree(addr)));

    let addr2 = interp.heap.alloc_ctor("Box", vec![RuntimeValue::U64(2)]);
    frame.push(RuntimeValue::HeapPtr(addr2));
    let double_drop_expr = WireExpr::Block(vec![WireExpr::Drop(0), WireExpr::Drop(0)]);
    assert_eq!(
        interp.eval_expr(&double_drop_expr, &mut frame),
        Err(EvalError::FreedCellAccess(addr2))
    );
}
