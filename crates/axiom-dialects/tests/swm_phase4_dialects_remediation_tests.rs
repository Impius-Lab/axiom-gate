#![forbid(unsafe_code)]

//! Phase 4 Frontier Dialects Remediation Regression Suite
//! Covers SWM-045 (`autodiff`), SWM-046 (`hw_spatial`), SWM-047 (`inet`), and SWM-057 (`tensor`, `prob`).

use axiom_codec::wire::ast::{WireExpr, WireFunc};
use axiom_dialects::autodiff::{
    eval_dual_wire_func, eval_scalar_wire_expr, eval_scalar_wire_func, AdError,
    FiniteDifferenceVerifier, ForwardModeAd, ReverseModeAd,
};
use axiom_dialects::hw_spatial::{
    AluOp, HwAlu, HwError, HwPort, HwReg, HwType, PipelineStage, PortDirection, RtlSimulator,
    Signal, SpatialCircuit, StageOp,
};
use axiom_dialects::inet::{AgentKind, InetGraph, Port, RootTarget, WireEndpoint};
use axiom_dialects::prob::{MetropolisHastingsMcmc, NormalDist, ProbError, RngToken};
use axiom_dialects::resource::GasToken;
use axiom_dialects::tensor::{
    DenseTensor, DimConstraint, DimExpr, ElemKind, EvalError, ShapeError, ShapeVerifier,
    TensorKernel, TensorOp, VerifiedTensorType,
};
use std::collections::{BTreeMap, HashMap};

// =========================================================================
// Helper: Strict De Bruijn Binder Scope Validator for WireExpr
// =========================================================================

fn assert_debruijn_well_scoped(expr: &WireExpr, depth: usize) {
    match expr {
        WireExpr::Var(idx)
        | WireExpr::DropReuse(idx)
        | WireExpr::Dup(idx)
        | WireExpr::Drop(idx) => {
            assert!(
                (*idx as usize) < depth,
                "Unbound de Bruijn index {idx} at lexical depth {depth} in {expr:?}"
            );
        }
        WireExpr::Reuse(tok, _, args) => {
            assert!(
                (*tok as usize) < depth,
                "Unbound Reuse token index {tok} at lexical depth {depth} in {expr:?}"
            );
            for a in args {
                assert_debruijn_well_scoped(a, depth);
            }
        }
        WireExpr::Let(b, body) | WireExpr::LetMut(b, body) => {
            assert_debruijn_well_scoped(b, depth);
            assert_debruijn_well_scoped(body, depth + 1);
        }
        WireExpr::AssignMut(idx, val, body) => {
            assert!(
                (*idx as usize) < depth,
                "Unbound AssignMut index {idx} at lexical depth {depth}"
            );
            assert_debruijn_well_scoped(val, depth);
            assert_debruijn_well_scoped(body, depth);
        }
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Binary(_, l, r) => {
            assert_debruijn_well_scoped(l, depth);
            assert_debruijn_well_scoped(r, depth);
        }
        WireExpr::Unary(_, inner)
        | WireExpr::Ret(inner)
        | WireExpr::FieldAccess(inner, _)
        | WireExpr::RegionScope(_, inner) => {
            assert_debruijn_well_scoped(inner, depth);
        }
        WireExpr::Gamma(c, t, e) => {
            assert_debruijn_well_scoped(c, depth);
            assert_debruijn_well_scoped(t, depth);
            assert_debruijn_well_scoped(e, depth);
        }
        WireExpr::Call(_, args) | WireExpr::RegionAlloc(_, _, args) | WireExpr::Block(args) => {
            for a in args {
                assert_debruijn_well_scoped(a, depth);
            }
        }
        WireExpr::DialectOp { args, .. } => {
            for a in args {
                assert_debruijn_well_scoped(a, depth);
            }
        }
        WireExpr::FreeVar(_)
        | WireExpr::ConstU64(_)
        | WireExpr::ConstI64(_)
        | WireExpr::ConstF64(_)
        | WireExpr::ConstBool(_)
        | WireExpr::ConstUnit
        | WireExpr::StringLit(_) => {}
    }
}

// =========================================================================
// 1. SWM-045: AUTODIFF REMEDIATION TESTS
// =========================================================================

#[test]
fn test_swm_045_forward_mode_let_y_eq_x_sq_in_y_sq_debruijn_and_multiparam() {
    // 1A: De Bruijn parameter Var(0): f(x) = let y = x * x in y * y = x^4, f'(x) = 4 * x^3
    let func_db = WireFunc {
        name: "quartic_db".to_string(),
        params: vec!["x".to_string()],
        param_borrows: vec![false],
        ret_type: "f64".to_string(),
        effects: vec!["pure".to_string()],
        requires: vec![],
        ensures: vec![],
        body: WireExpr::Ret(Box::new(WireExpr::Let(
            Box::new(WireExpr::Mul(
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::Var(0)),
            )),
            Box::new(WireExpr::Mul(
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::Var(0)),
            )),
        ))),
    };

    let jvp_db = ForwardModeAd::differentiate(&func_db)
        .expect("JVP must succeed")
        .adjoint_func;
    assert_eq!(jvp_db.params.len(), 2, "Dual signature has [p_val, p_tan]");
    assert_debruijn_well_scoped(&jvp_db.body, jvp_db.params.len());

    // At x = 3.0, dx = 1.0: primal = 81.0, tangent = 4 * 27 = 108.0
    let (primal, tangent) = eval_dual_wire_func(&jvp_db, &[3.0, 1.0])
        .expect("Dual JVP evaluation must succeed without unbound Var");
    assert!((primal - 81.0).abs() < 1e-10, "Expected 81.0, got {primal}");
    assert!(
        (tangent - 108.0).abs() < 1e-10,
        "Expected 108.0, got {tangent}"
    );

    // At x = 2.5, dx = 2.0: primal = 39.0625, tangent = (4 * 15.625) * 2.0 = 125.0
    let (p2, t2) = eval_dual_wire_func(&jvp_db, &[2.5, 2.0]).unwrap();
    assert!((p2 - 39.0625).abs() < 1e-10);
    assert!((t2 - 125.0).abs() < 1e-10);

    // 1B: Multi-parameter de Bruijn ordering: f(a, b) = 2*a + 5*b
    // In AXIOM de Bruijn convention, params = [a, b] binds a -> Var(1), b -> Var(0).
    let func_two = WireFunc {
        name: "lin2".to_string(),
        params: vec!["a".to_string(), "b".to_string()],
        param_borrows: vec![false, false],
        ret_type: "f64".to_string(),
        effects: vec!["pure".to_string()],
        requires: vec![],
        ensures: vec![],
        body: WireExpr::Ret(Box::new(WireExpr::Add(
            Box::new(WireExpr::Mul(
                Box::new(WireExpr::ConstF64(2.0f64.to_bits())),
                Box::new(WireExpr::Var(1)),
            )),
            Box::new(WireExpr::Mul(
                Box::new(WireExpr::ConstF64(5.0f64.to_bits())),
                Box::new(WireExpr::Var(0)),
            )),
        ))),
    };
    let jvp_two = ForwardModeAd::differentiate(&func_two)
        .unwrap()
        .adjoint_func;
    assert_debruijn_well_scoped(&jvp_two.body, jvp_two.params.len());
    // Call args follow [a_val, a_tan, b_val, b_tan]
    let (p_a, df_da) = eval_dual_wire_func(&jvp_two, &[10.0, 1.0, 3.0, 0.0]).unwrap();
    let (p_b, df_db) = eval_dual_wire_func(&jvp_two, &[10.0, 0.0, 3.0, 1.0]).unwrap();
    assert!((p_a - 35.0).abs() < 1e-10 && (p_b - 35.0).abs() < 1e-10);
    assert!(
        (df_da - 2.0).abs() < 1e-10,
        "df/da must be 2.0, got {df_da}"
    );
    assert!(
        (df_db - 5.0).abs() < 1e-10,
        "df/db must be 5.0, got {df_db}"
    );
}

#[test]
fn test_swm_045_unary_neg_quotient_and_gamma_forward_and_reverse() {
    // Direct Unary("-"): g(x) = -x -> g'(x) = -1.0 (NOT +1.0!)
    let neg_fn = WireFunc {
        name: "neg_id".to_string(),
        params: vec!["x".to_string()],
        param_borrows: vec![false],
        ret_type: "f64".to_string(),
        effects: vec!["pure".to_string()],
        requires: vec![],
        ensures: vec![],
        body: WireExpr::Ret(Box::new(WireExpr::Unary(
            "-".to_string(),
            Box::new(WireExpr::Var(0)),
        ))),
    };
    let neg_jvp = ForwardModeAd::differentiate(&neg_fn).unwrap().adjoint_func;
    let (np, nt) = eval_dual_wire_func(&neg_jvp, &[7.0, 1.0]).unwrap();
    assert!((np - (-7.0)).abs() < 1e-12);
    assert!(
        (nt - (-1.0)).abs() < 1e-12,
        "Unary '-' tangent must be -1.0, got {nt}"
    );

    let neg_vjp = ReverseModeAd::differentiate(&neg_fn).unwrap().adjoint_func;
    assert_debruijn_well_scoped(&neg_vjp.body, neg_vjp.params.len());
    // VJP params: [x, d_out] = [7.0, 1.0] -> -1.0
    let nv = eval_scalar_wire_func(&neg_vjp, &[7.0, 1.0]).unwrap();
    assert!(
        (nv - (-1.0)).abs() < 1e-12,
        "Unary '-' cotangent must be -1.0, got {nv}"
    );

    // Piecewise Gamma + Quotient + Unary("-"):
    // f(x) = if x <= 0.0 then -(x * x) else (x + 1.0) / (x + 2.0)
    let piecewise = WireFunc {
        name: "piecewise_div_neg".to_string(),
        params: vec!["x".to_string()],
        param_borrows: vec![false],
        ret_type: "f64".to_string(),
        effects: vec!["pure".to_string()],
        requires: vec![],
        ensures: vec![],
        body: WireExpr::Ret(Box::new(WireExpr::Gamma(
            Box::new(WireExpr::Le(
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::ConstF64(0.0f64.to_bits())),
            )),
            Box::new(WireExpr::Unary(
                "-".to_string(),
                Box::new(WireExpr::Mul(
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::Var(0)),
                )),
            )),
            Box::new(WireExpr::Binary(
                "/".to_string(),
                Box::new(WireExpr::Add(
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::ConstF64(1.0f64.to_bits())),
                )),
                Box::new(WireExpr::Add(
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::ConstF64(2.0f64.to_bits())),
                )),
            )),
        ))),
    };

    let pw_jvp = ForwardModeAd::differentiate(&piecewise)
        .unwrap()
        .adjoint_func;
    let pw_vjp = ReverseModeAd::differentiate(&piecewise)
        .unwrap()
        .adjoint_func;
    assert_debruijn_well_scoped(&pw_jvp.body, pw_jvp.params.len());
    assert_debruijn_well_scoped(&pw_vjp.body, pw_vjp.params.len());

    // Branch 1: x = -3.0 <= 0 -> -(x^2) = -9.0, d/dx = -2x = 6.0
    let (p_neg, t_neg) = eval_dual_wire_func(&pw_jvp, &[-3.0, 1.0]).unwrap();
    let v_neg = eval_scalar_wire_func(&pw_vjp, &[-3.0, 1.0]).unwrap();
    assert!((p_neg - (-9.0)).abs() < 1e-10);
    assert!((t_neg - 6.0).abs() < 1e-10);
    assert!((v_neg - 6.0).abs() < 1e-10);

    // Branch 2: x = 3.0 > 0 -> (x+1)/(x+2) = 4/5 = 0.8, d/dx = 1/(x+2)^2 = 1/25 = 0.04
    let (p_pos, t_pos) = eval_dual_wire_func(&pw_jvp, &[3.0, 1.0]).unwrap();
    let v_pos = eval_scalar_wire_func(&pw_vjp, &[3.0, 1.0]).unwrap();
    let fd_rep = FiniteDifferenceVerifier::verify_scalar_function(
        |xs| (xs[0] + 1.0) / (xs[0] + 2.0),
        &[3.0],
        &[t_pos],
        FiniteDifferenceVerifier::DEFAULT_EPSILON,
        FiniteDifferenceVerifier::DEFAULT_TOLERANCE_F64,
    )
    .expect("Finite difference check must pass");
    assert!(fd_rep.passed);
    assert!((p_pos - 0.8).abs() < 1e-10);
    assert!((t_pos - 0.04).abs() < 1e-10);
    assert!((v_pos - 0.04).abs() < 1e-10);
}

#[test]
fn test_swm_045_non_differentiable_ops_rejected_and_vjp_let_reuse_well_scoped() {
    // Non-differentiable discrete op "%" must return Err(AdError::NonDifferentiableOp)
    let mod_fn = WireFunc {
        name: "discrete_mod".to_string(),
        params: vec!["x".to_string()],
        param_borrows: vec![false],
        ret_type: "f64".to_string(),
        effects: vec!["pure".to_string()],
        requires: vec![],
        ensures: vec![],
        body: WireExpr::Ret(Box::new(WireExpr::Binary(
            "%".to_string(),
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::ConstF64(2.0f64.to_bits())),
        ))),
    };
    assert!(matches!(
        ForwardModeAd::differentiate(&mod_fn),
        Err(AdError::NonDifferentiableOp { .. })
    ));
    assert!(matches!(
        ReverseModeAd::differentiate(&mod_fn),
        Err(AdError::NonDifferentiableOp { .. })
    ));

    // VJP on let-chained expression using FreeVar("x") AND de Bruijn Reuse tokens:
    // f(x) = let y = x * x in (y * x) + y = x^3 + x^2 -> f'(2.0) = 12 + 4 = 16.0
    let let_fn = WireFunc {
        name: "cubic_plus_sq".to_string(),
        params: vec!["x".to_string()],
        param_borrows: vec![false],
        ret_type: "f64".to_string(),
        effects: vec!["pure".to_string()],
        requires: vec![],
        ensures: vec![],
        body: WireExpr::Ret(Box::new(WireExpr::Let(
            Box::new(WireExpr::Mul(
                Box::new(WireExpr::FreeVar("x".to_string())),
                Box::new(WireExpr::FreeVar("x".to_string())),
            )),
            Box::new(WireExpr::Add(
                Box::new(WireExpr::Mul(
                    Box::new(WireExpr::Var(0)),
                    Box::new(WireExpr::FreeVar("x".to_string())),
                )),
                Box::new(WireExpr::Var(0)),
            )),
        ))),
    };
    let vjp = ReverseModeAd::differentiate(&let_fn).unwrap().adjoint_func;
    assert_debruijn_well_scoped(&vjp.body, vjp.params.len());

    let mut env = BTreeMap::new();
    env.insert("x".to_string(), 2.0);
    env.insert("d_out".to_string(), 1.0);
    let grad = eval_scalar_wire_expr(&vjp.body, &env).unwrap();
    assert!((grad - 16.0).abs() < 1e-10, "Expected 16.0, got {grad}");
}

// =========================================================================
// 2. SWM-046: HW.SPATIAL REMEDIATION TESTS
// =========================================================================

fn minimal_hw_circuit(name: &str) -> SpatialCircuit {
    SpatialCircuit {
        name: name.to_string(),
        ports: vec![
            HwPort {
                name: "clk".to_string(),
                direction: PortDirection::In,
                ty: HwType::Clock,
            },
            HwPort {
                name: "rst".to_string(),
                direction: PortDirection::In,
                ty: HwType::Reset,
            },
        ],
        registers: vec![],
        alus: vec![],
        stages: vec![],
    }
}

#[test]
fn test_swm_046_calyx_alu_primitives_and_single_done_driver() {
    let mut c = minimal_hw_circuit("calyx_ops_and_groups");
    c.ports.push(HwPort {
        name: "u_a".to_string(),
        direction: PortDirection::In,
        ty: HwType::Bits(16),
    });
    c.ports.push(HwPort {
        name: "u_b".to_string(),
        direction: PortDirection::In,
        ty: HwType::Bits(16),
    });
    c.ports.push(HwPort {
        name: "s_a".to_string(),
        direction: PortDirection::In,
        ty: HwType::SignedBits(16),
    });
    c.ports.push(HwPort {
        name: "s_b".to_string(),
        direction: PortDirection::In,
        ty: HwType::SignedBits(16),
    });
    c.ports.push(HwPort {
        name: "comb_out".to_string(),
        direction: PortDirection::Out,
        ty: HwType::Bool,
    });

    c.alus.extend([
        HwAlu {
            name: "u_shl".to_string(),
            op: AluOp::Shl,
            inputs: vec![Signal::Port("u_a".into()), Signal::Port("u_b".into())],
            out_ty: HwType::Bits(16),
        },
        HwAlu {
            name: "u_shr".to_string(),
            op: AluOp::Shr,
            inputs: vec![Signal::Port("u_a".into()), Signal::Port("u_b".into())],
            out_ty: HwType::Bits(16),
        },
        HwAlu {
            name: "s_shr".to_string(),
            op: AluOp::Shr,
            inputs: vec![Signal::Port("s_a".into()), Signal::Port("s_b".into())],
            out_ty: HwType::SignedBits(16),
        },
        HwAlu {
            name: "u_eq".to_string(),
            op: AluOp::Eq,
            inputs: vec![Signal::Port("u_a".into()), Signal::Port("u_b".into())],
            out_ty: HwType::Bool,
        },
        HwAlu {
            name: "u_lt".to_string(),
            op: AluOp::Lt,
            inputs: vec![Signal::Port("u_a".into()), Signal::Port("u_b".into())],
            out_ty: HwType::Bool,
        },
        HwAlu {
            name: "s_lt".to_string(),
            op: AluOp::Lt,
            inputs: vec![Signal::Port("s_a".into()), Signal::Port("s_b".into())],
            out_ty: HwType::Bool,
        },
    ]);

    c.registers.extend([
        HwReg {
            name: "r0".to_string(),
            ty: HwType::Bits(16),
            reset_val: 0,
            clk_port: "clk".to_string(),
            rst_port: "rst".to_string(),
            next_d: Signal::AluOut("u_shl".to_string()),
        },
        HwReg {
            name: "r1".to_string(),
            ty: HwType::SignedBits(16),
            reset_val: -5,
            clk_port: "clk".to_string(),
            rst_port: "rst".to_string(),
            next_d: Signal::AluOut("s_shr".to_string()),
        },
    ]);

    // Stage 0: purely combinational (0 registers written)
    c.stages.push(PipelineStage {
        stage_idx: 0,
        name: "comb_stage".to_string(),
        operations: vec![
            StageOp::ComputeAlu("u_eq".into()),
            StageOp::ComputeAlu("u_lt".into()),
            StageOp::ComputeAlu("s_lt".into()),
            StageOp::WritePort {
                port_name: "comb_out".into(),
                src: Signal::AluOut("s_lt".into()),
            },
        ],
    });
    // Stage 1: multi-register (2 registers written in parallel)
    c.stages.push(PipelineStage {
        stage_idx: 1,
        name: "multi_reg_stage".to_string(),
        operations: vec![
            StageOp::ComputeAlu("u_shl".into()),
            StageOp::ComputeAlu("u_shr".into()),
            StageOp::ComputeAlu("s_shr".into()),
            StageOp::WriteReg {
                reg_name: "r0".into(),
                src: Signal::AluOut("u_shl".into()),
            },
            StageOp::WriteReg {
                reg_name: "r1".into(),
                src: Signal::AluOut("s_shr".into()),
            },
        ],
    });

    let calyx = c.emit_calyx().expect("Calyx emission must succeed");
    assert!(calyx.contains("u_shl = std_lsh(16);"), "{calyx}");
    assert!(calyx.contains("u_shr = std_rsh(16);"), "{calyx}");
    assert!(calyx.contains("s_shr = std_srsh(16);"), "{calyx}");
    assert!(calyx.contains("u_eq = std_eq(16);"), "{calyx}");
    assert!(calyx.contains("u_lt = std_lt(16);"), "{calyx}");
    assert!(calyx.contains("s_lt = std_slt(16);"), "{calyx}");
    assert!(
        !calyx.contains("std_add"),
        "Must not fall back to std_add:\n{calyx}"
    );

    // Exactly ONE [done] driver per group
    assert_eq!(
        calyx.matches("comb_stage[done] =").count(),
        1,
        "Combinational group must emit exactly 1 [done] driver:\n{calyx}"
    );
    assert!(calyx.contains("comb_stage[done] = 1'd1;"), "{calyx}");
    assert_eq!(
        calyx.matches("multi_reg_stage[done] =").count(),
        1,
        "Multi-register group must emit exactly 1 [done] driver:\n{calyx}"
    );
    assert!(
        calyx.contains("multi_reg_stage[done] = (r0.done & r1.done) ? 1'd1;"),
        "{calyx}"
    );
}

#[test]
fn test_swm_046_systemverilog_write_port_signed_literals_and_signed_rtl_sim() {
    let mut c = minimal_hw_circuit("sv_and_signed_sim");
    c.ports.push(HwPort {
        name: "in_s".to_string(),
        direction: PortDirection::In,
        ty: HwType::SignedBits(8),
    });
    c.ports.push(HwPort {
        name: "lt_out".to_string(),
        direction: PortDirection::Out,
        ty: HwType::Bool,
    });
    c.ports.push(HwPort {
        name: "shr_out".to_string(),
        direction: PortDirection::Out,
        ty: HwType::SignedBits(8),
    });
    c.registers.push(HwReg {
        name: "neg_reg".to_string(),
        ty: HwType::SignedBits(8),
        reset_val: -5,
        clk_port: "clk".to_string(),
        rst_port: "rst".to_string(),
        next_d: Signal::AluOut("arith_shr".to_string()),
    });
    c.alus.push(HwAlu {
        name: "cmp_lt".to_string(),
        op: AluOp::Lt,
        inputs: vec![
            Signal::Port("in_s".into()),
            Signal::Const(-2, HwType::SignedBits(8)),
        ],
        out_ty: HwType::Bool,
    });
    c.alus.push(HwAlu {
        name: "arith_shr".to_string(),
        op: AluOp::Shr,
        inputs: vec![
            Signal::Port("in_s".into()),
            Signal::Const(1, HwType::SignedBits(8)),
        ],
        out_ty: HwType::SignedBits(8),
    });
    c.stages.push(PipelineStage {
        stage_idx: 0,
        name: "s0".to_string(),
        operations: vec![
            StageOp::ComputeAlu("cmp_lt".into()),
            StageOp::ComputeAlu("arith_shr".into()),
            StageOp::WritePort {
                port_name: "lt_out".into(),
                src: Signal::AluOut("cmp_lt".into()),
            },
            StageOp::WritePort {
                port_name: "shr_out".into(),
                src: Signal::AluOut("arith_shr".into()),
            },
            StageOp::WriteReg {
                reg_name: "neg_reg".into(),
                src: Signal::AluOut("arith_shr".into()),
            },
        ],
    });

    let sv = c
        .emit_systemverilog()
        .expect("SystemVerilog emission must succeed");
    assert!(
        sv.contains("neg_reg <= -8'sd5;"),
        "Negative signed reset literal must be valid Verilog (-8'sd5):\n{sv}"
    );
    assert!(
        sv.contains("-8'sd2"),
        "Negative signed const literal must be valid Verilog (-8'sd2):\n{sv}"
    );
    assert!(
        !sv.contains("sd-"),
        "Invalid 'sd-' literal syntax must never be emitted:\n{sv}"
    );
    assert!(
        sv.contains("assign lt_out = cmp_lt_out;")
            && sv.contains("assign shr_out = arith_shr_out;"),
        "WritePort must drive output ports in SystemVerilog:\n{sv}"
    );

    // RTL Simulator: pass 8-bit masked two's complement 0xFB (-5 in SignedBits(8)):
    // -5 < -2 == true (1), and -5 >>> 1 == -3
    let mut sim = RtlSimulator::new(c).expect("Simulator init");
    let mut inputs = HashMap::new();
    inputs.insert("rst".to_string(), 0);
    inputs.insert("in_s".to_string(), 0xFB);
    let out = sim.step(&inputs).expect("Sim step");
    assert_eq!(
        out.get("lt_out"),
        Some(&1),
        "Signed -5 < -2 must evaluate to 1"
    );
    assert_eq!(
        out.get("shr_out"),
        Some(&-3),
        "Signed -5 >>> 1 must sign-extend to -3"
    );
}

#[test]
fn test_swm_046_validation_rejects_zero_width_missing_alu_and_bad_arity() {
    // 1. Bits(0) and SignedBits(0) and Bits(65)
    for bad_ty in [HwType::Bits(0), HwType::SignedBits(0), HwType::Bits(65)] {
        let mut c = minimal_hw_circuit("bad_width");
        c.ports.push(HwPort {
            name: "p".to_string(),
            direction: PortDirection::In,
            ty: bad_ty,
        });
        assert!(matches!(c.validate(), Err(HwError::TypeMismatch { .. })));
    }

    // 2. StageOp::ComputeAlu referencing nonexistent ALU
    let mut c_missing = minimal_hw_circuit("missing_alu");
    c_missing.stages.push(PipelineStage {
        stage_idx: 0,
        name: "s0".to_string(),
        operations: vec![StageOp::ComputeAlu("ghost_alu".to_string())],
    });
    assert!(matches!(
        c_missing.validate(),
        Err(HwError::StructuralHazard(msg)) if msg.contains("ghost_alu")
    ));

    // 3. Binary ALU with 3 inputs (superfluous input must fail exact arity check)
    let mut c_arity = minimal_hw_circuit("bad_bin_arity");
    c_arity.alus.push(HwAlu {
        name: "add3".to_string(),
        op: AluOp::Add,
        inputs: vec![
            Signal::Const(1, HwType::Bits(8)),
            Signal::Const(2, HwType::Bits(8)),
            Signal::Const(3, HwType::Bits(8)),
        ],
        out_ty: HwType::Bits(8),
    });
    assert!(matches!(c_arity.validate(), Err(HwError::InvalidArity(_))));
}

// =========================================================================
// 3. SWM-047: INET.PARALLEL REMEDIATION TESTS
// =========================================================================

fn assert_no_dangling_wires(net: &InetGraph) {
    for (p, ep) in &net.wires {
        assert!(
            net.nodes.contains_key(&p.node),
            "Wire source {p:?} references deleted node"
        );
        match ep {
            WireEndpoint::Port(tp) => {
                assert!(
                    net.nodes.contains_key(&tp.node),
                    "Wire target {tp:?} from {p:?} references deleted node"
                );
                assert_eq!(net.wires.get(tp), Some(&WireEndpoint::Port(*p)));
            }
            WireEndpoint::Root(r) => {
                assert_eq!(net.roots[*r as usize], Some(RootTarget::Port(*p)));
            }
        }
    }
}

#[test]
fn test_swm_047_intra_pair_twisted_and_self_loop_annihilation_zero_dangling_nodes() {
    // Active Cons >< Cons pair where aux(a, 0) <-> aux(a, 1) and aux(b, 0) <-> Root(0), aux(b, 1) <-> Root(1).
    // Chasing across the deleted pair connects Root(0) -> aux(b,0) ~ aux(a,0) -> aux(a,1) ~ aux(b,1) -> Root(1).
    let mut net = InetGraph::new(2);
    let a = net.add_node(AgentKind::Cons);
    let b = net.add_node(AgentKind::Cons);
    net.connect_ports(Port::principal(a), Port::principal(b))
        .unwrap();
    net.connect_ports(Port::aux(a, 0), Port::aux(a, 1)).unwrap();
    net.connect_root(0, Port::aux(b, 0)).unwrap();
    net.connect_root(1, Port::aux(b, 1)).unwrap();

    net.reduce_parallel(4, 100).unwrap();
    assert_no_dangling_wires(&net);
    assert!(net.nodes.is_empty());
    assert!(net.wires.is_empty());
    assert_eq!(net.roots[0], Some(RootTarget::Root(1)));
    assert_eq!(net.roots[1], Some(RootTarget::Root(0)));

    // Closed internal loop: aux(a, 0) <-> aux(b, 0) and aux(a, 1) <-> aux(b, 1)
    let mut loop_net = InetGraph::new(0);
    let la = loop_net.add_node(AgentKind::Fan { tag: 7 });
    let lb = loop_net.add_node(AgentKind::Fan { tag: 7 });
    loop_net
        .connect_ports(Port::principal(la), Port::principal(lb))
        .unwrap();
    loop_net
        .connect_ports(Port::aux(la, 0), Port::aux(lb, 0))
        .unwrap();
    loop_net
        .connect_ports(Port::aux(la, 1), Port::aux(lb, 1))
        .unwrap();

    loop_net.reduce_parallel(2, 100).unwrap();
    assert_no_dangling_wires(&loop_net);
    assert!(loop_net.nodes.is_empty());
    assert!(loop_net.wires.is_empty());
}

#[test]
fn test_swm_047_zero_plus_y_between_two_roots_preserves_root_to_root_wire() {
    // 0 + y where y is Root(0) and result is Root(1):
    // Add(principal -> Zero, aux0 -> Root(0), aux1 -> Root(1))
    let mut net = InetGraph::new(2);
    let z = net.add_node(AgentKind::Zero);
    let add = net.add_node(AgentKind::Add);
    net.connect_ports(Port::principal(add), Port::principal(z))
        .unwrap();
    net.connect_root(0, Port::aux(add, 0)).unwrap();
    net.connect_root(1, Port::aux(add, 1)).unwrap();

    net.reduce_parallel(1, 50).unwrap();
    assert_no_dangling_wires(&net);
    assert_eq!(net.nodes.len(), 0);
    assert_eq!(
        net.roots[0],
        Some(RootTarget::Root(1)),
        "Reducing 0 + y between Root(0) and Root(1) must preserve pass-through wire"
    );
    assert_eq!(net.roots[1], Some(RootTarget::Root(0)));
}

#[test]
fn test_swm_047_disconnected_components_node_id_and_worker_count_confluence() {
    // Build two graphs with identical topology (2 floating irreducible components
    // + 2 root-anchored Peano reductions) but completely permuted NodeId allocation order.
    fn build_disconnected(flipped_ids: bool) -> InetGraph {
        let mut net = InetGraph::new(2);
        let add_peano_1_plus_1 = |g: &mut InetGraph, root_idx: u32| {
            let z1 = g.add_node(AgentKind::Zero);
            let s1 = g.add_node(AgentKind::Succ);
            g.connect_ports(Port::principal(z1), Port::aux(s1, 0)).unwrap();
            let z2 = g.add_node(AgentKind::Zero);
            let s2 = g.add_node(AgentKind::Succ);
            g.connect_ports(Port::principal(z2), Port::aux(s2, 0)).unwrap();
            let add = g.add_node(AgentKind::Add);
            g.connect_ports(Port::principal(add), Port::principal(s1))
                .unwrap();
            g.connect_ports(Port::aux(add, 0), Port::principal(s2))
                .unwrap();
            g.connect_root(root_idx, Port::aux(add, 1)).unwrap();
        };
        let add_floating_component_a = |g: &mut InetGraph| {
            let z = g.add_node(AgentKind::Zero);
            let s = g.add_node(AgentKind::Succ);
            let z_cap = g.add_node(AgentKind::Zero);
            let c = g.add_node(AgentKind::Cons);
            g.connect_ports(Port::principal(z), Port::aux(s, 0)).unwrap();
            g.connect_ports(Port::principal(s), Port::aux(c, 0)).unwrap();
            g.connect_ports(Port::principal(z_cap), Port::aux(c, 1))
                .unwrap();
        };
        let add_floating_component_b = |g: &mut InetGraph| {
            let f = g.add_node(AgentKind::Fan { tag: 42 });
            let z1 = g.add_node(AgentKind::Zero);
            let z2 = g.add_node(AgentKind::Zero);
            g.connect_ports(Port::principal(z1), Port::aux(f, 0))
                .unwrap();
            g.connect_ports(Port::principal(z2), Port::aux(f, 1))
                .unwrap();
        };

        if !flipped_ids {
            add_floating_component_a(&mut net);
            add_peano_1_plus_1(&mut net, 0);
            add_floating_component_b(&mut net);
            add_peano_1_plus_1(&mut net, 1);
        } else {
            net.next_node_id = 500;
            add_peano_1_plus_1(&mut net, 1);
            add_floating_component_b(&mut net);
            add_peano_1_plus_1(&mut net, 0);
            add_floating_component_a(&mut net);
        }
        net
    }

    let mut base = build_disconnected(false);
    base.reduce_parallel(1, 200).unwrap();
    let expected_digest = base.canonical_digest();

    for threads in [1, 2, 3, 4, 8, 16, 32, 64] {
        let mut g_norm = build_disconnected(false);
        let mut g_flip = build_disconnected(true);
        g_norm.reduce_parallel(threads, 200).unwrap();
        g_flip.reduce_parallel(threads, 200).unwrap();
        assert_no_dangling_wires(&g_norm);
        assert_no_dangling_wires(&g_flip);
        assert_eq!(
            g_norm.canonical_digest(),
            expected_digest,
            "Digest diverged at {threads} threads (normal IDs)"
        );
        assert_eq!(
            g_flip.canonical_digest(),
            expected_digest,
            "Digest diverged at {threads} threads (permuted IDs)"
        );
    }
}

// =========================================================================
// 4. SWM-057: TENSOR & PROB REMEDIATION TESTS
// =========================================================================

#[test]
fn test_swm_057_shape_verifier_rejects_contradictory_constraints_and_declares_constraint_vars() {
    let mut verifier = ShapeVerifier::new().expect("Z3 driver must initialize");

    // 1. Contradictory constraints (GHOST_K == 4 && GHOST_K == 8) on an INVALID MatMul([2, 3], [5, 7])
    let bad_kernel = TensorKernel {
        name: "contradictory_vacuous_trap".to_string(),
        operations: vec![TensorOp::MatMul {
            lhs: VerifiedTensorType::new(vec![DimExpr::lit(2), DimExpr::lit(3)], ElemKind::F32),
            rhs: VerifiedTensorType::new(vec![DimExpr::lit(5), DimExpr::lit(7)], ElemKind::F32),
        }],
        constraints: vec![
            DimConstraint::Eq(DimExpr::sym("GHOST_K"), DimExpr::lit(4)),
            DimConstraint::Eq(DimExpr::sym("GHOST_K"), DimExpr::lit(8)),
        ],
    };

    let err = verifier
        .verify_kernel(&bad_kernel)
        .expect_err("Contradictory constraints must fail closed, never vacuously pass");
    assert!(
        matches!(err, ShapeError::ShapeMismatch(_)),
        "Expected ShapeMismatch on contradictory constraints, got {err:?}"
    );

    // 2. Valid kernel with an extra constraint-only symbol `AUX_DIM`
    let valid_kernel = TensorKernel {
        name: "constraint_only_var_declared".to_string(),
        operations: vec![TensorOp::MatMul {
            lhs: VerifiedTensorType::new(
                vec![DimExpr::sym("M"), DimExpr::sym("K")],
                ElemKind::F32,
            ),
            rhs: VerifiedTensorType::new(
                vec![DimExpr::sym("K"), DimExpr::sym("N")],
                ElemKind::F32,
            ),
        }],
        constraints: vec![
            DimConstraint::Eq(DimExpr::sym("K"), DimExpr::sym("AUX_DIM")),
            DimConstraint::Ge(DimExpr::sym("AUX_DIM"), DimExpr::lit(16)),
        ],
    };
    let report = verifier
        .verify_kernel(&valid_kernel)
        .expect("Constraint-only symbol AUX_DIM must be declared and satisfiable");
    assert_eq!(report.discharged_obligations.len(), 1);
}

#[test]
fn test_swm_057_dim_expr_max_one_simplification_preserves_zero_capable_exprs() {
    let mod_expr = DimExpr::Mod(Box::new(DimExpr::sym("X")), Box::new(DimExpr::lit(2)));
    let max_mod = DimExpr::max(DimExpr::lit(1), mod_expr.clone()).simplify();
    assert_eq!(
        max_mod,
        DimExpr::max(DimExpr::lit(1), mod_expr),
        "Max(1, Mod(X, 2)) must not simplify to Mod(X, 2)"
    );

    let div_expr = DimExpr::Div(Box::new(DimExpr::sym("X")), Box::new(DimExpr::lit(2)));
    let max_div = DimExpr::max(DimExpr::lit(1), div_expr.clone()).simplify();
    assert_eq!(
        max_div,
        DimExpr::max(DimExpr::lit(1), div_expr),
        "Max(1, Div(X, 2)) must not simplify to Div(X, 2)"
    );

    let prod_mod = DimExpr::mul(
        DimExpr::Mod(Box::new(DimExpr::sym("X")), Box::new(DimExpr::lit(2))),
        DimExpr::sym("Y"),
    );
    let max_prod = DimExpr::max(DimExpr::lit(1), prod_mod.clone()).simplify();
    assert_eq!(max_prod, DimExpr::max(DimExpr::lit(1), prod_mod));

    assert_eq!(
        DimExpr::max(DimExpr::lit(1), DimExpr::sym("X")).simplify(),
        DimExpr::sym("X")
    );
}

#[test]
fn test_swm_057_strided_dense_tensor_add_and_softmax_f32_and_f64() {
    // Transposed 3x2 view sharing original [1..=6] backing buffer: strides = [1, 3]
    let view_f32 = DenseTensor::<f32> {
        shape: vec![3, 2],
        strides: vec![1, 3],
        data: vec![1.0, 2.0, 3.0, 4.0, 5.0, 6.0],
    };
    let contig_ref_f32 =
        DenseTensor::<f32>::from_vec(vec![3, 2], vec![1.0, 4.0, 2.0, 5.0, 3.0, 6.0]).unwrap();
    let rhs_f32 =
        DenseTensor::<f32>::from_vec(vec![3, 2], vec![10.0, 20.0, 30.0, 40.0, 50.0, 60.0]).unwrap();

    let sum_view = view_f32.add(&rhs_f32).unwrap();
    let sum_expected = contig_ref_f32.add(&rhs_f32).unwrap();
    assert_eq!(sum_view.data, sum_expected.data);

    for axis in [0, 1] {
        let sm_view = view_f32.softmax(axis).unwrap();
        let sm_ref = contig_ref_f32.softmax(axis).unwrap();
        for (a, b) in sm_view.data.iter().zip(&sm_ref.data) {
            assert!(
                (a - b).abs() < 1e-6,
                "f32 strided softmax(axis={axis}) mismatch: {sm_view:?} vs {sm_ref:?}"
            );
        }
    }

    // Padded/sliced non-contiguous f64 view:
    let view_f64 = DenseTensor::<f64> {
        shape: vec![2, 2],
        strides: vec![4, 2],
        data: vec![1.0, 999.0, 3.0, 999.0, 2.0, 999.0, 4.0, 999.0],
    };
    let contig_ref_f64 = DenseTensor::<f64>::from_vec(vec![2, 2], vec![1.0, 3.0, 2.0, 4.0]).unwrap();
    assert_eq!(
        view_f64.add(&contig_ref_f64).unwrap().data,
        vec![2.0, 6.0, 4.0, 8.0]
    );
    for axis in [0, 1] {
        let sm_v = view_f64.softmax(axis).unwrap();
        let sm_r = contig_ref_f64.softmax(axis).unwrap();
        for (a, b) in sm_v.data.iter().zip(&sm_r.data) {
            assert!((a - b).abs() < 1e-12);
        }
    }

    // Out-of-bounds custom strides fail closed with EvalError::IndexOutOfBounds
    let bad_stride = DenseTensor::<f32> {
        shape: vec![2, 2],
        strides: vec![10, 1],
        data: vec![1.0, 2.0, 3.0, 4.0],
    };
    assert!(matches!(
        bad_stride.get(&[1, 0]),
        Err(EvalError::IndexOutOfBounds { .. })
    ));
    assert!(matches!(
        bad_stride.softmax(0),
        Err(EvalError::IndexOutOfBounds { .. })
    ));
}

#[test]
fn test_swm_057_prob_normal_dist_and_mcmc_reject_invalid_sigma() {
    for bad_sigma in [0.0, -1.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert!(
            matches!(
                NormalDist::new(0.0, bad_sigma),
                Err(ProbError::InvalidParameters(_))
            ),
            "NormalDist::new must reject sigma = {bad_sigma}"
        );

        let rng = RngToken::from_seed(42);
        let gas = GasToken::new(10_000);
        let res = MetropolisHastingsMcmc::sample_normal_mean(
            &[1.0, 2.0],
            0.0,
            1.0,
            bad_sigma,
            0.5,
            10,
            gas,
            rng,
        );
        assert!(
            matches!(res, Err(ProbError::InvalidParameters(_))),
            "MCMC sample_normal_mean must reject likelihood_sigma = {bad_sigma}"
        );
    }

    assert!(matches!(
        NormalDist::new(f64::NAN, 1.0),
        Err(ProbError::InvalidParameters(_))
    ));
}
