#![forbid(unsafe_code)]

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_verify::error::{
    ERR_EFFECT_ROW_VIOLATION, ERR_MISSING_CAPABILITY, ERR_NON_TERMINATING_PURE_FN,
};
use axiom_verify::tier0::{
    CapabilityChecker, EffectChecker, SmtTotalityChecker, StandardCapabilityChecker,
    StandardEffectChecker, Tier0Checker, TotalityChecker,
};

fn create_module(funcs: Vec<WireFunc>) -> WireModule {
    WireModule {
        hash: [0u8; 32],
        decls: funcs.into_iter().map(WireDecl::Func).collect(),
    }
}

// =========================================================================
// Category 1: Adversarial Effect Bypass Attacks
// =========================================================================

#[test]
fn test_adversarial_nested_call_disguising_io_effect() {
    // Attack: f_top is declared pure.
    // f_top calls f_mid.
    // f_mid calls f_bot.
    // f_bot performs unannotated IO dialect call.
    let f_bot = WireFunc::new(
        "f_bot",
        vec!["u64".into()],
        "unit",
        vec!["pure".into()], // Lies about purity!
        WireExpr::DialectOp {
            dialect: "io".into(),
            op: "print".into(),
            args: vec![WireExpr::Var(0)],
            attrs: vec![],
        },
    );

    let f_mid = WireFunc::new(
        "f_mid",
        vec!["u64".into()],
        "unit",
        vec!["pure".into()],
        WireExpr::Call("f_bot".into(), vec![WireExpr::Var(0)]),
    );

    let f_top = WireFunc::new(
        "f_top",
        vec!["u64".into()],
        "unit",
        vec!["pure".into()],
        WireExpr::Call("f_mid".into(), vec![WireExpr::Var(0)]),
    );

    let module = create_module(vec![f_bot, f_mid, f_top]);
    let tier0 = Tier0Checker::new();
    let err = tier0
        .verify_module(&module, None)
        .expect_err("Deeply nested disguised IO must be caught and rejected");

    assert_eq!(err.error_code(), ERR_EFFECT_ROW_VIOLATION);
}

#[test]
fn test_adversarial_nested_call_disguising_fs_in_let_binding() {
    // Attack: Disguise an undeclared fs operation inside an ignored let-binding
    let body = WireExpr::Let(
        Box::new(WireExpr::DialectOp {
            dialect: "fs".into(),
            op: "read".into(),
            args: vec![WireExpr::ConstU64(1)],
            attrs: vec![],
        }),
        Box::new(WireExpr::ConstU64(42)),
    );

    let func = WireFunc::new(
        "disguised_let",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        body,
    );

    let module = create_module(vec![func]);
    let effect_checker = StandardEffectChecker::new();
    let err = effect_checker
        .check_effects(&module)
        .expect_err("Fs operation inside let-binding value must be detected");

    assert_eq!(err.error_code(), ERR_EFFECT_ROW_VIOLATION);
}

#[test]
fn test_adversarial_region_alloc_escaping_to_unscoped_region() {
    // Attack: Code opens RegionScope for 'r1', but allocates into 'r2' (unscoped region)
    let body = WireExpr::RegionScope(
        "r1".into(),
        Box::new(WireExpr::Block(vec![
            WireExpr::RegionAlloc("r2".into(), "Cell".into(), vec![WireExpr::ConstU64(10)]),
            WireExpr::ConstU64(42),
        ])),
    );

    let func = WireFunc::new(
        "escaping_region_alloc",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        body,
    );

    let module = create_module(vec![func]);
    let effect_checker = StandardEffectChecker::new();
    let err = effect_checker
        .check_effects(&module)
        .expect_err("Allocation in unscoped 'r2' must NOT be discharged by RegionScope('r1')");

    assert_eq!(err.error_code(), ERR_EFFECT_ROW_VIOLATION);
}

#[test]
fn test_adversarial_region_alloc_outside_any_region_scope() {
    // Attack: Direct RegionAlloc without any enclosing RegionScope
    let body = WireExpr::RegionAlloc("r_global".into(), "Cell".into(), vec![WireExpr::ConstU64(1)]);
    let func = WireFunc::new(
        "naked_region_alloc",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        body,
    );

    let module = create_module(vec![func]);
    let effect_checker = StandardEffectChecker::new();
    let err = effect_checker
        .check_effects(&module)
        .expect_err("Naked RegionAlloc in pure function must be rejected");

    assert_eq!(err.error_code(), ERR_EFFECT_ROW_VIOLATION);
}

#[test]
fn test_adversarial_dialect_op_network_in_pure_function() {
    // Attack: Network connect op in pure function
    let body = WireExpr::DialectOp {
        dialect: "net".into(),
        op: "connect".into(),
        args: vec![WireExpr::ConstU64(8080)],
        attrs: vec![],
    };
    let func = WireFunc::new(
        "sneaky_net",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        body,
    );

    let module = create_module(vec![func]);
    let effect_checker = StandardEffectChecker::new();
    let err = effect_checker
        .check_effects(&module)
        .expect_err("Network dialect op must violate purity");

    assert_eq!(err.error_code(), ERR_EFFECT_ROW_VIOLATION);
}

#[test]
fn test_adversarial_division_in_pure_function_rejected_with_e0301() {
    // Attack: Division '/' in pure function introduces partiality / div effect
    let body = WireExpr::Binary(
        "/".into(),
        Box::new(WireExpr::Var(0)),
        Box::new(WireExpr::ConstU64(2)),
    );
    let func = WireFunc::new(
        "div_pure",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        body,
    );
    let module = create_module(vec![func]);
    let effect_checker = StandardEffectChecker::new();
    let err = effect_checker
        .check_effects(&module)
        .expect_err("Division requires 'div' effect and cannot be in pure function");
    assert_eq!(err.error_code(), ERR_EFFECT_ROW_VIOLATION);
}

// =========================================================================
// Category 2: Adversarial Capability Forgery Attacks
// =========================================================================

#[test]
fn test_adversarial_dummy_string_param_cannot_authorize_fs() {
    // Attack: Pass dummy string parameter "cap: string" hoping to bypass capability check
    let func = WireFunc::new(
        "forge_cap_dummy_string",
        vec!["string".into()],
        "u64",
        vec!["fs".into()],
        WireExpr::ConstU64(0),
    );

    let module = create_module(vec![func]);
    let cap_checker = StandardCapabilityChecker::new();
    let err = cap_checker
        .check_capabilities(&module, None)
        .expect_err("Dummy string parameter must NOT authorize Cap<fs>");

    assert_eq!(err.error_code(), ERR_MISSING_CAPABILITY);
}

#[test]
fn test_adversarial_forged_cap_token_name_cannot_authorize_io() {
    // Attack: Pass a parameter named "CapFake" or "CapHacker"
    let func = WireFunc::new(
        "forge_cap_fake",
        vec!["CapFake".into()],
        "u64",
        vec!["io".into()],
        WireExpr::ConstU64(0),
    );

    let module = create_module(vec![func]);
    let cap_checker = StandardCapabilityChecker::new();
    let err = cap_checker
        .check_capabilities(&module, None)
        .expect_err("CapFake must NOT authorize Io");

    assert_eq!(err.error_code(), ERR_MISSING_CAPABILITY);
}

#[test]
fn test_adversarial_mismatched_capability_cannot_authorize_foreign_effect() {
    // Attack: Holds Cap<fs>, attempts to invoke net effect
    let func = WireFunc::new(
        "cap_cross_talk",
        vec!["Cap<\"fs\">".into()],
        "u64",
        vec!["net".into()],
        WireExpr::ConstU64(0),
    );

    let module = create_module(vec![func]);
    let cap_checker = StandardCapabilityChecker::new();
    let err = cap_checker
        .check_capabilities(&module, None)
        .expect_err("Cap<fs> must NOT authorize net effect");

    assert_eq!(err.error_code(), ERR_MISSING_CAPABILITY);
}

#[test]
fn test_adversarial_fine_grained_cap_cannot_authorize_coarse_or_other_subcap() {
    // Attack 1: Cap<"fs.read"> cannot authorize fs.write
    let func_write = WireFunc::new(
        "subcap_write",
        vec!["Cap<\"fs.read\">".into()],
        "u64",
        vec!["fs.write".into()],
        WireExpr::ConstU64(0),
    );

    let module1 = create_module(vec![func_write]);
    let cap_checker = StandardCapabilityChecker::new();
    let err1 = cap_checker
        .check_capabilities(&module1, None)
        .expect_err("Cap<fs.read> must NOT authorize fs.write");
    assert_eq!(err1.error_code(), ERR_MISSING_CAPABILITY);

    // Attack 2: Cap<"fs.read"> cannot authorize coarse fs
    let func_coarse = WireFunc::new(
        "subcap_coarse",
        vec!["Cap<\"fs.read\">".into()],
        "u64",
        vec!["fs".into()],
        WireExpr::ConstU64(0),
    );

    let module2 = create_module(vec![func_coarse]);
    let err2 = cap_checker
        .check_capabilities(&module2, None)
        .expect_err("Cap<fs.read> must NOT authorize coarse fs");
    assert_eq!(err2.error_code(), ERR_MISSING_CAPABILITY);
}

#[test]
fn test_adversarial_undeclared_ambient_capability_access_rejected() {
    // Attack: Attempt to execute privileged ffi effect with no cap and manifest_allowed = None
    let func = WireFunc::new(
        "ambient_ffi",
        vec!["u64".into()],
        "u64",
        vec!["ffi".into()],
        WireExpr::ConstU64(0),
    );

    let module = create_module(vec![func]);
    let cap_checker = StandardCapabilityChecker::new();
    let err = cap_checker
        .check_capabilities(&module, None)
        .expect_err("Ambient capability access without manifest grant must fail");

    assert_eq!(err.error_code(), ERR_MISSING_CAPABILITY);
}

#[test]
fn test_adversarial_manifest_partial_grant_cannot_authorize_unlisted_effect() {
    // Attack: Manifest only authorizes ["fs"], function requests "net"
    let func = WireFunc::new(
        "net_unlisted",
        vec!["u64".into()],
        "u64",
        vec!["net".into()],
        WireExpr::ConstU64(0),
    );

    let module = create_module(vec![func]);
    let cap_checker = StandardCapabilityChecker::new();
    let manifest_grants = vec!["fs".to_string()];
    let err = cap_checker
        .check_capabilities(&module, Some(&manifest_grants))
        .expect_err("Manifest with ['fs'] must NOT authorize 'net'");

    assert_eq!(err.error_code(), ERR_MISSING_CAPABILITY);
}

// =========================================================================
// Category 3: Adversarial Totality Stress & Soundness Attacks
// =========================================================================

#[test]
fn test_adversarial_deeply_nested_ast_does_not_overflow_stack() {
    // Construct deeply nested AST of 500 levels
    let mut expr = WireExpr::ConstU64(0);
    for i in 0..500 {
        expr = WireExpr::Gamma(
            Box::new(WireExpr::Le(
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::ConstU64(i)),
            )),
            Box::new(WireExpr::ConstU64(i)),
            Box::new(expr),
        );
    }

    let func = WireFunc::new(
        "deeply_nested",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        expr,
    );

    let module = create_module(vec![func]);
    let tier0 = Tier0Checker::new();
    let report = tier0
        .verify_module(&module, None)
        .expect("500-level nested AST must be verified without stack overflow");

    assert_eq!(report.status, "PASSED");
}

#[test]
fn test_adversarial_mutual_recursion_cycle_detection() {
    // Attack: Two pure functions mutually recursing infinitely
    // ping(n) -> pong(n)
    // pong(n) -> ping(n)
    let ping = WireFunc::new(
        "ping",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        WireExpr::Call("pong".into(), vec![WireExpr::Var(0)]),
    );

    let pong = WireFunc::new(
        "pong",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        WireExpr::Call("ping".into(), vec![WireExpr::Var(0)]),
    );

    let module = create_module(vec![ping, pong]);
    let checker = SmtTotalityChecker::new();
    let err = checker.check_totality(&module).expect_err(
        "CRITICAL SOUNDNESS BUG: Mutual recursion cycle between pure functions was not detected and falsely certified as TriviallyTotalAcyclic"
    );
    assert_eq!(err.error_code(), ERR_NON_TERMINATING_PURE_FN);
}

#[test]
fn test_adversarial_non_well_founded_metric_zero_subtraction() {
    // Attack: f(n) = if n <= 0 then 0 else f(n - 0)
    // Argument is (n - 0), which does NOT strictly decrease!
    let cond = WireExpr::Le(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstU64(0)));
    let then_b = WireExpr::ConstU64(0);
    let else_b = WireExpr::Call(
        "infinite_zero_sub".into(),
        vec![WireExpr::Sub(
            Box::new(WireExpr::Var(0)),
            Box::new(WireExpr::ConstU64(0)),
        )],
    );

    let body = WireExpr::Gamma(Box::new(cond), Box::new(then_b), Box::new(else_b));
    let func = WireFunc::new(
        "infinite_zero_sub",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        body,
    );

    let module = create_module(vec![func]);
    let checker = SmtTotalityChecker::new();
    let err = checker.check_totality(&module).expect_err(
        "CRITICAL SOUNDNESS BUG: Non-decreasing recursion f(n - 0) was falsely certified as ProvenTotalWithMetric"
    );
    assert_eq!(err.error_code(), ERR_NON_TERMINATING_PURE_FN);
}

#[test]
fn test_adversarial_reversed_subtraction_metric() {
    // Attack: f(n) = if n <= 0 then 0 else f(0 - n)
    // Argument is (0 - n), which does NOT strictly decrease well-foundedly!
    let cond = WireExpr::Le(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstU64(0)));
    let then_b = WireExpr::ConstU64(0);
    let else_b = WireExpr::Call(
        "reversed_sub".into(),
        vec![WireExpr::Sub(
            Box::new(WireExpr::ConstU64(0)),
            Box::new(WireExpr::Var(0)),
        )],
    );

    let body = WireExpr::Gamma(Box::new(cond), Box::new(then_b), Box::new(else_b));
    let func = WireFunc::new(
        "reversed_sub",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        body,
    );

    let module = create_module(vec![func]);
    let checker = SmtTotalityChecker::new();
    let err = checker.check_totality(&module).expect_err(
        "CRITICAL SOUNDNESS BUG: Reversed non-well-founded subtraction f(0 - n) was falsely certified as ProvenTotalWithMetric"
    );
    assert_eq!(err.error_code(), ERR_NON_TERMINATING_PURE_FN);
}

#[test]
fn test_adversarial_branching_recursion_with_divergent_arm() {
    // Attack: f(n) = if n <= 0 then 0 else f(n - 1) + f(n + 1)
    // One branch decreases, but the other branch diverges!
    let cond = WireExpr::Le(Box::new(WireExpr::Var(0)), Box::new(WireExpr::ConstU64(0)));
    let then_b = WireExpr::ConstU64(0);
    let else_b = WireExpr::Add(
        Box::new(WireExpr::Call(
            "branching_divergence".into(),
            vec![WireExpr::Sub(
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::ConstU64(1)),
            )],
        )),
        Box::new(WireExpr::Call(
            "branching_divergence".into(),
            vec![WireExpr::Add(
                Box::new(WireExpr::Var(0)),
                Box::new(WireExpr::ConstU64(1)),
            )],
        )),
    );

    let body = WireExpr::Gamma(Box::new(cond), Box::new(then_b), Box::new(else_b));
    let func = WireFunc::new(
        "branching_divergence",
        vec!["u64".into()],
        "u64",
        vec!["pure".into()],
        body,
    );

    let module = create_module(vec![func]);
    let checker = SmtTotalityChecker::new();
    let err = checker.check_totality(&module).expect_err(
        "CRITICAL SOUNDNESS BUG: Divergent recursive arm f(n + 1) was ignored and falsely certified as ProvenTotalWithMetric"
    );
    assert_eq!(err.error_code(), ERR_NON_TERMINATING_PURE_FN);
}


