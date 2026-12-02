#![forbid(unsafe_code)]

//! AXIOM `v7.0` Verification Tower Integration Tests (`crates/axiom-verify`).
//!
//! Verifies:
//! - Tier 0: All 7 WASI 0.2 intrinsics enforce exact effect rows (`E0301`) and unforgeable
//!   `Cap<"...">` capability tokens (`E0302`); pure `Vec<T>`/`Str` ops pass `[pure]`.
//! - Tier 1: Z3 `QF_AUFBV` symbolic modeling of `Vec<T>` `(arr, len, cap)` and `Str`
//!   `(bytes, len, utf8_valid)` axioms (push growth + frame preservation, OOB rejection,
//!   `vec_clear`/`vec_reserve`/`vec_pop`/`vec_as_slice`, `str_concat` length sum,
//!   `str_slice` bounds & length, `str_byte_at` OOB, `str_eq`/`str_starts_with`/etc.).
//! - Tier 3 + Frozen `axiom-tcb`: Signed Edinburgh LF Hoare bundles over `Vec<T>`/`Str`/WASI
//!   verify under unmodified `axiom_tcb::verify_bundle`, and unauthorized WASI capabilities
//!   (direct or transitive) fail closed with `TcbError::CapabilityEscalation`.

use axiom_codec::{monomorphize_surface_module, parse_surface, surface_to_wire, WireModule};
use axiom_verify::{
    BundleBuilder, KeyPair, ManifestParams, SmtSort, SmtVerdict, SymFormula, SymTerm,
    SymbolicStrState, SymbolicVecState, Tier0Checker, Tier1Engine, VerificationError, Z3Config,
    Z3ProcessDriver, ERR_BUFFER_OUT_OF_BOUNDS,
};

fn parse_to_wire(src: &str) -> WireModule {
    let ast = parse_surface(src).unwrap_or_else(|e| panic!("surface parse failed: {e:?}\n{src}"));
    let mono = monomorphize_surface_module(&ast)
        .unwrap_or_else(|e| panic!("monomorphize failed: {e:?}\n{src}"));
    surface_to_wire(&mono).unwrap_or_else(|e| panic!("surface_to_wire failed: {e:?}\n{src}"))
}

// ============================================================================
// Tier 0: WASI 0.2 Effects & Unforgeable Capability Tokens
// ============================================================================

#[test]
fn test_v70_tier0_all_seven_wasi_intrinsics_authorized_pass() {
    let src = r#"
mod v70_wasi_ok
type Result<T, E> = Ok { val: T } | Err { err: E }

fn do_fs_read(c: Cap<"fs.read">, p: Str) -> Result<Str, u64> with [fs.read] {
    fs_read_str(c, p)
}

fn do_fs_write(c: Cap<"fs.write">, p: Str, d: Str) -> Result<u64, u64> with [fs.write] {
    fs_write_str(c, p, d)
}

fn do_http_get(c: Cap<"net.http">, url: Str) -> Result<Str, u64> with [net.http] {
    http_get(c, url)
}

fn do_http_post(c: Cap<"net.http">, url: Str, body: Str) -> Result<Str, u64> with [net.http] {
    http_post(c, url, body)
}

fn do_io_print(c: Cap<"io">, msg: Str) -> u64 with [io] {
    io_print(c, msg)
}

fn do_io_read_line(c: Cap<"io">) -> Result<Str, u64> with [io] {
    io_read_line(c)
}

fn do_clock(c: Cap<"clock">) -> u64 with [clock] {
    clock_now_ms(c)
}
"#;
    let wire = parse_to_wire(src);
    let checker = Tier0Checker::new();
    let allowed = vec![
        "fs.read".to_string(),
        "fs.write".to_string(),
        "net.http".to_string(),
        "io".to_string(),
        "clock".to_string(),
    ];
    let report = checker
        .verify_module(&wire, Some(&allowed))
        .expect("all 7 WASI intrinsics with matching effects and Cap<...> must pass Tier 0");
    assert_eq!(report.status, "PASSED");
    assert_eq!(report.effect_summary.functions.len(), 7);
    assert_eq!(report.capability_summary.functions.len(), 7);
}

#[test]
fn test_v70_tier0_wasi_missing_effect_rejected_e0301() {
    let cases = [
        (
            "fs_read_str",
            r#"
mod m
type Result<T, E> = Ok { val: T } | Err { err: E }
fn f(c: Cap<"fs.read">, p: Str) -> Result<Str, u64> with [pure] { fs_read_str(c, p) }
"#,
        ),
        (
            "fs_write_str",
            r#"
mod m
type Result<T, E> = Ok { val: T } | Err { err: E }
fn f(c: Cap<"fs.write">, p: Str, d: Str) -> Result<u64, u64> with [pure] { fs_write_str(c, p, d) }
"#,
        ),
        (
            "http_get",
            r#"
mod m
type Result<T, E> = Ok { val: T } | Err { err: E }
fn f(c: Cap<"net.http">, u: Str) -> Result<Str, u64> with [pure] { http_get(c, u) }
"#,
        ),
        (
            "http_post",
            r#"
mod m
type Result<T, E> = Ok { val: T } | Err { err: E }
fn f(c: Cap<"net.http">, u: Str, b: Str) -> Result<Str, u64> with [pure] { http_post(c, u, b) }
"#,
        ),
        (
            "io_print",
            r#"
mod m
fn f(c: Cap<"io">, s: Str) -> u64 with [pure] { io_print(c, s) }
"#,
        ),
        (
            "io_read_line",
            r#"
mod m
type Result<T, E> = Ok { val: T } | Err { err: E }
fn f(c: Cap<"io">) -> Result<Str, u64> with [pure] { io_read_line(c) }
"#,
        ),
        (
            "clock_now_ms",
            r#"
mod m
fn f(c: Cap<"clock">) -> u64 with [pure] { clock_now_ms(c) }
"#,
        ),
    ];

    let checker = Tier0Checker::new();
    for (name, src) in cases {
        let wire = parse_to_wire(src);
        let err = checker
            .verify_module(&wire, None)
            .expect_err(&format!("{name} inside [pure] must fail Tier 0"));
        assert!(
            matches!(err, VerificationError::EffectRowViolation { .. }),
            "expected E0301 EffectRowViolation for {name}, got: {err:?}"
        );
    }
}

#[test]
fn test_v70_tier0_wasi_forged_or_mismatched_capability_rejected_e0302() {
    // 1. Wrong capability token (`Cap<"io">` passed to `fs_read_str`)
    let wrong_cap_src = r#"
mod m
type Result<T, E> = Ok { val: T } | Err { err: E }
fn f(c: Cap<"io">, p: Str) -> Result<Str, u64> with [fs.read] {
    fs_read_str(c, p)
}
"#;
    let wire = parse_to_wire(wrong_cap_src);
    let err = Tier0Checker::new()
        .verify_module(&wire, None)
        .expect_err("mismatched Cap token must fail with E0302");
    assert!(
        matches!(err, VerificationError::MissingCapability { .. }),
        "expected E0302 MissingCapability, got: {err:?}"
    );

    // 2. Forged scalar `u64` passed as capability argument to `http_get`
    let forged_scalar_src = r#"
mod m
type Result<T, E> = Ok { val: T } | Err { err: E }
fn f(fake: u64, url: Str) -> Result<Str, u64> with [net.http] {
    http_get(fake, url)
}
"#;
    let wire2 = parse_to_wire(forged_scalar_src);
    let err2 = Tier0Checker::new()
        .verify_module(&wire2, None)
        .expect_err("forged scalar capability must fail with E0302");
    assert!(
        matches!(err2, VerificationError::MissingCapability { .. }),
        "expected E0302 MissingCapability, got: {err2:?}"
    );

    // 3. Valid signature/token, but manifest denies `"net.http"`
    let manifest_deny_src = r#"
mod m
type Result<T, E> = Ok { val: T } | Err { err: E }
fn f(c: Cap<"net.http">, url: Str) -> Result<Str, u64> with [net.http] {
    http_get(c, url)
}
"#;
    let wire3 = parse_to_wire(manifest_deny_src);
    let manifest_caps = vec!["io".to_string(), "clock".to_string()];
    let err3 = Tier0Checker::new()
        .verify_module(&wire3, Some(&manifest_caps))
        .expect_err("manifest denying net.http must fail with E0302");
    assert!(
        matches!(err3, VerificationError::MissingCapability { .. }),
        "expected E0302 MissingCapability when manifest denies capability, got: {err3:?}"
    );
}

#[test]
fn test_v70_tier0_pure_vec_and_str_pass_without_capabilities() {
    let src = r#"
mod v70_pure_collections
fn pure_vec_str(x: u64) -> u64 with [pure] {
    let mut v: Vec<u64> = vec_new<u64>(4)
    let _p = vec_push(v, x)
    let s = str_concat("val=", str_from_u64(vec_get(v, 0)))
    str_len(s)
}
"#;
    let wire = parse_to_wire(src);
    let empty_caps: Vec<String> = Vec::new();
    let report = Tier0Checker::new()
        .verify_module(&wire, Some(&empty_caps))
        .expect("pure Vec/Str function must pass Tier 0 with zero manifest capabilities");
    assert_eq!(report.status, "PASSED");
    assert_eq!(report.effect_summary.functions.len(), 1);
}

// ============================================================================
// Tier 1: Z3 QF_AUFBV Symbolic Vec<T> & Str Axioms
// ============================================================================

#[test]
fn test_v70_tier1_vec_new_push_frame_and_bounds() {
    let src = r#"
mod v70_vec_verified

fn vec_new_post(c: u64) -> u64 with [pure]
    req c <= 1024
    ens ret == c
{
    let v: Vec<u64> = vec_new<u64>(c)
    vec_cap(v) + vec_len(v)
}

fn vec_push_frame_preserve(a: u64, b: u64) -> u64 with [pure]
    req a <= 1000 && b <= 1000
    ens ret == a + b
{
    let mut v: Vec<u64> = vec_new<u64>(4)
    let _p1 = vec_push(v, a)
    let _p2 = vec_push(v, b)
    vec_get(v, 0) + vec_get(v, 1)
}

fn vec_set_and_slice_view(x: u64, y: u64) -> u64 with [pure]
    req x <= 500 && y <= 500
    ens ret == y + 2
{
    let mut v: Vec<u64> = vec_new<u64>(2)
    let _p1 = vec_push(v, x)
    let _p2 = vec_push(v, x)
    let _s0 = vec_set(v, 0, y)
    let sl = vec_as_slice(v)
    slice_get_u64(sl, 0) + slice_len(sl)
}

fn vec_clear_and_reserve(v: mut Vec<u64>, extra: u64) -> u64 with [pure]
    req extra <= 128
    ens ret >= extra
{
    let _c = vec_clear(v)
    let cap = vec_reserve(v, extra)
    cap
}
"#;
    let wire = parse_to_wire(src);
    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 driver must initialize");
    let report = engine
        .verify_module(&wire)
        .expect("verified Vec<T> functions must pass Tier 1 Z3");
    assert_eq!(report.status, "PASSED", "unexpected Tier 1 report: {report:#?}");
    assert_eq!(report.functions.len(), 4);
}

#[test]
fn test_v70_tier1_vec_oob_rejected_with_e0209_counterexample() {
    let src = r#"
mod v70_vec_oob

fn bad_vec_get(idx: u64) -> u64 with [pure]
    req idx <= 2
{
    let mut v: Vec<u64> = vec_new<u64>(4)
    let _p1 = vec_push(v, 11)
    let _p2 = vec_push(v, 22)
    vec_get(v, idx)
}
"#;
    let wire = parse_to_wire(src);
    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 driver must initialize");
    let report = engine
        .verify_module(&wire)
        .expect("Z3 execution must complete with structured counterexample");
    assert_eq!(report.status, "FAILED", "vec_get OOB must FAIL Tier 1");
    let fn_rep = report
        .functions
        .get("bad_vec_get")
        .expect("bad_vec_get report");
    assert!(!fn_rep.is_verified);
    let ce = fn_rep
        .counterexample
        .as_ref()
        .expect("OOB counterexample must be synthesized");
    assert_eq!(ce.error_code, ERR_BUFFER_OUT_OF_BOUNDS);
    assert!(ce.violated_clause.contains("vec_get"));
}

#[test]
fn test_v70_tier1_str_axioms_verified_and_oob_rejected() {
    let valid_src = r#"
mod v70_str_verified

fn str_concat_len_sum(a: Str, b: Str) -> u64 with [pure]
    ens ret == str_len(a) + str_len(b)
{
    let c = str_concat(a, b)
    str_len(c)
}

fn str_slice_len_exact(s: Str, lo: u64, hi: u64) -> u64 with [pure]
    req lo <= hi && hi <= str_len(s)
    ens ret == hi - lo
{
    let sub = str_slice(s, lo, hi)
    str_len(sub)
}

fn str_literal_byte_zero() -> u64 with [pure]
    ens ret == 65
{
    let s = "AXIOM"
    str_byte_at(s, 0)
}
"#;
    let wire = parse_to_wire(valid_src);
    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 driver must initialize");
    let report = engine
        .verify_module(&wire)
        .expect("verified Str axioms must pass Tier 1 Z3");
    assert_eq!(report.status, "PASSED", "unexpected Str Tier 1 report: {report:#?}");
    assert_eq!(report.functions.len(), 3);

    // OOB str_slice must be rejected
    let oob_src = r#"
mod v70_str_oob

fn bad_slice(s: Str, hi: u64) -> Str with [pure]
    req hi <= str_len(s) + 1
{
    str_slice(s, 0, hi)
}
"#;
    let wire_oob = parse_to_wire(oob_src);
    let oob_report = engine
        .verify_module(&wire_oob)
        .expect("Z3 execution must complete with structured counterexample");
    assert_eq!(oob_report.status, "FAILED", "str_slice OOB must FAIL Tier 1");
    let fn_rep = oob_report
        .functions
        .get("bad_slice")
        .expect("bad_slice report");
    assert!(!fn_rep.is_verified);
    let ce = fn_rep
        .counterexample
        .as_ref()
        .expect("str_slice OOB counterexample must be synthesized");
    assert_eq!(ce.error_code, ERR_BUFFER_OUT_OF_BOUNDS);
    assert!(ce.violated_clause.contains("str_slice"));
}

#[test]
fn test_v70_tier1_symbolic_vec_and_str_state_direct_smt_checks() {
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must initialize");

    // 1. SymbolicVecState push + frame preservation in QF_AUFBV
    let mut v_decls: Vec<(String, SmtSort)> = Vec::new();
    let v0 = SymbolicVecState::vec_new("arr0", "u64", SymTerm::ConstBv(0, 64), &mut v_decls);
    let v1 = v0.vec_push(SymTerm::ConstBv(42, 64));
    let v2 = v1.vec_push(SymTerm::ConstBv(99, 64));
    let goal = SymFormula::Eq(v2.vec_get(SymTerm::ConstBv(0, 64)), SymTerm::ConstBv(42, 64))
        .and(SymFormula::Eq(
            v2.vec_get(SymTerm::ConstBv(1, 64)),
            SymTerm::ConstBv(99, 64),
        ))
        .and(SymFormula::Eq(v2.len.clone(), SymTerm::ConstBv(2, 64)))
        .and(SymFormula::Ge(
            SymTerm::FuncApp("__bv64_unsigned".into(), vec![v2.cap.clone()], SmtSort::BitVec(64)),
            v2.len.clone(),
        ));
    let verdict =
        SymbolicStrState::check_validity(&mut prover, "vec_push_frame", &v_decls, SymFormula::True, goal)
            .expect("Z3 QF_AUFBV query must succeed");
    assert_eq!(verdict, SmtVerdict::Unsat);

    // 2. SymbolicStrState concat + slice validity check
    let mut s_decls: Vec<(String, SmtSort)> = Vec::new();
    let (a, inv_a) = SymbolicStrState::symbolic_param("a", 16 * 1024 * 1024, &mut s_decls);
    let (b, inv_b) = SymbolicStrState::symbolic_param("b", 16 * 1024 * 1024, &mut s_decls);
    let c = a.str_concat(&b);
    let premise = inv_a.and(inv_b);
    let str_goal = SymFormula::Eq(
        c.len.clone(),
        SymTerm::Add(Box::new(a.len.clone()), Box::new(b.len.clone())),
    )
    .and(SymFormula::Eq(c.utf8_valid.clone(), SymTerm::ConstBool(true)));
    let s_verdict =
        SymbolicStrState::check_validity(&mut prover, "str_concat_len", &s_decls, premise, str_goal)
            .expect("SymbolicStrState check_validity must succeed");
    assert_eq!(s_verdict, SmtVerdict::Unsat);
}

// ============================================================================
// Tier 3: Edinburgh LF Proofs & Frozen `axiom-tcb` Capability Enforcement
// ============================================================================

#[test]
fn test_v70_tier3_vec_str_wasi_signed_bundle_verified_by_frozen_tcb() {
    let src = r#"
mod v70_tcb_verified

fn pure_vec_sum(x: u64) -> u64 with [pure]
    req x <= 100
    ens ret == x + 1
{
    let mut v: Vec<u64> = vec_new<u64>(4)
    let _p = vec_push(v, x)
    vec_get(v, 0) + vec_len(v)
}

fn log_clock(c_clk: Cap<"clock">, c_io: Cap<"io">) -> u64 with [clock, io]
    ens ret == ret
{
    let ts = clock_now_ms(c_clk)
    let msg = str_concat("ts=", str_from_u64(ts))
    let _n = io_print(c_io, msg)
    ts
}
"#;
    let wire = parse_to_wire(src);
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must initialize");
    let kp = KeyPair::from_seed([0x70; 32]);
    let params = ManifestParams {
        manifest_id: Some("v70_tcb_verified_bundle".to_string()),
        allowed_capabilities: vec!["clock".to_string(), "io".to_string()],
        ..Default::default()
    };

    let bundle =
        BundleBuilder::prove_and_build_tier3_module_bundle(&mut prover, &wire, &kp, Some(params))
            .expect("Tier 3 Vec/Str/WASI bundle must verify under frozen axiom-tcb");

    assert!(
        bundle.wire_module.observed_effects.contains(&"clock".to_string())
            && bundle.wire_module.observed_effects.contains(&"io".to_string()),
        "observed_effects must include both 'clock' and 'io': {:?}",
        bundle.wire_module.observed_effects
    );

    let bundle_json = serde_json::to_string(&bundle).expect("bundle JSON serialization");
    let tcb_report = axiom_tcb::verify_bundle(&bundle_json)
        .expect("unmodified frozen axiom-tcb::verify_bundle must verify v7.0 Tier 3 bundle");
    assert_eq!(tcb_report.status, "VERIFIED");
}

#[test]
fn test_v70_tier3_frozen_tcb_rejects_unauthorized_wasi_capability_escalation() {
    // Transitive WASI call: `outer_fetch` calls `inner_fetch` which calls `http_get` (`net.http`).
    let src = r#"
mod v70_tcb_escalation
type Result<T, E> = Ok { val: T } | Err { err: E }

fn inner_fetch(c: Cap<"net.http">, url: Str) -> Result<Str, u64> with [net.http] {
    http_get(c, url)
}

fn outer_fetch(c: Cap<"net.http">) -> Result<Str, u64> with [net.http] {
    inner_fetch(c, "http://127.0.0.1:8080/health")
}
"#;
    let wire = parse_to_wire(src);
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must initialize");
    let kp = KeyPair::from_seed([0x71; 32]);

    // Manifest only grants `"io"`, omitting `"net.http"` -> unmodified `axiom-tcb` MUST reject!
    let unauthorized_params = ManifestParams {
        manifest_id: Some("v70_escalation_denied".to_string()),
        allowed_capabilities: vec!["io".to_string()],
        ..Default::default()
    };
    let err = BundleBuilder::prove_and_build_tier3_module_bundle(
        &mut prover,
        &wire,
        &kp,
        Some(unauthorized_params),
    )
    .expect_err("unmodified axiom-tcb MUST reject unauthorized net.http capability");

    match err {
        VerificationError::Tier3ProofFailure { reason, .. } => {
            assert!(
                reason.contains("net.http")
                    && (reason.contains("Capability escalation") || reason.contains("Unauthorized")),
                "expected TCB CapabilityEscalation mentioning 'net.http', got: {reason}"
            );
        }
        other => panic!("expected Tier3ProofFailure wrapping CapabilityEscalation, got: {other:?}"),
    }
}

#[test]
fn test_v70_tier1_ret_in_str_and_vec_ensures_and_rejected_in_requires() {
    let valid_src = r#"
mod v70_ret_ensures

fn ok_str_slice(s: Str, lo: u64, hi: u64) -> Str with [pure]
    req lo <= hi
    req hi <= str_len(s)
    ens str_len(ret) == hi - lo
{
    str_slice(s, lo, hi)
}

fn ok_str_concat_eq(a: Str, b: Str) -> Str with [pure]
    ens str_eq(ret, str_concat(a, b))
    ens str_len(ret) == str_len(a) + str_len(b)
{
    str_concat(a, b)
}

fn ok_vec_builder(a: u64, b: u64) -> Vec<u64> with [pure]
    ens vec_len(ret) == 2
    ens vec_get(ret, 0) == a
    ens vec_get(ret, 1) == b
{
    let mut v: Vec<u64> = vec_new<u64>(4)
    let _p1 = vec_push(v, a)
    let _p2 = vec_push(v, b)
    v
}
"#;
    let wire = parse_to_wire(valid_src);
    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 driver must initialize");
    let report = engine
        .verify_module(&wire)
        .expect("ens str_len(ret), ens str_eq(ret, ...), ens vec_len(ret) must verify cleanly");
    assert_eq!(report.status, "PASSED", "unexpected report: {report:#?}");
    assert_eq!(report.functions.len(), 3);

    // 1. Frontend rejects `ret` in `req` (`E0103_UNDEFINED_IDENTIFIER`), AND
    // 2. Tier 1 VCgen defense-in-depth rejects crafted WireModules with `FreeVar("ret")` in `req`
    //    for both `str_len(ret) > 0` and `str_eq(ret, s)`.
    use axiom_codec::{WireDecl, WireExpr, WireFunc};

    let mut bad_req_len_fn = WireFunc::new(
        "bad_req_str_len_ret",
        vec!["Str".into()],
        "Str",
        vec!["pure".into()],
        WireExpr::Var(0),
    );
    bad_req_len_fn.requires = vec![WireExpr::Binary(
        ">".into(),
        Box::new(WireExpr::Call(
            "str_len".into(),
            vec![WireExpr::FreeVar("ret".into())],
        )),
        Box::new(WireExpr::ConstU64(0)),
    )];
    let err_len = engine
        .verify_module(&WireModule {
            hash: [0x72; 32],
            decls: vec![WireDecl::Func(bad_req_len_fn)],
        })
        .expect_err("WireModule req str_len(ret) > 0 must be rejected by VCgen");
    let msg_len = format!("{err_len:?}");
    assert!(
        msg_len.contains("only permitted inside ensures"),
        "expected ret-in-req rejection for str_len(ret), got: {msg_len}"
    );

    let mut bad_req_eq_fn = WireFunc::new(
        "bad_req_str_eq_ret",
        vec!["Str".into()],
        "Str",
        vec!["pure".into()],
        WireExpr::Var(0),
    );
    bad_req_eq_fn.requires = vec![WireExpr::Call(
        "str_eq".into(),
        vec![WireExpr::FreeVar("ret".into()), WireExpr::Var(0)],
    )];
    let err_eq = engine
        .verify_module(&WireModule {
            hash: [0x73; 32],
            decls: vec![WireDecl::Func(bad_req_eq_fn)],
        })
        .expect_err("WireModule req str_eq(ret, s) must be rejected by VCgen");
    let msg_eq = format!("{err_eq:?}");
    assert!(
        msg_eq.contains("only permitted inside ensures"),
        "expected ret-in-req rejection for str_eq(ret, s), got: {msg_eq}"
    );
}

#[test]
fn test_v70_tier0_pure_theta_loop_mut_vec_push_and_str_verifies_and_non_terminating_fails_e0303() {
    // 1. Terminating [pure] loops mutating `mut Vec<u64>` via `vec_push` / `vec_set` and `mut Str`
    //    via `str_concat` must preserve composite descriptors across `mut_positions` and PASS Tier 0.
    let valid_src = r#"
mod v70_pure_vec_str_loops

fn pure_vec_push_loop(v: Vec<u64>, threshold: u64) -> Vec<u64> with [pure] {
    let n = vec_len(v)
    let mut out: Vec<u64> = vec_new<u64>(n)
    if n == 0 then {
        out
    } else {
        let _done = loop(i = 0; i < n; let x = vec_get(v, i);
            let _step = if x >= threshold then {
                vec_push(out, x)
            } else {
                0
            };
            i + 1)
        out
    }
}

fn pure_vec_append_loop(dst: mut Vec<u64>, src: Vec<u64>) -> u64 with [pure] {
    let m = vec_len(src)
    let _cap = vec_reserve(dst, m)
    if m == 0 then {
        vec_len(dst)
    } else {
        let _done = loop(i = 0; i < m; let _p = vec_push(dst, vec_get(src, i)); i + 1)
        vec_len(dst)
    }
}

fn pure_mut_str_loop(n: u64) -> Str with [pure]
    req n <= 8
{
    let mut acc: Str = ""
    let _done = loop(i = 0; i < n; acc = str_concat(acc, "a"); i + 1)
    acc
}
"#;
    let wire = parse_to_wire(valid_src);
    let report = Tier0Checker::new()
        .verify_module(&wire, None)
        .expect("[pure] loops mutating Vec<u64> and Str must pass Tier 0 totality");
    assert_eq!(report.status, "PASSED");
    assert_eq!(report.totality_summary.functions.len(), 3);

    // 2. Non-terminating [pure] loop calling `vec_push` with stationary index MUST fail with E0303.
    let non_term_src = r#"
mod v70_non_term_vec_loop

fn bad_infinite_vec_push(v: Vec<u64>) -> Vec<u64> with [pure] {
    let n = vec_len(v)
    let mut out: Vec<u64> = vec_new<u64>(4)
    if n == 0 then {
        out
    } else {
        let _done = loop(i = 0; i < n; let _p = vec_push(out, i); i)
        out
    }
}
"#;
    let bad_wire = parse_to_wire(non_term_src);
    let err = Tier0Checker::new()
        .verify_module(&bad_wire, None)
        .expect_err("non-terminating [pure] vec_push loop must fail Tier 0 with E0303");
    assert!(
        matches!(err, VerificationError::NonTerminatingPureFn { .. }),
        "expected E0303 NonTerminatingPureFn, got: {err:?}"
    );
    let err_msg = format!("{err:?}");
    assert!(
        !err_msg.contains("expected Vec<T> descriptor"),
        "E0303 must be due to non-termination, not a clobbered Vec<T> descriptor: {err_msg}"
    );
}

#[test]
fn test_v70_tier0_pure_theta_loop_guarded_by_str_eq_and_str_find_string_literals_verifies() {
    // Regression test for `__v70_sym_strlit_*` / array-sorted havoc vars in Tier 0 totality SMT
    // scripts: `[pure]` loops guarded by `str_eq(seg, "..")` and `str_find(s, "\"")` must declare
    // every referenced SMT constant/array cleanly with zero Z3 crashes (`E0320`).
    let src = r#"
mod v70_pure_strlit_guarded_loops
type Option<T> = None | Some { val: T }

fn pure_validate_path_seg(seg: Str) -> bool with [pure] {
    let n = str_len(seg)
    if n == 0 || str_eq(seg, ".") || str_eq(seg, "..") then {
        false
    } else {
        let has_dotdot = match str_find(seg, "..") {
            case None => false,
            case Some { val: _p } => true,
        }
        if has_dotdot then {
            false
        } else {
            loop(i = 0, ok = true; i < n && ok; i + 1, str_byte_at(seg, i) >= 32)
        }
    }
}

fn pure_find_quote_and_scan(json: Str) -> u64 with [pure] {
    let n = str_len(json)
    if n == 0 then {
        0
    } else {
        match str_find(json, "\"") {
            case None => 0,
            case Some { val: pos } => if pos + 1 > n then {
                0
            } else {
                loop(i = pos + 1; i < n && str_byte_at(json, i) != 34; i + 1)
            },
        }
    }
}
"#;
    let wire = parse_to_wire(src);
    let report = Tier0Checker::new()
        .verify_module(&wire, None)
        .expect("[pure] loops guarded by str_eq/str_find on string literals must pass Tier 0 with 0 Z3 errors");
    assert_eq!(report.status, "PASSED");
    assert_eq!(report.totality_summary.functions.len(), 2);
}

#[test]
fn test_v70_tier1_user_callee_returning_str_and_vec_propagates_descriptors_and_ensures() {
    let src = r#"
mod v70_user_callee_str_vec

fn shrink_str(s: Str) -> Str with [pure]
    ens str_len(ret) <= str_len(s)
{
    let n = str_len(s)
    if n == 0 then {
        str_slice(s, 0, 0)
    } else {
        str_slice(s, 0, n - 1)
    }
}

fn caller_uses_str_callee_ens(s: Str) -> u64 with [pure]
    ens ret <= str_len(s)
{
    let t1 = shrink_str(s)
    let t2 = shrink_str(t1)
    str_len(t2)
}

fn keep_head_vec(v: Vec<u64>) -> Vec<u64> with [pure]
    ens vec_len(ret) <= vec_len(v)
{
    let n = vec_len(v)
    let mut out = vec_new<u64>(1)
    if n == 0 then {
        out
    } else {
        let _p = vec_push(out, vec_get(v, 0))
        out
    }
}

fn caller_uses_vec_callee_ens(v: Vec<u64>) -> u64 with [pure]
    ens ret <= vec_len(v)
{
    let h = keep_head_vec(v)
    vec_len(h)
}
"#;
    let wire = parse_to_wire(src);
    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 driver must initialize");
    let report = engine
        .verify_module(&wire)
        .expect("user callees returning Str/Vec<T> must propagate composite descriptors and ens");
    assert_eq!(
        report.status, "PASSED",
        "unexpected Tier 1 report: {report:#?}"
    );
    assert_eq!(report.functions.len(), 4);
}

#[test]
fn test_v70_tier1_user_callee_mut_vec_param_updates_caller_state_and_preserves_non_resizing_len() {
    let src = r#"
mod v70_user_callee_mut_vec

fn push_one(dst: mut Vec<u64>, x: u64) -> u64 with [pure]
    ens vec_len(dst) >= 1
    ens ret == vec_len(dst)
{
    vec_push(dst, x)
}

fn caller_observes_mut_vec_push_ens(x: u64) -> u64 with [pure]
    ens ret >= 1
{
    let mut v = vec_new<u64>(2)
    let _n = push_one(v, x)
    vec_len(v)
}

fn swap_first_two(v: mut Vec<u64>) -> u64 with [pure]
    ens ret == vec_len(v)
{
    let n = vec_len(v)
    if n < 2 then {
        n
    } else {
        let a = vec_get(v, 0)
        let b = vec_get(v, 1)
        let _w0 = vec_set(v, 0, b)
        let _w1 = vec_set(v, 1, a)
        n
    }
}

fn caller_bounds_safe_after_in_place_mut_vec(v: mut Vec<u64>) -> u64 with [pure]
    req vec_len(v) >= 2
    ens ret == vec_len(v)
{
    let n1 = swap_first_two(v)
    let _x = vec_get(v, 0)
    let _y = vec_get(v, 1)
    n1
}

type Packet = {
    label: Str,
    nums: Vec<u64>,
}

fn make_packet(s: Str, v: Vec<u64>) -> Packet with [pure]
    ens str_len(ret.label) == str_len(s)
    ens vec_len(ret.nums) == vec_len(v)
{
    Packet { label: s, nums: v }
}

fn caller_struct_with_str_vec_fields(s: Str, v: Vec<u64>) -> u64 with [pure]
    ens ret == str_len(s) + vec_len(v)
{
    let p = make_packet(s, v)
    str_len(p.label) + vec_len(p.nums)
}
"#;
    let wire = parse_to_wire(src);
    let mut engine = Tier1Engine::new(Z3Config::default()).expect("Z3 driver must initialize");
    let report = engine
        .verify_module(&wire)
        .expect("mut Vec<T> user callees and struct Str/Vec<T> fields must verify cleanly");
    assert_eq!(
        report.status, "PASSED",
        "unexpected Tier 1 report: {report:#?}"
    );
    assert_eq!(report.functions.len(), 6);
}

#[test]
fn test_v70_tier1_result_str_err_equality_and_tier0_callee_ens_theta_progress() {
    let src = r#"
mod v70_result_str_and_theta_callee_ens
type Result<T, E> = Ok { val: T } | Err { err: E }

fn guarded_http(c: Cap<"net.http">, url: Str) -> Result<Str, u64> with [net.http]
    ens str_len(url) != 0 || ret == Err { err: 9 }
{
    if str_len(url) == 0 then {
        Err { err: 9 }
    } else {
        http_get(c, url)
    }
}

fn find_delim(s: Str, start: u64) -> u64 with [pure]
    req start <= str_len(s)
    ens ret >= start
    ens ret <= str_len(s)
{
    let n = str_len(s)
    let p = loop(i = start; i < n && str_byte_at(s, i) != 10; i + 1)
    if p >= start && p <= n then { p } else { n }
}

fn count_lines_via_callee_ens(s: Str) -> u64 with [pure]
    ens str_len(s) != 0 || ret == 0
{
    let n = str_len(s)
    if n == 0 then {
        0
    } else {
        loop(
            pos = 0, lines = 0;
            pos < n;
            let end_p = find_delim(s, pos)
            if end_p < n then { end_p + 1 } else { n },
            let end_p = find_delim(s, pos)
            if end_p < n then { lines + 1 } else { lines }
        )
    }
}
"#;
    let wire = parse_to_wire(src);
    let t0 = Tier0Checker::new()
        .verify_module(&wire, None)
        .expect("Tier 0 must prove pure theta progress via callee ens");
    assert_eq!(t0.status, "PASSED");
    let mut t1 = Tier1Engine::new(Z3Config::default()).expect("Z3 driver must initialize");
    let r1 = t1
        .verify_module(&wire)
        .expect("Tier 1 must verify Result<Str, u64> Err equality without undeclared Str field constants");
    assert_eq!(r1.status, "PASSED", "unexpected Tier 1 report: {r1:#?}");
    assert_eq!(r1.functions.len(), 3);
}

#[test]
fn test_v70_tier3_theta_loop_calling_contracted_helper_and_ctor_verifies_under_frozen_tcb() {
    let src = r#"
mod v70_tier3_theta_contracted_helper

type BytePair = {
    idx: u64,
    byte: u64,
}

fn is_ascii_ws(b: u64) -> bool with [pure]
    ens ret == (b == 32 || b == 9 || b == 10 || b == 13)
{
    b == 32 || b == 9 || b == 10 || b == 13
}

fn trim_leading_ws_len(s: Str) -> u64 with [pure]
    ens ret <= str_len(s)
{
    let n = str_len(s)
    let start = loop(i = 0; i < n && is_ascii_ws(str_byte_at(s, i));
        let _pair = BytePair { idx: i, byte: str_byte_at(s, i) }
        if is_ascii_ws(_pair.byte) then { i + 1 } else { i + 1 })
    if start <= n then { n - start } else { 0 }
}
"#;
    let wire = parse_to_wire(src);
    let mut prover = Z3ProcessDriver::new(Z3Config::default()).expect("Z3 driver must initialize");
    let kp = KeyPair::from_seed([0x74; 32]);
    let params = ManifestParams {
        manifest_id: Some("v70_tier3_theta_contracted_helper".to_string()),
        allowed_capabilities: vec![],
        ..Default::default()
    };

    let bundle =
        BundleBuilder::prove_and_build_tier3_module_bundle(&mut prover, &wire, &kp, Some(params))
            .expect("Tier 3 PCC must verify core.theta loops calling contracted helpers in cond/step");

    let bundle_json = serde_json::to_string(&bundle).expect("bundle JSON serialization");
    let tcb_report = axiom_tcb::verify_bundle(&bundle_json)
        .expect("unmodified frozen axiom-tcb::verify_bundle must verify theta-loop bundle");
    assert_eq!(tcb_report.status, "VERIFIED");
}
