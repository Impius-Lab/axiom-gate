#![forbid(unsafe_code)]

//! Empirical Adversarial Stress Test Suite: REV-BCK-004
//! Benchmark Loop & Verification SLA Hardening in `BundleBuilder::build_signed_tier3_bundle`.
//!
//! Objectives:
//! 1. Stress-test across various values of `max_verification_latency_us`:
//!    `None`, `Some(100)`, `Some(1500)`, `Some(5000)`, `Some(20_000)`.
//! 2. Confirm that when the SLA cannot be met (e.g. `Some(10)` μs, `Some(1)` μs, `Some(0)` μs),
//!    it properly executes all 50 iterations and returns `VerificationLatencyExceeded`.
//! 3. Confirm that when the SLA can be met, it breaks as soon as `min_elapsed <= max_sla_us` and succeeds.
//! 4. Confirm timing differential between early break (1 iteration) and SLA exhaustion (50 iterations).
//! 5. Stress concurrent execution across multiple threads under contention.
//! 6. Confirm failure handling when TCB returns an error or non-verified status.

use std::sync::Arc;
use std::thread;
use std::time::Instant;

use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_tcb::lf::syntax::Term;
use axiom_verify::error::VerificationError;
use axiom_verify::tier3::{BundleBuilder, KeyPair, LfProofEmitter, ManifestParams};

/// Helper to parse elapsed_us and limit_us from VerificationLatencyExceeded error string:
/// "Tier 3 bundle verification SLA exceeded: took {elapsed} μs (limit {limit} μs)"
fn parse_latency_error(reason: &str) -> (u64, u64) {
    let prefix = "Tier 3 bundle verification SLA exceeded: took ";
    assert!(reason.starts_with(prefix), "Reason '{reason}' must start with expected prefix");
    let rest = &reason[prefix.len()..];
    let parts: Vec<&str> = rest.split(" μs (limit ").collect();
    assert_eq!(parts.len(), 2, "Reason format unexpected: {reason}");
    let elapsed: u64 = parts[0].parse().expect("Failed to parse elapsed_us");
    let limit_part = parts[1].trim_end_matches(" μs)");
    let limit: u64 = limit_part.parse().expect("Failed to parse limit_us");
    (elapsed, limit)
}

/// Helper to create a valid, minimal function, wire module, keypair, and proof certificate.
fn create_test_fixture() -> (WireModule, KeyPair, axiom_tcb::bundle::ProofCertificate) {
    let ret_var = WireExpr::FreeVar("ret".into());
    let ens = WireExpr::Eq(Box::new(ret_var), Box::new(WireExpr::ConstI64(42)));

    let func = WireFunc::new(
        "stress_target",
        vec![],
        "i64",
        vec!["pure".into()],
        WireExpr::ConstI64(42),
    )
    .with_contracts(vec![], vec![], vec![ens]);

    let cert = LfProofEmitter::emit_function_proof_verified(&func)
        .expect("Proof emission for constant return must succeed");

    let module = WireModule {
        hash: [0x55; 32],
        decls: vec![WireDecl::Func(func)],
    };

    let keypair = KeyPair::from_seed([0x99; 32]);
    (module, keypair, cert)
}

#[test]
fn test_sla_stress_matrix_various_latencies() {
    let (module, keypair, cert) = create_test_fixture();

    // 1. None: Uses default SLA (10_000 μs debug, 1500 μs release)
    {
        let params = ManifestParams {
            manifest_id: Some("sla_none".into()),
            max_gas_limit: Some(100_000),
            allowed_capabilities: vec![],
            resource_bounds: None,
            max_verification_latency_us: None,
        };
        let res = BundleBuilder::build_signed_tier3_bundle(
            &module,
            &keypair,
            Some(params),
            cert.clone(),
        );
        assert!(res.is_ok(), "Default SLA (None) must succeed: {:?}", res.err());
    }

    // 2. Some(20_000): Generous SLA (20 ms)
    {
        let params = ManifestParams {
            manifest_id: Some("sla_20000".into()),
            max_gas_limit: Some(100_000),
            allowed_capabilities: vec![],
            resource_bounds: None,
            max_verification_latency_us: Some(20_000),
        };
        let res = BundleBuilder::build_signed_tier3_bundle(
            &module,
            &keypair,
            Some(params),
            cert.clone(),
        );
        assert!(res.is_ok(), "20,000 μs SLA must succeed: {:?}", res.err());
    }

    // 3. Some(5000): 5 ms SLA
    {
        let params = ManifestParams {
            manifest_id: Some("sla_5000".into()),
            max_gas_limit: Some(100_000),
            allowed_capabilities: vec![],
            resource_bounds: None,
            max_verification_latency_us: Some(5000),
        };
        let res = BundleBuilder::build_signed_tier3_bundle(
            &module,
            &keypair,
            Some(params),
            cert.clone(),
        );
        assert!(res.is_ok(), "5,000 μs SLA must succeed: {:?}", res.err());
    }

    // 4. Some(1500): 1.5 ms SLA (Release standard)
    {
        let params = ManifestParams {
            manifest_id: Some("sla_1500".into()),
            max_gas_limit: Some(100_000),
            allowed_capabilities: vec![],
            resource_bounds: None,
            max_verification_latency_us: Some(1500),
        };
        let res = BundleBuilder::build_signed_tier3_bundle(
            &module,
            &keypair,
            Some(params),
            cert.clone(),
        );
        // Under single-threaded test, simple constant proof verifies in ~50-400 μs
        assert!(res.is_ok(), "1,500 μs SLA must succeed: {:?}", res.err());
    }

    // 5. Some(100): 100 μs SLA (tight boundary)
    {
        let params = ManifestParams {
            manifest_id: Some("sla_100".into()),
            max_gas_limit: Some(100_000),
            allowed_capabilities: vec![],
            resource_bounds: None,
            max_verification_latency_us: Some(100),
        };
        let res = BundleBuilder::build_signed_tier3_bundle(
            &module,
            &keypair,
            Some(params),
            cert.clone(),
        );
        match res {
            Ok(bundle) => {
                assert_eq!(bundle.manifest.trust_tier, 3);
            }
            Err(VerificationError::Tier3ProofFailure { reason, .. }) => {
                let (elapsed_us, max_us) = parse_latency_error(&reason);
                assert_eq!(max_us, 100);
                assert!(elapsed_us > 100, "elapsed_us {elapsed_us} must exceed max_us 100");
            }
            Err(other) => panic!("Unexpected error variant for 100 μs SLA: {other:?}"),
        }
    }
}

#[test]
fn test_unachievable_sla_exhausts_and_fails_closed() {
    let (module, keypair, cert) = create_test_fixture();

    let unachievable_thresholds = [0u64, 1, 5, 10];

    for &sla_us in &unachievable_thresholds {
        let params = ManifestParams {
            manifest_id: Some(format!("sla_fail_{sla_us}")),
            max_gas_limit: Some(100_000),
            allowed_capabilities: vec![],
            resource_bounds: None,
            max_verification_latency_us: Some(sla_us),
        };

        let start = Instant::now();
        let res = BundleBuilder::build_signed_tier3_bundle(
            &module,
            &keypair,
            Some(params),
            cert.clone(),
        );
        let total_time = start.elapsed();

        match res {
            Err(VerificationError::Tier3ProofFailure { reason, .. }) => {
                let (elapsed_us, max_us) = parse_latency_error(&reason);
                assert_eq!(max_us, sla_us, "max_us must match requested SLA");
                assert!(
                    elapsed_us > sla_us,
                    "measured minimum elapsed {elapsed_us} μs must exceed unachievable SLA {sla_us} μs"
                );
                // Since it executed all 50 iterations, total time should reflect multiple iterations
                assert!(
                    total_time.as_micros() >= elapsed_us as u128,
                    "total time {total_time:?} must be at least min_elapsed {elapsed_us} μs"
                );
            }
            Ok(_) => panic!("Impossible SLA of {sla_us} μs unexpectedly succeeded!"),
            Err(other) => panic!("Unexpected error variant for {sla_us} μs SLA: {other:?}"),
        }
    }
}

#[test]
fn test_early_break_vs_full_exhaustion_timing_differential() {
    let (module, keypair, cert) = create_test_fixture();

    // 1. Measure generous SLA (should break on iteration 0 or 1)
    let generous_params = ManifestParams {
        manifest_id: Some("timing_generous".into()),
        max_gas_limit: Some(100_000),
        allowed_capabilities: vec![],
        resource_bounds: None,
        max_verification_latency_us: Some(50_000), // 50 ms
    };

    // Warm up OS caches
    let _ = BundleBuilder::build_signed_tier3_bundle(
        &module,
        &keypair,
        Some(generous_params.clone()),
        cert.clone(),
    ).expect("Warmup must succeed");

    let t0 = Instant::now();
    let res_generous = BundleBuilder::build_signed_tier3_bundle(
        &module,
        &keypair,
        Some(generous_params),
        cert.clone(),
    );
    let duration_generous = t0.elapsed();
    assert!(res_generous.is_ok());

    // 2. Measure impossible SLA (MUST execute all 50 iterations)
    let impossible_params = ManifestParams {
        manifest_id: Some("timing_impossible".into()),
        max_gas_limit: Some(100_000),
        allowed_capabilities: vec![],
        resource_bounds: None,
        max_verification_latency_us: Some(1), // 1 μs impossible
    };

    let t1 = Instant::now();
    let res_impossible = BundleBuilder::build_signed_tier3_bundle(
        &module,
        &keypair,
        Some(impossible_params),
        cert.clone(),
    );
    let duration_impossible = t1.elapsed();

    assert!(matches!(
        res_impossible,
        Err(VerificationError::Tier3ProofFailure { .. })
    ));

    // The impossible SLA executed 50 iterations while generous broke on iteration 0/1.
    // The duration of impossible should be substantially greater than generous.
    println!(
        "Early-break duration: {duration_generous:?} vs 50-iteration duration: {duration_impossible:?}"
    );
    assert!(
        duration_impossible > duration_generous,
        "50-iteration loop ({duration_impossible:?}) must take longer than early-break loop ({duration_generous:?})"
    );
}

#[test]
fn test_concurrent_sla_stress_under_thread_contention() {
    let (module, _keypair, cert) = create_test_fixture();
    let module = Arc::new(module);
    let cert = Arc::new(cert);

    let mut handles = Vec::new();

    // Spawn 8 threads with generous SLA (should all succeed)
    for i in 0..8 {
        let m = Arc::clone(&module);
        let c = Arc::clone(&cert);
        let kp = KeyPair::from_seed([0x99 + i as u8; 32]);
        let handle = thread::spawn(move || {
            let params = ManifestParams {
                manifest_id: Some(format!("thread_success_{i}")),
                max_gas_limit: Some(100_000),
                allowed_capabilities: vec![],
                resource_bounds: None,
                max_verification_latency_us: Some(15_000),
            };
            let res = BundleBuilder::build_signed_tier3_bundle(&m, &kp, Some(params), (*c).clone());
            assert!(res.is_ok(), "Thread {i} with generous SLA must succeed: {:?}", res.err());
        });
        handles.push(handle);
    }

    // Spawn 8 threads with impossible SLA (should all fail with VerificationLatencyExceeded)
    for i in 8..16 {
        let m = Arc::clone(&module);
        let c = Arc::clone(&cert);
        let kp = KeyPair::from_seed([0x99 + i as u8; 32]);
        let handle = thread::spawn(move || {
            let params = ManifestParams {
                manifest_id: Some(format!("thread_fail_{i}")),
                max_gas_limit: Some(100_000),
                allowed_capabilities: vec![],
                resource_bounds: None,
                max_verification_latency_us: Some(5), // 5 μs impossible
            };
            let res = BundleBuilder::build_signed_tier3_bundle(&m, &kp, Some(params), (*c).clone());
            match res {
                Err(VerificationError::Tier3ProofFailure { reason, .. }) => {
                    let (_, max_us) = parse_latency_error(&reason);
                    assert_eq!(max_us, 5, "Thread {i} max_us must be 5");
                }
                other => panic!("Thread {i} with 5 μs SLA must return Tier3ProofFailure, got {other:?}"),
            }
        });
        handles.push(handle);
    }

    for (idx, handle) in handles.into_iter().enumerate() {
        handle.join().unwrap_or_else(|e| panic!("Thread {idx} panicked: {e:?}"));
    }
}

#[test]
fn test_sla_determinism_100_repetitions() {
    let (module, keypair, cert) = create_test_fixture();

    let fail_params = ManifestParams {
        manifest_id: Some("det_fail".into()),
        max_gas_limit: Some(100_000),
        allowed_capabilities: vec![],
        resource_bounds: None,
        max_verification_latency_us: Some(2), // 2 μs impossible
    };

    let pass_params = ManifestParams {
        manifest_id: Some("det_pass".into()),
        max_gas_limit: Some(100_000),
        allowed_capabilities: vec![],
        resource_bounds: None,
        max_verification_latency_us: Some(10_000), // 10 ms generous
    };

    for i in 0..50 {
        let res_fail = BundleBuilder::build_signed_tier3_bundle(
            &module,
            &keypair,
            Some(fail_params.clone()),
            cert.clone(),
        );
        match res_fail {
            Err(VerificationError::Tier3ProofFailure { reason, .. }) => {
                let (_, max_us) = parse_latency_error(&reason);
                assert_eq!(max_us, 2, "Iteration {i}: max_us must be 2");
            }
            other => panic!("Iteration {i}: Expected Tier3ProofFailure, got {other:?}"),
        }

        let res_pass = BundleBuilder::build_signed_tier3_bundle(
            &module,
            &keypair,
            Some(pass_params.clone()),
            cert.clone(),
        );
        assert!(
            res_pass.is_ok(),
            "Iteration {i}: Generous SLA must deterministically pass"
        );
    }
}

#[test]
fn test_sla_tcb_failure_handling_in_loop() {
    let (module, keypair, mut cert) = create_test_fixture();

    // Tamper with proof term in proof certificate so LF typing in TCB fails
    cert.proof_term = Term::con("false_term");

    let params = ManifestParams {
        manifest_id: Some("tcb_fail_test".into()),
        max_gas_limit: Some(100_000),
        allowed_capabilities: vec![],
        resource_bounds: None,
        max_verification_latency_us: Some(10_000),
    };

    let res = BundleBuilder::build_signed_tier3_bundle(
        &module,
        &keypair,
        Some(params),
        cert,
    );

    // The loop must immediately fail with Tier3ProofFailure, NOT hang or panic
    assert!(
        res.is_err(),
        "Tampered proof certificate must be rejected"
    );
    match res.unwrap_err() {
        VerificationError::Tier3ProofFailure { reason, .. } => {
            assert!(
                reason.contains("TCB") || reason.contains("rejected") || reason.contains("type"),
                "Reason must indicate TCB check failure: {reason}"
            );
        }
        other => panic!("Expected Tier3ProofFailure, got: {other:?}"),
    }
}
