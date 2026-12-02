#![forbid(unsafe_code)]

//! Phase 1 Remediation Regression Suite for `axiom-tcb`:
//! - `SWM-001` & `SWM-017`: Unsound `le_zero`/`le_one_succ` over signed terms and capture-prone
//!   `subst_f` axioms eradicated; signed negatives (`neg_pos_t`) fail closed on `0 <= x`.
//! - `SWM-002`: Empty `module_hash`, mismatched `module_bytes_hex`, `hoare_skip(true_f)` contract
//!   spoofing, partial multi-invariant coverage, and unsigned field injection fail closed.
//! - `SWM-051` & `SWM-061`: `check_kind` rejects undeclared LF type families; `shift_term_fueled`
//!   checked arithmetic rejects negative shift underflow; step-fuel bounds runaway β-reduction.
//! - `SWM-052`: `alloc<>` and `alloc<r1><net>` capability tokens fail closed; RFC 8785 JCS
//!   canonicalizes integer-valued floats (`1.0` -> `"1"`).

use axiom_tcb::{
    canonicalize_json, check_capabilities_and_gas, check_kind, check_type,
    compute_triple_commitment, create_default_axiom_signature, lf::subst::shift_term_fueled,
    verify_bundle, CertificateBundle, FormalInvariant, HumanTrustManifest, ProofCertificate,
    TcbError, Term, Type, WireModuleSummary,
};
use ed25519_dalek::{Signer, SigningKey};

fn sign_manifest_json(mut manifest_obj: serde_json::Value, sk: &SigningKey) -> serde_json::Value {
    manifest_obj.as_object_mut().unwrap().remove("signature");
    let canonical = canonicalize_json(&manifest_obj).expect("JCS canonicalize");
    let sig = sk.sign(&canonical);
    manifest_obj.as_object_mut().unwrap().insert(
        "signature".into(),
        serde_json::Value::String(format!("ed25519:{}", hex::encode(sig.to_bytes()))),
    );
    manifest_obj
}

#[test]
fn test_swm_001_017_signed_negatives_and_subst_f_capture_fail_closed() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // 1. Removed unsound axioms MUST NOT exist in Σ_AXIOM
    for forbidden in ["le_zero", "le_one_succ", "subst_f", "subst_vacuous", "subst_vacuous_true"] {
        assert!(
            sig.lookup_term(forbidden).is_none(),
            "Unsound axiom '{forbidden}' must be completely absent from Σ_AXIOM"
        );
    }

    // 2. `ule_zero` ONLY applies to `nat_t n`, NEVER to `neg_pos_t p` (-100)!
    // Attempting to apply `ule_zero` to a `pos` or `expr` (`neg_pos_t xH`) must fail with TypeMismatch!
    let neg_one = Term::app(Term::con("neg_pos_t"), Term::con("xH"));
    let zero_e = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let bad_ule = Term::app(
        Term::app(Term::con("ule_zero"), Term::con("true_f")),
        neg_one.clone(),
    );
    let target_ty = Type::app(
        Type::con("provable"),
        Term::app(
            Term::app(Term::con("imp_f"), Term::con("true_f")),
            Term::app(Term::app(Term::con("ule_f"), zero_e.clone()), neg_one.clone()),
        ),
    );
    let res = check_type(&sig, &ctx, &bad_ule, &target_ty);
    assert!(
        matches!(res, Err(TcbError::TypeMismatch { .. })),
        "ule_zero applied to signed negative expr must fail with TypeMismatch, got: {res:?}"
    );

    // 3. `le_zero_pos_i64` requires an explicit `pos_lt p 2^63` range witness over `nat_t (pos_n p)`
    // and therefore CANNOT typecheck against `le_f 0 (neg_pos_t xH)`!
    let bad_sle_goal = Type::app(
        Type::con("provable"),
        Term::app(
            Term::app(Term::con("imp_f"), Term::con("true_f")),
            Term::app(Term::app(Term::con("le_f"), zero_e), neg_one),
        ),
    );
    let forged_proof = Term::app(
        Term::app(
            Term::app(Term::con("le_zero_pos_i64"), Term::con("true_f")),
            Term::con("xH"),
        ),
        Term::con("pos_lt_xH_xO"),
    );
    assert!(
        check_type(&sig, &ctx, &forged_proof, &bad_sle_goal).is_err(),
        "Signed `0 <= -1` must NEVER be provable via `le_zero_pos_i64`"
    );
}

#[test]
fn test_swm_051_061_check_kind_undeclared_family_and_shift_underflow_fail_closed() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // 1. SWM-051: check_kind rejects undeclared type constant `Type::Con("ghost_sort")`
    let undeclared_ty = Type::con("ghost_sort");
    assert_eq!(
        check_kind(&sig, &ctx, &undeclared_ty),
        Err(TcbError::UnknownConstant("ghost_sort".into()))
    );

    // Lambda binder using undeclared type family must ALSO be rejected by check_type!
    let bogus_lam = Term::lam(Type::con("ghost_sort"), Term::con("true_f"));
    let bogus_pi = Type::pi(Type::con("ghost_sort"), Type::con("formula"));
    assert_eq!(
        check_type(&sig, &ctx, &bogus_lam, &bogus_pi),
        Err(TcbError::UnknownConstant("ghost_sort".into()))
    );

    // 2. SWM-061: shift_term_fueled rejects negative shift underflow cleanly instead of wrapping u32
    let mut fuel = 1_000u32;
    let underflow = shift_term_fueled(&Term::var(0), 0, -1, 0, &mut fuel);
    assert_eq!(underflow, Err(TcbError::UnboundVariable(0)));

    // 3. Step-fuel exhaustion fails closed on adversarial self-application / deep expansion
    let mut zero_fuel = 0u32;
    let exhausted = shift_term_fueled(&Term::var(0), 0, 1, 0, &mut zero_fuel);
    assert_eq!(exhausted, Err(TcbError::RecursionLimitExceeded));
}

#[test]
fn test_swm_002_empty_hash_spoofed_skip_and_partial_invariants_fail_closed() {
    let sk = SigningKey::from_bytes(&[0x42; 32]);
    let pk_hex = format!("ed25519:{}", hex::encode(sk.verifying_key().to_bytes()));
    let module_bytes = b"AXIO_REAL_MODULE_BYTES_V02";
    let valid_hash = format!("blake3:{}", blake3::hash(module_bytes).to_hex());

    // Valid skip proof over `skip_t`
    let skip_cert = ProofCertificate {
        target_function: "real_fn".into(),
        precondition: Term::con("true_f"),
        program_term: Term::con("skip_t"),
        postcondition: Term::con("true_f"),
        proof_term: Term::app(Term::con("hoare_skip"), Term::con("true_f")),
    };
    let skip_th = compute_triple_commitment(
        &skip_cert.precondition,
        &skip_cert.program_term,
        &skip_cert.postcondition,
    )
    .unwrap();

    // Real function triple hash (returns 1 with postcondition ret == 1, NOT skip_t!)
    let one_e = Term::app(
        Term::con("nat_t"),
        Term::app(Term::con("pos_n"), Term::con("xH")),
    );
    let real_prog = Term::app(Term::con("ret_stmt"), one_e.clone());
    let real_post = Term::app(
        Term::con("ret_post"),
        Term::lam(
            Type::con("expr"),
            Term::app(Term::app(Term::con("eq_f"), Term::var(0)), one_e),
        ),
    );
    let real_th =
        compute_triple_commitment(&Term::con("true_f"), &real_prog, &real_post).unwrap();

    // Case A: Empty module_hash (`""`) MUST be rejected even when manifest == wire_module == ""
    {
        let signed_m = sign_manifest_json(
            serde_json::json!({
                "@context": "https://axiom-lang.org/spec/v0.1/trust.jsonld",
                "manifest_id": "swm002_empty_hash",
                "trust_tier": 2,
                "max_gas_limit": 10000,
                "allowed_capabilities": [],
                "tcb_checker_version": "0.1.0",
                "author_public_key": pk_hex,
                "module_hash": ""
            }),
            &sk,
        );
        let bundle = serde_json::json!({
            "wire_module": {
                "module_hash": "",
                "observed_effects": ["pure"],
                "claimed_gas": 100
            },
            "manifest": signed_m
        });
        let err = verify_bundle(&bundle.to_string()).unwrap_err();
        assert!(
            matches!(err, TcbError::ModuleHashMismatch { .. }),
            "Empty module_hash must fail closed with ModuleHashMismatch, got: {err:?}"
        );
    }

    // Case B: Tampered `module_bytes_hex` whose BLAKE3 does not match `module_hash` MUST fail closed
    {
        let signed_m = sign_manifest_json(
            serde_json::json!({
                "@context": "https://axiom-lang.org/spec/v0.1/trust.jsonld",
                "manifest_id": "swm002_bad_bytes",
                "trust_tier": 3,
                "max_gas_limit": 10000,
                "allowed_capabilities": [],
                "tcb_checker_version": "0.1.0",
                "author_public_key": pk_hex,
                "module_hash": valid_hash,
                "formal_invariants": [{
                    "function_name": "real_fn",
                    "precondition": "true_f",
                    "postcondition": "true_f",
                    "required_tier": 3,
                    "triple_hash": skip_th
                }]
            }),
            &sk,
        );
        let manifest: HumanTrustManifest = serde_json::from_value(signed_m).unwrap();
        let bundle = CertificateBundle {
            wire_module: WireModuleSummary {
                module_hash: valid_hash.clone(),
                module_bytes_hex: Some(hex::encode(b"TAMPERED_MODULE_BYTES")),
                observed_effects: vec!["pure".into()],
                claimed_gas: 100,
            },
            manifest,
            proof: Some(skip_cert.clone()),
            proofs: vec![],
        };
        let err = verify_bundle(&serde_json::to_string(&bundle).unwrap()).unwrap_err();
        assert!(
            matches!(err, TcbError::ModuleHashMismatch { .. }),
            "Tampered module_bytes_hex must fail BLAKE3 verification, got: {err:?}"
        );
    }

    // Case C: `hoare_skip(true_f)` attempting to spoof signed `real_fn` `triple_hash` MUST fail closed!
    {
        let signed_m = sign_manifest_json(
            serde_json::json!({
                "@context": "https://axiom-lang.org/spec/v0.1/trust.jsonld",
                "manifest_id": "swm002_spoof_skip",
                "trust_tier": 3,
                "max_gas_limit": 10000,
                "allowed_capabilities": [],
                "tcb_checker_version": "0.1.0",
                "author_public_key": pk_hex,
                "module_hash": valid_hash,
                "formal_invariants": [{
                    "function_name": "real_fn",
                    "precondition": "true_f",
                    "postcondition": "ret == 1",
                    "required_tier": 3,
                    "triple_hash": real_th
                }]
            }),
            &sk,
        );
        let manifest: HumanTrustManifest = serde_json::from_value(signed_m).unwrap();
        let bundle = CertificateBundle {
            wire_module: WireModuleSummary {
                module_hash: valid_hash.clone(),
                module_bytes_hex: Some(hex::encode(module_bytes)),
                observed_effects: vec!["pure".into()],
                claimed_gas: 100,
            },
            manifest,
            proof: Some(skip_cert.clone()),
            proofs: vec![],
        };
        let err = verify_bundle(&serde_json::to_string(&bundle).unwrap()).unwrap_err();
        assert_eq!(
            err,
            TcbError::FormalInvariantMismatch {
                function_name: "real_fn".into()
            },
            "hoare_skip(true_f) spoofing real function contract must fail with FormalInvariantMismatch"
        );
    }

    // Case D: Manifest requires 2 Tier-3 functions (`real_fn` and `second_fn`), bundle supplies only 1
    {
        let signed_m = sign_manifest_json(
            serde_json::json!({
                "@context": "https://axiom-lang.org/spec/v0.1/trust.jsonld",
                "manifest_id": "swm002_partial_coverage",
                "trust_tier": 3,
                "max_gas_limit": 10000,
                "allowed_capabilities": [],
                "tcb_checker_version": "0.1.0",
                "author_public_key": pk_hex,
                "module_hash": valid_hash,
                "formal_invariants": [
                    {
                        "function_name": "real_fn",
                        "precondition": "true_f",
                        "postcondition": "true_f",
                        "required_tier": 3,
                        "triple_hash": skip_th
                    },
                    {
                        "function_name": "second_fn",
                        "precondition": "true_f",
                        "postcondition": "true_f",
                        "required_tier": 3,
                        "triple_hash": skip_th
                    }
                ]
            }),
            &sk,
        );
        let manifest: HumanTrustManifest = serde_json::from_value(signed_m).unwrap();
        let bundle = CertificateBundle {
            wire_module: WireModuleSummary {
                module_hash: valid_hash.clone(),
                module_bytes_hex: Some(hex::encode(module_bytes)),
                observed_effects: vec!["pure".into()],
                claimed_gas: 100,
            },
            manifest,
            proof: None,
            proofs: vec![skip_cert],
        };
        let err = verify_bundle(&serde_json::to_string(&bundle).unwrap()).unwrap_err();
        assert_eq!(
            err,
            TcbError::MissingFormalInvariant {
                function_name: "second_fn".into()
            }
        );
    }

    // Case E: `#[serde(deny_unknown_fields)]` rejects injected unknown JSON fields
    {
        let bad_inv = serde_json::from_value::<FormalInvariant>(serde_json::json!({
            "function_name": "f",
            "precondition": "true",
            "postcondition": "true",
            "required_tier": 3,
            "smuggled_field": "evil"
        }));
        assert!(bad_inv.is_err(), "Unknown field on FormalInvariant must be rejected");
    }
}

#[test]
fn test_swm_052_capability_alloc_delimiters_and_jcs_integer_float() {
    let base_manifest = HumanTrustManifest {
        context: "https://axiom-lang.org/spec/v0.1/trust.jsonld".into(),
        manifest_id: "cap_test".into(),
        trust_tier: 2,
        max_gas_limit: 100,
        allowed_capabilities: vec![],
        tcb_checker_version: "0.1.0".into(),
        author_public_key: "ed25519:00".into(),
        module_hash: "blake3:0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
            .into(),
        signature: "ed25519:00".into(),
        resource_bounds: None,
        formal_invariants: vec![],
    };

    // 1. Tight `alloc<name>` delimiter validation (scoped local region discharged without manifest grant)
    assert!(check_capabilities_and_gas(10, &["alloc<arena_0>".into()], &base_manifest).is_ok());

    for invalid_cap in ["alloc<>", "alloc<r1><net>", "alloc<r1/evil>", "alloc<r1"] {
        let res = check_capabilities_and_gas(10, &[invalid_cap.to_string()], &base_manifest);
        assert!(
            matches!(res, Err(TcbError::CapabilityEscalation { .. })),
            "Malformed capability '{invalid_cap}' must be rejected, got: {res:?}"
        );
    }

    // 2. RFC 8785 JCS integer-valued float formatting (`1.0` -> `"1"`, `-0.0` -> `"0"`)
    let val: serde_json::Value = serde_json::from_str(r#"{"a":1.0,"b":-0.0,"c":2.5}"#).unwrap();
    let jcs = String::from_utf8(canonicalize_json(&val).unwrap()).unwrap();
    assert_eq!(jcs, r#"{"a":1,"b":0,"c":2.5}"#);
}

#[test]
fn test_qa_p0_early_ret_hoare_seq_rejected() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // 1. Verify no constructor in Σ_AXIOM can ever inhabit `no_ret (ret_stmt e)`
    for (name, ty) in &sig.terms {
        let rendered = format!("{ty:?}");
        if rendered.contains("no_ret") && name.starts_with("no_ret_") {
            assert!(
                !rendered.contains("ret_stmt"),
                "Constructor {name} must NEVER inhabit no_ret (ret_stmt _)"
            );
        }
    }

    // 2. Attempt `{ true_f } seq (ret_stmt 1) (ret_stmt 2) { ret_post (\r. r == 2) }` via hoare_seq
    let one_e = Term::app(
        Term::con("nat_t"),
        Term::app(Term::con("pos_n"), Term::con("xH")),
    );
    let two_e = Term::app(
        Term::con("nat_t"),
        Term::app(
            Term::con("pos_n"),
            Term::app(Term::con("xO"), Term::con("xH")),
        ),
    );
    let s1 = Term::app(Term::con("ret_stmt"), one_e.clone());
    let s2 = Term::app(Term::con("ret_stmt"), two_e.clone());
    let pf1 = Term::app(
        Term::app(Term::con("hoare_ret_true"), Term::con("true_f")),
        one_e,
    );
    let pred_eq2 = Term::lam(
        Type::con("expr"),
        Term::app(Term::app(Term::con("eq_f"), Term::var(0)), two_e.clone()),
    );
    let pf2 = Term::app(
        Term::app(
            Term::app(
                Term::app(Term::con("hoare_ret_imp"), Term::con("true_f")),
                two_e.clone(),
            ),
            pred_eq2.clone(),
        ),
        Term::app(
            Term::app(
                Term::con("imp_weaken"),
                Term::con("true_f"),
            ),
            Term::app(Term::app(Term::con("eq_f"), two_e.clone()), two_e.clone()),
        ),
    );
    let pf2 = Term::app(pf2, Term::app(Term::con("eq_refl"), two_e));

    // Try smuggling `no_ret_skip` as the `no_ret (ret_stmt 1)` witness
    let forged = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_seq"), Term::con("true_f")),
                                Term::con("true_f"),
                            ),
                            Term::app(Term::con("ret_post"), pred_eq2.clone()),
                        ),
                        s1.clone(),
                    ),
                    s2.clone(),
                ),
                Term::con("no_ret_skip"),
            ),
            pf1,
        ),
        pf2,
    );
    let bad_goal = Type::app(
        Type::app(
            Type::app(Type::con("triple"), Term::con("true_f")),
            Term::app(Term::app(Term::con("seq"), s1), s2),
        ),
        Term::app(Term::con("ret_post"), pred_eq2),
    );
    let res = check_type(&sig, &ctx, &forged, &bad_goal);
    assert!(
        matches!(res, Err(TcbError::TypeMismatch { .. })),
        "seq (ret_stmt 1) (ret_stmt 2) MUST be rejected by hoare_seq no_ret guard, got: {res:?}"
    );
}

#[test]
fn test_qa_p0_hoare_assign_vacuous_deleted() {
    let sig = create_default_axiom_signature();
    assert!(
        sig.lookup_term("hoare_assign_vacuous").is_none(),
        "hoare_assign_vacuous must be deleted from Σ_AXIOM"
    );
    assert_eq!(
        axiom_tcb::synthesize_type(&sig, &[], &Term::con("hoare_assign_vacuous")),
        Err(TcbError::UnknownConstant("hoare_assign_vacuous".into()))
    );
    // Ensure no rule in Σ_AXIOM mentions `assign` in a `triple` conclusion
    for (name, ty) in &sig.terms {
        if name != "assign" {
            assert!(
                !format!("{ty:?}").contains("\"assign\""),
                "No Hoare rule may admit unguarded `assign`: found in {name}"
            );
        }
    }
}

#[test]
fn test_qa_p0_u64_radix_lower_boundary_wraparound_rejected() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // Counterexample from QA #36: A = 3 (xI xH), B = 0x5555_5555_5555_5555.
    // Old signature took only (x, y, A, B, C) with A * B = C < 2^64.
    // New signature requires (x, y, A, A1, B, C) with pos_add_rel(A, 1, A1) /\ pos_mul_rel(A1, B, C) /\ pos_lt(C, 2^64).
    let a_pos = Term::app(Term::con("xI"), Term::con("xH")); // 3
    let a1_forged = a_pos.clone(); // Attacker tries A1 = 3 instead of 4 so A1 * B = 2^64 - 1 < 2^64!
    let mut b_pos = Term::con("xH");
    for _ in 0..31 {
        b_pos = Term::app(Term::con("xI"), Term::app(Term::con("xO"), b_pos));
    }
    let mut c_ones = Term::con("xH");
    for _ in 0..63 {
        c_ones = Term::app(Term::con("xI"), c_ones); // 2^64 - 1
    }

    // Valid proof of `pos_add_rel 3 1 4`: `pos_add_xI_xH xH (xO xH) pos_add_xH_xH`
    let pf_add_3_1_4 = Term::app(
        Term::app(
            Term::app(Term::con("pos_add_xI_xH"), Term::con("xH")),
            Term::app(Term::con("xO"), Term::con("xH")),
        ),
        Term::con("pos_add_xH_xH"),
    );

    // Passing pf_add_3_1_4 where `provable (pos_add_rel 3 1 3)` is expected MUST fail with TypeMismatch!
    let x_e = Term::app(Term::con("var"), Term::con("zero_n"));
    let y_e = Term::app(
        Term::con("var"),
        Term::app(Term::con("pos_n"), Term::con("xH")),
    );
    let partial = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(Term::con("u64_radix_lower"), x_e),
                            y_e,
                        ),
                        a_pos,
                    ),
                    a1_forged,
                ),
                b_pos,
            ),
            c_ones,
        ),
        pf_add_3_1_4,
    );
    let res = axiom_tcb::synthesize_type(&sig, &ctx, &partial);
    assert!(
        matches!(res, Err(TcbError::TypeMismatch { .. })),
        "Forged A1=3 in u64_radix_lower must be rejected with TypeMismatch, got: {res:?}"
    );
}
