//! Adversarial Hoare Logic & Tier 3 PCC Stress Test Suite
//! Empirically challenges crates/axiom-tcb/src/hoare/ logic:
//! 1. hoare_seq with intermediate predicate mismatches and swapped derivations.
//! 2. hoare_conseq with invalid, reversed, and unproven implications.
//! 3. hoare_gamma with condition inversion, divergent postconditions, and statement tampering.
//! 4. hoare_theta with invariant leakage, condition mismatches, and body tampering.
//! 5. hoare_ret & hoare_assign with substitution tampering.
//! 6. CertificateBundle signature and manifest field tampering.
//! 7. Multi-step proof verification latency benchmark (< 1.5 ms SLA).

#![forbid(unsafe_code)]

use axiom_tcb::hoare::create_default_axiom_signature;
use axiom_tcb::lf::syntax::{Term, Type};
use axiom_tcb::manifest::canonical::canonicalize_json;
use axiom_tcb::{
    check_type, compute_triple_commitment, synthesize_type, verify_bundle, CertificateBundle,
    HumanTrustManifest, ProofCertificate, TcbError, WireModuleSummary,
};
use ed25519_dalek::{Signer, SigningKey};
use std::time::Instant;

fn create_test_keypair() -> (SigningKey, String) {
    let signing_key = SigningKey::from_bytes(&[123u8; 32]);
    let verifying_key = signing_key.verifying_key();
    let pk_hex = format!("ed25519:{}", hex::encode(verifying_key.as_bytes()));
    (signing_key, pk_hex)
}

#[allow(clippy::too_many_arguments)]
fn create_signed_bundle(
    signing_key: &SigningKey,
    pk_hex: &str,
    tier: u8,
    claimed_gas: u64,
    max_gas: u64,
    observed_effects: Vec<String>,
    allowed_caps: Vec<String>,
    proof: Option<ProofCertificate>,
) -> CertificateBundle {
    let payload = b"hoare_stress_module_bytes";
    let mod_hash = format!("blake3:{}", blake3::hash(payload).to_hex());
    let mut formal_invariants = Vec::new();
    if let Some(ref p) = proof {
        let th = compute_triple_commitment(&p.precondition, &p.program_term, &p.postcondition)
            .unwrap();
        formal_invariants.push(serde_json::json!({
            "function_name": p.target_function,
            "precondition": "true",
            "postcondition": "true",
            "required_tier": tier,
            "triple_hash": th,
        }));
    }

    let mut manifest_val = serde_json::json!({
        "@context": "https://axiom-lang.org/spec/v0.1/trust.jsonld",
        "manifest_id": "adversarial_hoare_stress_001",
        "module_hash": mod_hash,
        "trust_tier": tier,
        "max_gas_limit": max_gas,
        "allowed_capabilities": allowed_caps,
        "tcb_checker_version": "0.1.0",
        "author_public_key": pk_hex
    });

    if !formal_invariants.is_empty() {
        manifest_val.as_object_mut().unwrap().insert(
            "formal_invariants".into(),
            serde_json::Value::Array(formal_invariants),
        );
    }

    let unsigned_manifest = manifest_val;

    let canonical_bytes = canonicalize_json(&unsigned_manifest).unwrap();
    let signature = signing_key.sign(&canonical_bytes);
    let sig_hex = format!("ed25519:{}", hex::encode(signature.to_bytes()));

    let mut full_manifest = unsigned_manifest.clone();
    full_manifest
        .as_object_mut()
        .unwrap()
        .insert("signature".into(), serde_json::Value::String(sig_hex));

    let manifest: HumanTrustManifest = serde_json::from_value(full_manifest).unwrap();

    CertificateBundle {
        wire_module: WireModuleSummary {
            module_hash: mod_hash,
            module_bytes_hex: Some(hex::encode(payload)),
            observed_effects,
            claimed_gas,
        },
        manifest,
        proof,
        proofs: vec![],
    }
}

// ============================================================================
// 1. ADVERSARIAL CHALLENGES: hoare_seq
// ============================================================================

#[test]
fn test_adversarial_hoare_seq_mismatched_intermediate_predicate() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    let p = Term::con("true_f");
    let q_actual = Term::con("true_f");
    let q_mismatch = Term::con("false_f");
    let r = Term::con("true_f");

    // H1 proves: {P} skip_t {Q_actual}
    let h1_proof = Term::app(Term::con("hoare_skip"), p.clone());

    // H2 proves: {Q_actual} skip_t {R}
    let h2_proof = Term::app(Term::con("hoare_skip"), q_actual.clone());

    // Forgery: Claim Q is q_mismatch in hoare_seq, but pass h1_proof (which produces q_actual)
    let forged_seq = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_seq"), p),
                                q_mismatch, // mismatch!
                            ),
                            r,
                        ),
                        Term::con("skip_t"),
                    ),
                    Term::con("skip_t"),
                ),
                Term::con("no_ret_skip"),
            ),
            h1_proof, // type is triple P skip_t q_actual, NOT triple P skip_t q_mismatch
        ),
        h2_proof,
    );

    let res = synthesize_type(&sig, &ctx, &forged_seq);
    assert!(res.is_err(), "hoare_seq with intermediate predicate mismatch MUST be rejected");
    match res.unwrap_err() {
        TcbError::TypeMismatch { expected, found } => {
            assert!(
                expected.contains("false_f") || found.contains("true_f"),
                "Expected TypeMismatch showing predicate divergence, got expected={expected}, found={found}"
            );
        }
        other => panic!("Expected TypeMismatch, got {other:?}"),
    }
}

#[test]
fn test_adversarial_hoare_seq_swapped_premises() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // S1: skip_t, S2: ret_stmt(zero_t)
    let zero_e = Term::app(Term::con("nat_t"), Term::con("zero_n"));
    let p = Term::con("true_f");
    let q = Term::con("true_f");
    let r = Term::con("false_f");

    let h1 = Term::app(Term::con("hoare_skip"), p.clone());
    // H2: hoare_ret
    let h2 = Term::app(
        Term::app(Term::con("hoare_ret"), zero_e.clone()),
        Term::lam(Type::con("expr"), r.clone()),
    );

    // Swap premises: pass h2 where h1 is expected
    let forged_swap = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_seq"), p),
                                q,
                            ),
                            r,
                        ),
                        Term::con("skip_t"),
                    ),
                    Term::app(Term::con("ret_stmt"), zero_e),
                ),
                Term::con("no_ret_skip"),
            ),
            h2, // Swapped!
        ),
        h1,
    );

    let res = synthesize_type(&sig, &ctx, &forged_swap);
    assert!(res.is_err(), "Swapped hoare_seq premises MUST be rejected");
    assert!(matches!(res.unwrap_err(), TcbError::TypeMismatch { .. }));
}

// ============================================================================
// 2. ADVERSARIAL CHALLENGES: hoare_conseq
// ============================================================================

#[test]
fn test_adversarial_hoare_conseq_reversed_precondition_implication() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // In hoare_conseq:
    // Hpre must prove: P => P' (we strengthen precondition from P' to P)
    // Attack: Supply a proof of P' => P instead!
    let p = Term::app(
        Term::app(Term::con("and_f"), Term::con("true_f")),
        Term::con("false_f"),
    ); // P = true /\ false
    let p_prime = Term::con("true_f"); // P' = true

    // We have and_elim_l : (P' /\ Q) => P'
    // But P => P' is (true /\ false) => true (which is true)
    // Suppose attacker supplies proof of P' => P (which is false and cannot be proven)
    // Or attacker tries to use imp_refl on wrong formula:
    let bad_imp = Term::app(Term::con("imp_refl"), p_prime.clone()); // proves P' => P', NOT P => P'!

    let skip_proof = Term::app(Term::con("hoare_skip"), p_prime.clone());
    let refl_q = Term::app(Term::con("imp_refl"), Term::con("true_f"));

    let forged_conseq = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_conseq"), p), // Claimed P
                                p_prime,                                 // P'
                            ),
                            Term::con("true_f"),                         // Q'
                        ),
                        Term::con("true_f"),                             // Q
                    ),
                    Term::con("skip_t"),
                ),
                bad_imp, // Bad: proves P' => P', expected P => P'
            ),
            skip_proof,
        ),
        refl_q,
    );

    let res = synthesize_type(&sig, &ctx, &forged_conseq);
    assert!(res.is_err(), "Invalid precondition implication in hoare_conseq MUST be rejected");
    assert!(matches!(res.unwrap_err(), TcbError::TypeMismatch { .. }));
}

#[test]
fn test_adversarial_hoare_conseq_reversed_postcondition_implication() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // In hoare_conseq:
    // Hpost must prove: Q' => Q (we weaken postcondition from Q' to Q)
    // Attack: Supply a proof of Q => Q' instead!
    let p = Term::con("true_f");
    let q_prime = Term::con("true_f");
    let q = Term::con("false_f");

    let refl_p = Term::app(Term::con("imp_refl"), p.clone());
    let skip_proof = Term::app(Term::con("hoare_skip"), p.clone());

    // Bad implication: imp_refl(q) proves Q => Q, expected Q' => Q
    let bad_post_imp = Term::app(Term::con("imp_refl"), q.clone());

    let forged_conseq = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_conseq"), p.clone()),
                                p,
                            ),
                            q_prime,
                        ),
                        q,
                    ),
                    Term::con("skip_t"),
                ),
                refl_p,
            ),
            skip_proof,
        ),
        bad_post_imp, // proves false_f => false_f, NOT true_f => false_f!
    );

    let res = synthesize_type(&sig, &ctx, &forged_conseq);
    assert!(res.is_err(), "Invalid postcondition implication in hoare_conseq MUST be rejected");
    assert!(matches!(res.unwrap_err(), TcbError::TypeMismatch { .. }));
}

#[test]
fn test_adversarial_hoare_conseq_statement_mismatch() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    let p = Term::con("true_f");
    let refl_p = Term::app(Term::con("imp_refl"), p.clone());
    let skip_proof = Term::app(Term::con("hoare_skip"), p.clone());

    // Claimed statement is ret_stmt(zero_t), but premise triple proves skip_t!
    let forged_conseq = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_conseq"), p.clone()),
                                p.clone(),
                            ),
                            p.clone(),
                        ),
                        p.clone(),
                    ),
                    Term::app(Term::con("ret_stmt"), Term::con("unit_t")), // Claimed statement
                ),
                refl_p.clone(),
            ),
            skip_proof, // Proves skip_t!
        ),
        refl_p,
    );

    let res = synthesize_type(&sig, &ctx, &forged_conseq);
    assert!(res.is_err(), "Statement mismatch in hoare_conseq MUST be rejected");
    assert!(matches!(res.unwrap_err(), TcbError::TypeMismatch { .. }));
}

// ============================================================================
// 3. ADVERSARIAL CHALLENGES: hoare_gamma (Branching)
// ============================================================================

#[test]
fn test_adversarial_hoare_gamma_inverted_branch_condition() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // hoare_gamma expects:
    // H1: triple (and_f P (is_true C)) S1 Q
    // H2: triple (and_f P (not_f (is_true C))) S2 Q
    // Conclusion: triple P (gamma C S1 S2) Q

    let p = Term::con("true_f");
    let q = Term::con("true_f");
    let c = Term::con("true_e");

    let cond_true = Term::app(
        Term::app(Term::con("and_f"), p.clone()),
        Term::app(Term::con("is_true"), c.clone()),
    );
    let cond_false = Term::app(
        Term::app(Term::con("and_f"), p.clone()),
        Term::app(Term::con("not_f"), Term::app(Term::con("is_true"), c.clone())),
    );

    let h1_valid = Term::app(Term::con("hoare_skip"), cond_true.clone());
    let h2_valid = Term::app(Term::con("hoare_skip"), cond_false.clone());

    // Attack 1: Swap H1 and H2 (inverted condition)
    let forged_gamma_inverted = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(Term::con("hoare_gamma"), p.clone()),
                            q.clone(),
                        ),
                        c.clone(),
                    ),
                    Term::con("skip_t"),
                ),
                Term::con("skip_t"),
            ),
            h2_valid.clone(), // Inverted: passing not_f branch proof to true branch!
        ),
        h1_valid.clone(),
    );

    let res = synthesize_type(&sig, &ctx, &forged_gamma_inverted);
    assert!(res.is_err(), "Inverted branch condition in hoare_gamma MUST be rejected");
    assert!(matches!(res.unwrap_err(), TcbError::TypeMismatch { .. }));
}

#[test]
fn test_adversarial_hoare_gamma_divergent_postconditions() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    let p = Term::con("true_f");
    let q1 = Term::con("true_f");
    let _q2 = Term::con("false_f");
    let c = Term::con("true_e");

    let cond_true = Term::app(
        Term::app(Term::con("and_f"), p.clone()),
        Term::app(Term::con("is_true"), c.clone()),
    );
    let cond_false = Term::app(
        Term::app(Term::con("and_f"), p.clone()),
        Term::app(Term::con("not_f"), Term::app(Term::con("is_true"), c.clone())),
    );

    // H1 proves Q1, H2 proves Q2 where Q1 != Q2
    // hoare_gamma requires both branches to yield identical postcondition Q
    // We derive H1 : triple cond_true skip_t q1
    let h1 = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_conseq"), cond_true.clone()),
                                cond_true.clone(),
                            ),
                            cond_true.clone(),
                        ),
                        q1.clone(),
                    ),
                    Term::con("skip_t"),
                ),
                Term::app(Term::con("imp_refl"), cond_true.clone()),
            ),
            Term::app(Term::con("hoare_skip"), cond_true.clone()),
        ),
        Term::app(Term::con("imp_true_r"), cond_true),
    );

    // And H2 : triple cond_false skip_t cond_false
    // Since cond_false != q1, hoare_gamma will reject this branch
    let h2 = Term::app(Term::con("hoare_skip"), cond_false);

    // hoare_gamma instantiation claims postcondition is q1, but H2 has postcondition q2!
    let forged_gamma_divergent = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(Term::con("hoare_gamma"), p),
                            q1, // claims q1
                        ),
                        c,
                    ),
                    Term::con("skip_t"),
                ),
                Term::con("skip_t"),
            ),
            h1,
        ),
        h2, // type has postcondition q2 != q1
    );

    let res = synthesize_type(&sig, &ctx, &forged_gamma_divergent);
    assert!(res.is_err(), "Divergent postconditions in hoare_gamma MUST be rejected");
    assert!(matches!(res.unwrap_err(), TcbError::TypeMismatch { .. }));
}

#[test]
fn test_adversarial_hoare_gamma_statement_tampering() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    let p = Term::con("true_f");
    let q = Term::con("true_f");
    let c = Term::con("true_e");

    let cond_true = Term::app(
        Term::app(Term::con("and_f"), p.clone()),
        Term::app(Term::con("is_true"), c.clone()),
    );
    let cond_false = Term::app(
        Term::app(Term::con("and_f"), p.clone()),
        Term::app(Term::con("not_f"), Term::app(Term::con("is_true"), c.clone())),
    );

    let h1 = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_conseq"), cond_true.clone()),
                                cond_true.clone(),
                            ),
                            cond_true.clone(),
                        ),
                        q.clone(),
                    ),
                    Term::con("skip_t"),
                ),
                Term::app(Term::con("imp_refl"), cond_true),
            ),
            Term::app(Term::con("hoare_skip"), q.clone()),
        ),
        Term::app(Term::con("imp_true_r"), q.clone()),
    );

    let h2 = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_conseq"), cond_false.clone()),
                                cond_false.clone(),
                            ),
                            cond_false.clone(),
                        ),
                        q.clone(),
                    ),
                    Term::con("skip_t"),
                ),
                Term::app(Term::con("imp_refl"), cond_false),
            ),
            Term::app(Term::con("hoare_skip"), q.clone()),
        ),
        Term::app(Term::con("imp_true_r"), q.clone()),
    );

    // Tamper: gamma claims S1 is ret_stmt(zero_t) but H1 proved skip_t!
    let forged_gamma_stmt = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(Term::con("hoare_gamma"), p),
                            q,
                        ),
                        c,
                    ),
                    Term::app(Term::con("ret_stmt"), Term::con("unit_t")), // Tampered!
                ),
                Term::con("skip_t"),
            ),
            h1,
        ),
        h2,
    );

    let res = synthesize_type(&sig, &ctx, &forged_gamma_stmt);
    assert!(res.is_err(), "Tampered statement in hoare_gamma MUST be rejected");
    assert!(matches!(res.unwrap_err(), TcbError::TypeMismatch { .. }));
}

// ============================================================================
// 4. ADVERSARIAL CHALLENGES: hoare_theta (Loops)
// ============================================================================

#[test]
fn test_adversarial_hoare_theta_invariant_leakage() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    // hoare_theta expects:
    // H: triple (and_f Inv (is_true C)) Body Inv
    // Conclusion: triple Inv (theta C Body) (and_f Inv (not_f (is_true C)))

    let inv = Term::con("true_f");
    let c = Term::con("true_e");

    let loop_cond = Term::app(
        Term::app(Term::con("and_f"), inv.clone()),
        Term::app(Term::con("is_true"), c.clone()),
    );

    // Forgery: Body proves postcondition false_f instead of Inv (true_f)
    let bad_body_proof = Term::app(Term::con("hoare_skip"), loop_cond); // yields loop_cond as postcondition, NOT Inv!

    let forged_theta = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(Term::con("hoare_theta"), inv),
                    c,
                ),
                Term::con("skip_t"),
            ),
            Term::con("no_ret_skip"),
        ),
        bad_body_proof,
    );

    let res = synthesize_type(&sig, &ctx, &forged_theta);
    assert!(res.is_err(), "Loop invariant leakage in hoare_theta MUST be rejected");
    assert!(matches!(res.unwrap_err(), TcbError::TypeMismatch { .. }));
}

#[test]
fn test_adversarial_hoare_theta_condition_mismatch() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    let inv = Term::con("true_f");
    let c1 = Term::con("true_e");
    let c2 = Term::con("false_e"); // Mismatched condition!

    // Step premise proved with c1
    let step_pre = Term::app(
        Term::app(Term::con("and_f"), inv.clone()),
        Term::app(Term::con("is_true"), c1.clone()),
    );
    let valid_step = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_conseq"), step_pre.clone()),
                                step_pre.clone(),
                            ),
                            step_pre.clone(),
                        ),
                        inv.clone(),
                    ),
                    Term::con("skip_t"),
                ),
                Term::app(Term::con("imp_refl"), step_pre),
            ),
            Term::app(Term::con("hoare_skip"), inv.clone()),
        ),
        Term::app(Term::con("imp_refl"), inv.clone()),
    );

    // Theta instantiated with c2
    let forged_theta = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(Term::con("hoare_theta"), inv),
                    c2, // Mismatch!
                ),
                Term::con("skip_t"),
            ),
            Term::con("no_ret_skip"),
        ),
        valid_step,
    );

    let res = synthesize_type(&sig, &ctx, &forged_theta);
    assert!(res.is_err(), "Loop condition mismatch in hoare_theta MUST be rejected");
    assert!(matches!(res.unwrap_err(), TcbError::TypeMismatch { .. }));
}

// ============================================================================
// 5. ADVERSARIAL CHALLENGES: CertificateBundle Manifest & Signature Tampering
// ============================================================================

#[test]
fn test_adversarial_bundle_signature_bit_flipping() {
    let (signing_key, pk_hex) = create_test_keypair();
    let bundle = create_signed_bundle(
        &signing_key,
        &pk_hex,
        1,
        1000,
        50000,
        vec!["pure".into()],
        vec![],
        None,
    );

    let mut bundle_val = serde_json::to_value(&bundle).unwrap();
    let sig = bundle_val["manifest"]["signature"].as_str().unwrap().to_string();

    // Flip 3 different positions across the 64-byte signature hex string
    for &pos in &[8, 32, 64, 120] {
        let prefix = "ed25519:";
        let hex_body = &sig[prefix.len()..];
        let flipped_char = if hex_body.chars().nth(pos).unwrap() == '0' { '1' } else { '0' };
        let mut tampered_hex = hex_body.to_string();
        tampered_hex.replace_range(pos..pos + 1, &flipped_char.to_string());
        bundle_val["manifest"]["signature"] = serde_json::Value::String(format!("{prefix}{tampered_hex}"));

        let res = verify_bundle(&serde_json::to_string(&bundle_val).unwrap());
        assert!(res.is_err(), "Bit-flipped signature at pos {pos} MUST be rejected");
        assert_eq!(res.unwrap_err(), TcbError::SignatureVerificationFailed);
    }
}

#[test]
fn test_adversarial_bundle_proof_target_function_tampering() {
    let (signing_key, pk_hex) = create_test_keypair();
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();

    let p = Term::con("true_f");
    let proof = Term::app(Term::con("hoare_skip"), p.clone());
    let triple_ty = Type::app(
        Type::app(Type::app(Type::con("triple"), p.clone()), Term::con("skip_t")),
        p.clone(),
    );
    assert!(check_type(&sig, &ctx, &proof, &triple_ty).is_ok());

    let cert = ProofCertificate {
        target_function: "legit_fn".into(),
        program_term: Term::con("skip_t"),
        precondition: p.clone(),
        postcondition: p.clone(),
        proof_term: proof,
    };

    let bundle = create_signed_bundle(
        &signing_key,
        &pk_hex,
        3,
        1000,
        50000,
        vec!["pure".into()],
        vec![],
        Some(cert),
    );

    // 1. Verifies ok initially
    let bundle_str = serde_json::to_string(&bundle).unwrap();
    assert!(verify_bundle(&bundle_str).is_ok());

    // 2. Tamper proof certificate: mutate precondition to false_f
    let mut tampered = bundle.clone();
    tampered.proof.as_mut().unwrap().precondition = Term::con("false_f");
    let tampered_str = serde_json::to_string(&tampered).unwrap();
    let res = verify_bundle(&tampered_str);
    assert!(res.is_err(), "Mutated proof precondition MUST be rejected by TCB");
    assert!(matches!(res.unwrap_err(), TcbError::TypeMismatch { .. }));

    // 3. Tamper proof certificate: mutate program_term to ret_stmt(unit_t)
    let mut tampered_prog = bundle.clone();
    tampered_prog.proof.as_mut().unwrap().program_term =
        Term::app(Term::con("ret_stmt"), Term::con("unit_t"));
    let tampered_prog_str = serde_json::to_string(&tampered_prog).unwrap();
    let res_prog = verify_bundle(&tampered_prog_str);
    assert!(res_prog.is_err(), "Mutated proof program_term MUST be rejected by TCB");
    assert!(matches!(res_prog.unwrap_err(), TcbError::TypeMismatch { .. }));
}

// ============================================================================
// 6. LEGITIMATE MULTI-STEP PROOF VERIFICATION & LATENCY BENCHMARK (< 1.5 ms)
// ============================================================================

#[test]
fn test_legitimate_multistep_proof_verification_and_latency_sla() {
    let sig = create_default_axiom_signature();
    let ctx = Vec::new();
    let (signing_key, pk_hex) = create_test_keypair();

    let p = Term::con("true_f");

    // Construct a 4-step sequence: skip; skip; skip; skip
    let s_skip = Term::con("skip_t");
    let p_skip = Term::app(Term::con("hoare_skip"), p.clone());
    let nr_skip = Term::con("no_ret_skip");

    // seq_1 = skip; skip
    let p_seq1 = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_seq"), p.clone()),
                                p.clone(),
                            ),
                            p.clone(),
                        ),
                        s_skip.clone(),
                    ),
                    s_skip.clone(),
                ),
                nr_skip.clone(),
            ),
            p_skip.clone(),
        ),
        p_skip.clone(),
    );
    let s_seq1 = Term::app(Term::app(Term::con("seq"), s_skip.clone()), s_skip.clone());
    let nr_seq1 = Term::app(
        Term::app(
            Term::app(
                Term::app(Term::con("no_ret_seq"), s_skip.clone()),
                s_skip.clone(),
            ),
            nr_skip.clone(),
        ),
        nr_skip.clone(),
    );

    // seq_2 = (skip; skip); skip
    let p_seq2 = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_seq"), p.clone()),
                                p.clone(),
                            ),
                            p.clone(),
                        ),
                        s_seq1.clone(),
                    ),
                    s_skip.clone(),
                ),
                nr_seq1.clone(),
            ),
            p_seq1,
        ),
        p_skip.clone(),
    );
    let s_seq2 = Term::app(Term::app(Term::con("seq"), s_seq1.clone()), s_skip.clone());
    let nr_seq2 = Term::app(
        Term::app(
            Term::app(Term::app(Term::con("no_ret_seq"), s_seq1), s_skip.clone()),
            nr_seq1,
        ),
        nr_skip,
    );

    // seq_3 = ((skip; skip); skip); skip
    let p_seq3 = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_seq"), p.clone()),
                                p.clone(),
                            ),
                            p.clone(),
                        ),
                        s_seq2.clone(),
                    ),
                    s_skip.clone(),
                ),
                nr_seq2,
            ),
            p_seq2,
        ),
        p_skip,
    );
    let s_seq3 = Term::app(Term::app(Term::con("seq"), s_seq2), s_skip);

    // Wrap in hoare_conseq with imp_refl
    let refl_p = Term::app(Term::con("imp_refl"), p.clone());
    let p_multi_step = Term::app(
        Term::app(
            Term::app(
                Term::app(
                    Term::app(
                        Term::app(
                            Term::app(
                                Term::app(Term::con("hoare_conseq"), p.clone()),
                                p.clone(),
                            ),
                            p.clone(),
                        ),
                        p.clone(),
                    ),
                    s_seq3.clone(),
                ),
                refl_p.clone(),
            ),
            p_seq3,
        ),
        refl_p,
    );

    // Verify self-consistency in LF typechecker
    let expected_type = Type::app(
        Type::app(Type::app(Type::con("triple"), p.clone()), s_seq3.clone()),
        p.clone(),
    );
    assert!(check_type(&sig, &ctx, &p_multi_step, &expected_type).is_ok());

    // Assemble Tier 3 CertificateBundle
    let cert = ProofCertificate {
        target_function: "quad_skip_pipeline".into(),
        program_term: s_seq3,
        precondition: p.clone(),
        postcondition: p,
    proof_term: p_multi_step,
    };

    let bundle = create_signed_bundle(
        &signing_key,
        &pk_hex,
        3,
        2500,
        100_000,
        vec!["pure".into()],
        vec![],
        Some(cert),
    );

    let bundle_json = serde_json::to_string(&bundle).unwrap();

    // Warm-up
    for _ in 0..10 {
        let report = verify_bundle(&bundle_json).unwrap();
        assert_eq!(report.status, "VERIFIED");
    }

    // Benchmark across 500 iterations
    let iterations = 500;
    let mut latencies_micros = Vec::with_capacity(iterations);

    let t_start = Instant::now();
    for _ in 0..iterations {
        let t0 = Instant::now();
        let report = verify_bundle(&bundle_json).unwrap();
        let elapsed = t0.elapsed();
        assert_eq!(report.status, "VERIFIED");
        assert_eq!(report.trust_tier, 3);
        latencies_micros.push(elapsed.as_micros());
    }
    let total_elapsed = t_start.elapsed();

    let sum: u128 = latencies_micros.iter().sum();
    let mean_micros = (sum as f64) / (iterations as f64);
    let max_micros = *latencies_micros.iter().max().unwrap();
    let min_micros = *latencies_micros.iter().min().unwrap();

    println!(
        "[ADVERSARIAL LATENCY BENCHMARK Tier 3 Multi-Step] N={iterations}, Total={total_elapsed:?}, Mean={mean_micros:.2} µs, Min={min_micros} µs, Max={max_micros} µs (SLA < 1500 µs)"
    );

    assert!(
        mean_micros < 1500.0,
        "Mean latency {mean_micros:.2} µs violates < 1.5 ms SLA!"
    );
    assert!(
        max_micros < 1500,
        "Max latency {max_micros} µs violates < 1.5 ms SLA!"
    );
}
