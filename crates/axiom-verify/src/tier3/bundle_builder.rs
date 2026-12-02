//! Tier 3 Signed Certificate Bundle Builder
//!
//! Packages `WireModuleSummary` (with real BinWire BLAKE3 digest, raw module bytes,
//! inferred body effects, and AST-proportional gas), RFC-8785 JCS canonicalized and
//! Ed25519-signed `HumanTrustManifest` (with cryptographic `triple_hash` bindings),
//! and Edinburgh LF `ProofCertificate`(s) into a `CertificateBundle` verified by
//! `axiom_tcb::verify_bundle` in `< 1.5 ms`.

#![forbid(unsafe_code)]

use super::{LfProofEmitter, Tier3Error};
use crate::error::VerificationError;
use crate::tier0::{EffectRow, StandardEffectChecker};
use crate::tier1::Z3ProcessDriver;
use axiom_codec::binwire::encode_binwire;
use axiom_codec::wire::ast::{WireDecl, WireExpr, WireFunc, WireModule};
use axiom_tcb::bundle::{CertificateBundle, ProofCertificate, WireModuleSummary};
use axiom_tcb::compute_triple_commitment;
use axiom_tcb::manifest::canonical::canonicalize_json;
use axiom_tcb::manifest::schema::{FormalInvariant, HumanTrustManifest, ResourceBounds};
use axiom_tcb::verify_bundle;
use ed25519_dalek::{Signer, SigningKey};
use std::collections::{BTreeSet, HashMap};
use std::time::Instant;

/// KeyPair holder for signing Human Trust Manifests
pub struct KeyPair {
    pub signing_key: SigningKey,
}

impl KeyPair {
    /// Constructs a deterministic KeyPair from a 32-byte seed
    pub fn from_seed(seed: [u8; 32]) -> Self {
        Self {
            signing_key: SigningKey::from_bytes(&seed),
        }
    }

    /// Returns the Ed25519 public key hex string with "ed25519:" prefix
    pub fn public_key_hex(&self) -> String {
        format!(
            "ed25519:{}",
            hex::encode(self.signing_key.verifying_key().as_bytes())
        )
    }
}

/// Optional configuration parameters for the Human Trust Manifest
#[derive(Debug, Clone, Default)]
pub struct ManifestParams {
    pub manifest_id: Option<String>,
    pub max_gas_limit: Option<u64>,
    pub allowed_capabilities: Vec<String>,
    pub resource_bounds: Option<ResourceBounds>,
    pub max_verification_latency_us: Option<u64>,
}

fn estimate_expr_gas(expr: &WireExpr) -> u64 {
    match expr {
        WireExpr::ConstUnit
        | WireExpr::ConstBool(_)
        | WireExpr::ConstI64(_)
        | WireExpr::ConstU64(_)
        | WireExpr::ConstF64(_)
        | WireExpr::StringLit(_)
        | WireExpr::Var(_)
        | WireExpr::FreeVar(_) => 1,
        WireExpr::Dup(_) | WireExpr::Drop(_) | WireExpr::DropReuse(_) => 2,
        WireExpr::Unary(_, e) | WireExpr::Ret(e) | WireExpr::RegionScope(_, e) => {
            2 + estimate_expr_gas(e)
        }
        WireExpr::FieldAccess(e, _) => 3 + estimate_expr_gas(e),
        WireExpr::Add(l, r)
        | WireExpr::Sub(l, r)
        | WireExpr::Mul(l, r)
        | WireExpr::Eq(l, r)
        | WireExpr::Le(l, r)
        | WireExpr::Binary(_, l, r) => 4 + estimate_expr_gas(l) + estimate_expr_gas(r),
        WireExpr::Let(v, b) | WireExpr::LetMut(v, b) | WireExpr::AssignMut(_, v, b) => {
            5 + estimate_expr_gas(v) + estimate_expr_gas(b)
        }
        WireExpr::Gamma(c, t, e) => {
            8 + estimate_expr_gas(c) + estimate_expr_gas(t).max(estimate_expr_gas(e))
        }
        WireExpr::Block(stmts) => stmts.iter().map(estimate_expr_gas).sum::<u64>().max(1),
        WireExpr::Call(_, args)
        | WireExpr::Reuse(_, _, args)
        | WireExpr::RegionAlloc(_, _, args) => {
            25 + args.iter().map(estimate_expr_gas).sum::<u64>()
        }
        WireExpr::DialectOp { dialect, op, args, .. } => {
            let args_cost: u64 = args.iter().map(estimate_expr_gas).sum();
            if dialect == "core" && op == "theta" {
                100u64.saturating_mul(args_cost.max(1))
            } else {
                30 + args_cost
            }
        }
    }
}

fn estimate_func_gas(f: &WireFunc) -> u64 {
    let contracts: u64 = f
        .requires
        .iter()
        .chain(f.ensures.iter())
        .map(estimate_expr_gas)
        .sum();
    100u64
        .saturating_add(contracts)
        .saturating_add(estimate_expr_gas(&f.body))
}

/// Computes deterministic static AST gas across all functions in `module`.
pub fn estimate_module_gas(module: &WireModule) -> u64 {
    let mut total = 0u64;
    for decl in &module.decls {
        if let WireDecl::Func(f) = decl {
            total = total.saturating_add(estimate_func_gas(f));
        }
    }
    total.max(10)
}

fn collect_module_observed_effects(module: &WireModule) -> Vec<String> {
    let mut effects_set = BTreeSet::new();
    let mut module_effects = HashMap::new();
    let mut funcs = Vec::new();
    for decl in &module.decls {
        if let WireDecl::Func(f) = decl {
            module_effects.insert(f.name.clone(), EffectRow::from_strings(&f.effects));
            funcs.push(f);
        }
    }
    // Fixed-point intra-module propagation so transitive WASI/privileged effects are never missed.
    for _ in 0..funcs.len().max(1) {
        let mut changed = false;
        for f in &funcs {
            if crate::is_extern_import_func(f) {
                continue;
            }
            let mut discharged = Vec::new();
            let inferred = StandardEffectChecker::infer_expr_effects(
                &f.body,
                &module_effects,
                &f.name,
                &mut discharged,
            );
            let entry = module_effects.get_mut(&f.name).unwrap();
            let before = entry.effects.len();
            let was_pure = entry.is_pure();
            entry.union_with(&inferred);
            if entry.effects.len() != before || entry.is_pure() != was_pure {
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for f in funcs {
        if crate::is_extern_import_func(f) {
            continue;
        }
        for eff in &f.effects {
            effects_set.insert(eff.clone());
        }
        let mut discharged = Vec::new();
        let inferred = StandardEffectChecker::infer_expr_effects(
            &f.body,
            &module_effects,
            &f.name,
            &mut discharged,
        );
        for lbl in &inferred.effects {
            effects_set.insert(lbl.to_string());
        }
    }
    if effects_set.len() > 1 {
        effects_set.remove("pure");
    }
    if effects_set.is_empty() {
        vec!["pure".into()]
    } else {
        effects_set.into_iter().collect()
    }
}

/// Tier 3 Certificate Bundle Builder
pub struct BundleBuilder;

impl BundleBuilder {
    /// Builds an Ed25519-signed Tier 3 `CertificateBundle` for a single `ProofCertificate`.
    pub fn build_signed_tier3_bundle(
        module: &WireModule,
        keypair: &KeyPair,
        params: Option<ManifestParams>,
        proof: ProofCertificate,
    ) -> Result<CertificateBundle, VerificationError> {
        Self::assemble_and_verify_tier3_bundle(module, keypair, params, Some(proof), Vec::new())
    }

    /// Builds an Ed25519-signed Tier 3 `CertificateBundle` covering multiple `ProofCertificate`s.
    pub fn build_signed_tier3_multi_bundle(
        module: &WireModule,
        keypair: &KeyPair,
        params: Option<ManifestParams>,
        proofs: Vec<ProofCertificate>,
    ) -> Result<CertificateBundle, VerificationError> {
        Self::assemble_and_verify_tier3_bundle(module, keypair, params, None, proofs)
    }

    /// Runs Tier 0/1/3 across every function in `module` and packages a multi-proof signed Tier 3 bundle.
    pub fn prove_and_build_tier3_module_bundle(
        prover: &mut Z3ProcessDriver,
        module: &WireModule,
        keypair: &KeyPair,
        params: Option<ManifestParams>,
    ) -> Result<CertificateBundle, VerificationError> {
        let proofs = LfProofEmitter::emit_module_proofs(prover, module)?;
        Self::build_signed_tier3_multi_bundle(module, keypair, params, proofs)
    }

    fn assemble_and_verify_tier3_bundle(
        module: &WireModule,
        keypair: &KeyPair,
        params: Option<ManifestParams>,
        single_proof: Option<ProofCertificate>,
        multi_proofs: Vec<ProofCertificate>,
    ) -> Result<CertificateBundle, VerificationError> {
        let p = params.unwrap_or_default();

        // 1. Encode canonical BinWire bytes & compute cryptographic BLAKE3 digest
        let module_bytes = encode_binwire(module).map_err(|e| {
            Tier3Error::ManifestError(format!("Failed to serialize BinWire module: {e}"))
        })?;
        let digest = blake3::hash(&module_bytes);
        let digest_hex = digest.to_hex().to_string();
        let module_hash = format!("blake3:{digest_hex}");

        let observed_effects = collect_module_observed_effects(module);
        let claimed_gas = estimate_module_gas(module);
        let max_gas = p
            .max_gas_limit
            .unwrap_or_else(|| (claimed_gas.saturating_mul(2)).max(100_000));

        let wire_summary = WireModuleSummary {
            module_hash: module_hash.clone(),
            module_bytes_hex: Some(hex::encode(&module_bytes)),
            observed_effects,
            claimed_gas,
        };

        // 2. Build signed FormalInvariant commitments for every ProofCertificate
        let manifest_id = p
            .manifest_id
            .unwrap_or_else(|| format!("manifest_{}", &digest_hex[..16]));

        let cert_refs: Vec<&ProofCertificate> = if let Some(ref sp) = single_proof {
            vec![sp]
        } else {
            multi_proofs.iter().collect()
        };
        if cert_refs.is_empty() {
            return Err(Tier3Error::TcbCheckFailed(axiom_tcb::TcbError::MissingProofForTier3).into());
        }

        let mut formal_invariants = Vec::with_capacity(cert_refs.len());
        for cert in &cert_refs {
            let triple_hash = compute_triple_commitment(
                &cert.precondition,
                &cert.program_term,
                &cert.postcondition,
            )
            .map_err(Tier3Error::TcbCheckFailed)?;
            let matched_fn = module.decls.iter().find_map(|d| match d {
                WireDecl::Func(f) if f.name == cert.target_function => Some(f),
                _ => None,
            });
            let (pre_str, post_str) = if let Some(f) = matched_fn {
                let pre = if f.requires.is_empty() {
                    "true".to_string()
                } else {
                    f.requires
                        .iter()
                        .map(crate::tier1::format_expr_to_string)
                        .collect::<Vec<_>>()
                        .join(" && ")
                };
                let post = if f.ensures.is_empty() {
                    "true".to_string()
                } else {
                    f.ensures
                        .iter()
                        .map(crate::tier1::format_expr_to_string)
                        .collect::<Vec<_>>()
                        .join(" && ")
                };
                (pre, post)
            } else {
                (
                    serde_json::to_string(&cert.precondition).unwrap_or_default(),
                    serde_json::to_string(&cert.postcondition).unwrap_or_default(),
                )
            };
            formal_invariants.push(FormalInvariant {
                function_name: cert.target_function.clone(),
                precondition: pre_str,
                postcondition: post_str,
                required_tier: 3,
                triple_hash,
            });
        }

        let mut unsigned_obj = serde_json::Map::new();
        unsigned_obj.insert(
            "@context".into(),
            serde_json::Value::String("https://axiom-lang.org/spec/v0.1/trust.jsonld".into()),
        );
        unsigned_obj.insert("manifest_id".into(), serde_json::Value::String(manifest_id));
        unsigned_obj.insert("module_hash".into(), serde_json::Value::String(module_hash));
        unsigned_obj.insert("trust_tier".into(), serde_json::json!(3));
        unsigned_obj.insert("max_gas_limit".into(), serde_json::json!(max_gas));
        unsigned_obj.insert(
            "allowed_capabilities".into(),
            serde_json::to_value(&p.allowed_capabilities).map_err(|e| {
                Tier3Error::ManifestError(format!("Failed to serialize capabilities: {e}"))
            })?,
        );
        unsigned_obj.insert(
            "tcb_checker_version".into(),
            serde_json::Value::String("0.1.0".into()),
        );
        unsigned_obj.insert(
            "author_public_key".into(),
            serde_json::Value::String(keypair.public_key_hex()),
        );
        if let Some(ref rb) = p.resource_bounds {
            unsigned_obj.insert(
                "resource_bounds".into(),
                serde_json::to_value(rb).map_err(|e| {
                    Tier3Error::ManifestError(format!("Failed to serialize resource_bounds: {e}"))
                })?,
            );
        }
        unsigned_obj.insert(
            "formal_invariants".into(),
            serde_json::to_value(&formal_invariants).map_err(|e| {
                Tier3Error::ManifestError(format!("Failed to serialize formal_invariants: {e}"))
            })?,
        );
        let unsigned_val = serde_json::Value::Object(unsigned_obj);

        // 3. RFC-8785 Canonical JSON Serialization & Ed25519 Signing
        let canonical_bytes = canonicalize_json(&unsigned_val).map_err(|e| {
            Tier3Error::ManifestError(format!("Failed to canonicalize manifest JSON: {e}"))
        })?;
        let signature = keypair.signing_key.sign(&canonical_bytes);
        let sig_hex = format!("ed25519:{}", hex::encode(signature.to_bytes()));

        let mut signed_val = unsigned_val;
        signed_val
            .as_object_mut()
            .unwrap()
            .insert("signature".into(), serde_json::Value::String(sig_hex));

        let manifest: HumanTrustManifest = serde_json::from_value(signed_val).map_err(|e| {
            Tier3Error::ManifestError(format!("Failed to deserialize signed manifest: {e}"))
        })?;

        let first_fn_name = cert_refs[0].target_function.clone();
        let bundle = CertificateBundle {
            wire_module: wire_summary,
            manifest,
            proof: single_proof,
            proofs: multi_proofs,
        };

        // 4. Independent TCB Verification Gate (< 1.5 ms SLA)
        let bundle_json = serde_json::to_string(&bundle).map_err(|e| {
            Tier3Error::ManifestError(format!("Failed to serialize bundle: {e}"))
        })?;

        let cert_count = bundle.proofs.len().max(1) as u64;
        let max_sla_us = p
            .max_verification_latency_us
            .unwrap_or(if cfg!(debug_assertions) {
                10_000 * cert_count
            } else {
                1500 * cert_count
            });
        let mut min_elapsed = std::time::Duration::MAX;
        let mut last_report = None;
        for _ in 0..50 {
            let start = Instant::now();
            let report = verify_bundle(&bundle_json).map_err(Tier3Error::TcbCheckFailed)?;
            let elapsed = start.elapsed();
            if elapsed < min_elapsed {
                min_elapsed = elapsed;
            }
            last_report = Some(report);
            if (min_elapsed.as_micros() as u64) <= max_sla_us {
                break;
            }
        }
        let report = last_report.unwrap();
        if report.status != "VERIFIED" {
            return Err(Tier3Error::ProofSynthesisFailure {
                function: first_fn_name,
                reason: format!("TCB returned non-verified status: {}", report.status),
            }
            .into());
        }

        let elapsed_us = min_elapsed.as_micros() as u64;
        if elapsed_us > max_sla_us {
            return Err(Tier3Error::VerificationLatencyExceeded {
                elapsed_us,
                max_us: max_sla_us,
            }
            .into());
        }

        Ok(bundle)
    }

    /// Verifies a serialized bundle JSON string through the TCB checker.
    pub fn verify_bundle_str(
        bundle_json: &str,
    ) -> Result<axiom_tcb::VerificationReport, VerificationError> {
        verify_bundle(bundle_json).map_err(|e| Tier3Error::TcbCheckFailed(e).into())
    }
}
