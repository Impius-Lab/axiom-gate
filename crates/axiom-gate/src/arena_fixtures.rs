#![forbid(unsafe_code)]

//! Embedded Z3-verified Tier 3 PCC bundles and standalone `.axiom` fixtures for the
//! 10-vector live Attack Arena (`AG-10`: 100% offline execution with ZERO Z3 dependency).

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};

use axiom_tcb::CertificateBundle;

use crate::crypto::{sign_policy_document, sign_trust_manifest, GateKeypair};
use crate::error::GateError;
use crate::policy::{
    GatePolicy, GateSandboxSpec, HostStateArgSpec, PackTier, GATE_POLICY_SCHEMA_VERSION,
};

pub struct ArenaEmbeddedTool {
    pub tool_name: &'static str,
    pub entry_function: &'static str,
    pub source_axiom: &'static str,
    pub pcc_bundle_json: &'static str,
}

pub const ARENA_EMBEDDED_TOOLS: &[ArenaEmbeddedTool] = &[
    ArenaEmbeddedTool {
        tool_name: "secret_safe_reader",
        entry_function: "read_safe_file",
        source_axiom: include_str!("arena_fixtures/secret_safe_reader.axiom"),
        pcc_bundle_json: include_str!("arena_fixtures/secret_safe_reader.pcc.json"),
    },
    ArenaEmbeddedTool {
        tool_name: "allowlisted_webhook_sender",
        entry_function: "send_alert_webhook",
        source_axiom: include_str!("arena_fixtures/allowlisted_webhook_sender.axiom"),
        pcc_bundle_json: include_str!("arena_fixtures/allowlisted_webhook_sender.pcc.json"),
    },
    ArenaEmbeddedTool {
        tool_name: "capped_refund_guard",
        entry_function: "process_refund",
        source_axiom: include_str!("arena_fixtures/capped_refund_guard.axiom"),
        pcc_bundle_json: include_str!("arena_fixtures/capped_refund_guard.pcc.json"),
    },
    ArenaEmbeddedTool {
        tool_name: "jailed_report_writer",
        entry_function: "write_safe_report",
        source_axiom: include_str!("arena_fixtures/jailed_report_writer.axiom"),
        pcc_bundle_json: include_str!("arena_fixtures/jailed_report_writer.pcc.json"),
    },
    ArenaEmbeddedTool {
        tool_name: "quant_order_guard",
        entry_function: "submit_guarded_order",
        source_axiom: include_str!("arena_fixtures/quant_order_guard.axiom"),
        pcc_bundle_json: include_str!("arena_fixtures/quant_order_guard.pcc.json"),
    },
];

pub fn embedded_arena_tool(tool_name: &str) -> Result<&'static ArenaEmbeddedTool, GateError> {
    ARENA_EMBEDDED_TOOLS
        .iter()
        .find(|t| t.tool_name == tool_name)
        .ok_or_else(|| GateError::ToolNotFound(format!("Unknown arena tool fixture '{tool_name}'")))
}

/// Materializes an embedded Z3-proven Tier 3 arena tool into `fixtures_dir` / `policies_dir`,
/// re-signing ONLY the manifest and policy envelope with `arena_kp` (100% pure Ed25519, ZERO Z3)
/// while keeping the real frozen `axiom-tcb` LF proof bundle and real `.axiom -> Wasm` compilation intact.
#[allow(clippy::too_many_arguments)]
pub fn materialize_offline_arena_policy(
    tool_name: &str,
    pack_tier: PackTier,
    sandbox: GateSandboxSpec,
    pinned_args: BTreeMap<String, serde_json::Value>,
    host_state_args: BTreeMap<String, HostStateArgSpec>,
    input_schema: serde_json::Value,
    arg_mapping: Vec<String>,
    arena_kp: &GateKeypair,
    fixtures_dir: &Path,
    policies_dir: &Path,
) -> Result<(PathBuf, GatePolicy), GateError> {
    let embedded = embedded_arena_tool(tool_name)?;

    let src_path = fixtures_dir.join(format!("{tool_name}.axiom"));
    fs::write(&src_path, embedded.source_axiom).map_err(|e| {
        GateError::IoError(format!(
            "Failed writing offline arena source '{}': {e}",
            src_path.display()
        ))
    })?;

    let mut bundle_val: serde_json::Value = serde_json::from_str(embedded.pcc_bundle_json)
        .map_err(|e| {
            GateError::UntrustedCertificate(format!(
                "Corrupt embedded arena PCC bundle for '{tool_name}': {e}"
            ))
        })?;
    let manifest_val = bundle_val.get_mut("manifest").ok_or_else(|| {
        GateError::UntrustedCertificate(format!(
            "Embedded arena PCC bundle for '{tool_name}' missing manifest object"
        ))
    })?;
    sign_trust_manifest(manifest_val, arena_kp)?;

    let trust_json_pretty = serde_json::to_string_pretty(manifest_val).map_err(|e| {
        GateError::UntrustedCertificate(format!(
            "Failed serializing arena trust manifest for '{tool_name}': {e}"
        ))
    })?;
    let pcc_json_pretty = serde_json::to_string_pretty(&bundle_val).map_err(|e| {
        GateError::UntrustedCertificate(format!(
            "Failed serializing arena PCC bundle for '{tool_name}': {e}"
        ))
    })?;

    let trust_bytes = format!("{trust_json_pretty}\n");
    let pcc_bytes = format!("{pcc_json_pretty}\n");

    let bundle: CertificateBundle = serde_json::from_str(&pcc_bytes).map_err(|e| {
        GateError::UntrustedCertificate(format!(
            "Invalid re-signed arena CertificateBundle for '{tool_name}': {e}"
        ))
    })?;

    let pcc_blake3 = format!("blake3:{}", blake3::hash(pcc_bytes.as_bytes()).to_hex());
    let trust_manifest_blake3 = format!("blake3:{}", blake3::hash(trust_bytes.as_bytes()).to_hex());

    let trust_file_name = format!("{tool_name}.trust.jsonld");
    let pcc_file_name = format!("{tool_name}.pcc.json");
    let policy_file_name = format!("{tool_name}.gate.policy.json");

    let trust_out = policies_dir.join(&trust_file_name);
    let pcc_out = policies_dir.join(&pcc_file_name);
    let policy_out = policies_dir.join(&policy_file_name);

    fs::write(&trust_out, trust_bytes.as_bytes()).map_err(|e| {
        GateError::IoError(format!("Failed writing '{}': {e}", trust_out.display()))
    })?;
    fs::write(&pcc_out, pcc_bytes.as_bytes())
        .map_err(|e| GateError::IoError(format!("Failed writing '{}': {e}", pcc_out.display())))?;

    let rel_mod_path = format!("../fixtures/{tool_name}.axiom");
    let mut policy = GatePolicy {
        schema_version: GATE_POLICY_SCHEMA_VERSION.to_string(),
        tool_name: tool_name.to_string(),
        pack_tier,
        description: format!(
            "Offline Z3-verified Tier 3 arena fixture '{}' (entry: {})",
            tool_name, embedded.entry_function
        ),
        entry_function: embedded.entry_function.to_string(),
        module_path: rel_mod_path,
        trust_manifest_path: trust_file_name,
        pcc_bundle_path: pcc_file_name,
        module_blake3: bundle.manifest.module_hash.clone(),
        pcc_blake3,
        trust_manifest_blake3,
        manifest_id: bundle.manifest.manifest_id.clone(),
        execution_backend: "wasm".to_string(),
        fuel_limit: 50_000_000,
        rate_limit_per_minute: 60,
        sandbox,
        input_schema,
        arg_mapping,
        pinned_args,
        host_state_args,
        signer_public_key: String::new(),
        signature: String::new(),
    };
    sign_policy_document(&mut policy, arena_kp)?;

    let policy_json = serde_json::to_string_pretty(&policy).map_err(|e| {
        GateError::PolicyInvalid(format!("Failed serializing arena GatePolicy: {e}"))
    })?;
    fs::write(&policy_out, format!("{policy_json}\n")).map_err(|e| {
        GateError::IoError(format!("Failed writing '{}': {e}", policy_out.display()))
    })?;

    Ok((policy_out, policy))
}

#[cfg(test)]
mod tests {
    use super::*;
    use axiom_codec::binwire::encode_binwire;
    use axiom_codec::isomorphism::surface_to_wire;
    use axiom_codec::monomorphize::monomorphize_surface_module;
    use axiom_codec::parser::parse_surface;
    use axiom_tcb::{verify_bundle, verify_manifest_signature};

    #[test]
    fn test_all_embedded_arena_pcc_fixtures_verify_offline_against_frozen_tcb_and_binwire() {
        let kp = GateKeypair::from_seed([0x77u8; 32]);
        for tool in ARENA_EMBEDDED_TOOLS {
            let parsed = parse_surface(tool.source_axiom).expect("parse embedded arena .axiom");
            let mono = monomorphize_surface_module(&parsed).expect("monomorphize arena .axiom");
            let wire = surface_to_wire(&mono).expect("wire lower arena .axiom");
            let binwire = encode_binwire(&wire).expect("binwire encode arena .axiom");
            let expected_hash = format!("blake3:{}", blake3::hash(&binwire).to_hex());

            let mut bundle_val: serde_json::Value =
                serde_json::from_str(tool.pcc_bundle_json).expect("parse embedded pcc.json");
            sign_trust_manifest(&mut bundle_val["manifest"], &kp).expect("re-sign manifest");
            let pcc_str = serde_json::to_string(&bundle_val).unwrap();
            let rep = verify_bundle(&pcc_str).expect("frozen axiom-tcb verify_bundle must accept");
            assert_eq!(rep.status, "VERIFIED");
            assert_eq!(rep.trust_tier, 3);

            let trust_str = serde_json::to_string(&bundle_val["manifest"]).unwrap();
            let man =
                verify_manifest_signature(&trust_str).expect("frozen verify_manifest_signature");
            assert_eq!(
                man.module_hash, expected_hash,
                "Embedded arena fixture '{}' module_hash drifted from live BinWire hash",
                tool.tool_name
            );
        }
    }
}
