#![forbid(unsafe_code)]

//! Signed AXIOM Gate Policy Envelope (`gate.policy.json`) & `CapabilitySandboxPolicy` Bridge.

use std::collections::BTreeMap;
use std::fs;
use std::path::{Component, Path, PathBuf};

use axiom_ffi::{AllowedHttpRoute, CapabilitySandboxPolicy, SecretHeaderBinding};
use axiom_tcb::HumanTrustManifest;
use serde::{Deserialize, Serialize};

use crate::error::GateError;

/// Canonical schema version for signed `gate.policy.json` envelopes.
pub const GATE_POLICY_SCHEMA_VERSION: &str = "axiom-gate/v1";

/// Commercial / distribution tier governing whether an offline Pro license is required.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize, Default)]
#[serde(rename_all = "snake_case")]
pub enum PackTier {
    #[default]
    Core,
    ProQuant,
    ProGithub,
    ProCsv,
    ProAll,
}

impl PackTier {
    /// Returns `true` iff this pack requires a verified `GATE-PRO-V1` offline license.
    pub fn is_pro(self) -> bool {
        !matches!(self, Self::Core)
    }

    /// Canonical snake_case identifier matching JSON and license tier strings.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Core => "core",
            Self::ProQuant => "pro_quant",
            Self::ProGithub => "pro_github",
            Self::ProCsv => "pro_csv",
            Self::ProAll => "pro_all",
        }
    }

    /// Parses a pack tier identifier case-insensitively.
    pub fn from_str_loose(s: &str) -> Result<Self, GateError> {
        match s.trim().to_ascii_lowercase().as_str() {
            "core" | "free" => Ok(Self::Core),
            "pro_quant" | "quant" => Ok(Self::ProQuant),
            "pro_github" | "github" => Ok(Self::ProGithub),
            "pro_csv" | "csv" => Ok(Self::ProCsv),
            "pro_all" | "pro" | "all" => Ok(Self::ProAll),
            other => Err(GateError::PolicyInvalid(format!(
                "Unknown pack_tier '{other}' (expected core|pro_quant|pro_github|pro_csv|pro_all)"
            ))),
        }
    }
}

fn default_true() -> bool {
    true
}

fn default_schema_version() -> String {
    GATE_POLICY_SCHEMA_VERSION.to_string()
}

fn default_backend() -> String {
    "wasm".to_string()
}

fn default_fuel_limit() -> u64 {
    50_000_000
}

fn default_rate_limit() -> u32 {
    60
}

/// Fail-closed runtime sandbox specification embedded inside `gate.policy.json`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GateSandboxSpec {
    /// Jailed filesystem root directories (relative to policy directory or absolute).
    #[serde(default)]
    pub allow_dirs: Vec<String>,
    /// Legacy coarse `host:port` allowlist (used only when `allow_routes` is empty).
    #[serde(default)]
    pub allow_hosts: Vec<String>,
    /// Fine-grained `(scheme, method, host_port, path_prefix, max_request_bytes)` allowlist.
    #[serde(default)]
    pub allow_routes: Vec<AllowedHttpRoute>,
    /// Blocks private, loopback, link-local, metadata, and CGNAT IPs on outbound HTTP/HTTPS.
    #[serde(default = "default_true")]
    pub block_private_ips: bool,
    /// Zero-Secret Host Credential Broker header bindings (host injects from env; never exposed to guest).
    #[serde(default)]
    pub secret_bindings: Vec<SecretHeaderBinding>,
    /// Optional cap on readable/writable file size (`<= 16 MiB`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_file_bytes: Option<usize>,
    /// Optional HTTP connect/read/write timeout (`<= 10_000 ms`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub http_timeout_ms: Option<u64>,
    /// Optional cap on HTTP response payload size (`<= 4 MiB`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_http_response_bytes: Option<usize>,
    /// Optional cap on `3xx` redirects (`<= 10`).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub max_http_redirects: Option<usize>,
    /// Optional path to a custom PEM CA bundle (for enterprise CAs or deterministic local TLS 1.3 tests).
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub custom_ca_pem_path: Option<String>,
}

impl Default for GateSandboxSpec {
    fn default() -> Self {
        Self {
            allow_dirs: Vec::new(),
            allow_hosts: Vec::new(),
            allow_routes: Vec::new(),
            block_private_ips: true,
            secret_bindings: Vec::new(),
            max_file_bytes: None,
            http_timeout_ms: None,
            max_http_response_bytes: None,
            max_http_redirects: None,
            custom_ca_pem_path: None,
        }
    }
}

/// Parsing format for a host-managed mutable state parameter read from a jailed file.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HostStateFormat {
    /// Trimmed unsigned 64-bit decimal integer text file (e.g. `"1500\n"`).
    U64Text,
    /// JSON document with a JSON Pointer (e.g. `"/daily_loss_usd_cents"`) resolving to a `u64`.
    U64Json,
    /// Raw UTF-8 text read from the jailed file.
    StrText,
}

/// Host-managed mutable state binding read fresh from a jailed file in `sandbox.allow_dirs`
/// at Lock 4 — hidden from MCP `tools/list` and never overridable by untrusted LLM callers.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct HostStateArgSpec {
    /// File path resolved strictly inside `sandbox.allow_dirs` via the WASI path jail.
    pub path: String,
    /// Value parser (`u64_text`, `u64_json`, or `str_text`).
    pub format: HostStateFormat,
    /// RFC 6901 JSON Pointer (e.g. `"/daily_loss_usd_cents"`) required when `format == u64_json`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub json_pointer: Option<String>,
}

/// Complete Ed25519-signed AXIOM Gate tool policy envelope (`<tool>.gate.policy.json`).
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct GatePolicy {
    #[serde(default = "default_schema_version")]
    pub schema_version: String,
    pub tool_name: String,
    #[serde(default)]
    pub pack_tier: PackTier,
    #[serde(default)]
    pub description: String,
    pub entry_function: String,
    pub module_path: String,
    pub trust_manifest_path: String,
    pub pcc_bundle_path: String,
    pub module_blake3: String,
    pub manifest_id: String,
    #[serde(default = "default_backend")]
    pub execution_backend: String,
    #[serde(default = "default_fuel_limit")]
    pub fuel_limit: u64,
    #[serde(default = "default_rate_limit")]
    pub rate_limit_per_minute: u32,
    #[serde(default)]
    pub sandbox: GateSandboxSpec,
    #[serde(default = "default_input_schema")]
    pub input_schema: serde_json::Value,
    #[serde(default)]
    pub arg_mapping: Vec<String>,
    /// Ed25519-signed host-injected static parameter values (omitted from LLM `input_schema`;
    /// any LLM attempt to pass or override a pinned parameter fails closed at Lock 4).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub pinned_args: BTreeMap<String, serde_json::Value>,
    /// Ed25519-signed host-managed mutable state bindings read from jailed `allow_dirs` files
    /// at call time (omitted from LLM `input_schema`; LLM override attempts fail closed at Lock 4).
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub host_state_args: BTreeMap<String, HostStateArgSpec>,
    pub signer_public_key: String,
    pub signature: String,
}

fn default_input_schema() -> serde_json::Value {
    serde_json::json!({
        "type": "object",
        "properties": {},
        "required": [],
        "additionalProperties": false
    })
}

/// Unsigned policy draft accepted by `axiom gate sign --policy <draft.json>`.
/// Any omitted cryptographic or schema fields are auto-populated during signing.
#[derive(Debug, Clone, Default, Serialize, Deserialize)]
pub struct GatePolicyDraft {
    #[serde(default)]
    pub tool_name: Option<String>,
    #[serde(default)]
    pub pack_tier: Option<PackTier>,
    #[serde(default)]
    pub description: Option<String>,
    #[serde(default)]
    pub entry_function: Option<String>,
    #[serde(default)]
    pub manifest_id: Option<String>,
    #[serde(default)]
    pub execution_backend: Option<String>,
    #[serde(default)]
    pub fuel_limit: Option<u64>,
    #[serde(default)]
    pub rate_limit_per_minute: Option<u32>,
    #[serde(default)]
    pub sandbox: GateSandboxSpec,
    #[serde(default)]
    pub input_schema: Option<serde_json::Value>,
    #[serde(default)]
    pub arg_mapping: Option<Vec<String>>,
    #[serde(default)]
    pub pinned_args: BTreeMap<String, serde_json::Value>,
    #[serde(default)]
    pub host_state_args: BTreeMap<String, HostStateArgSpec>,
}

/// Checks strict `"blake3:<64 hex>"` digest format.
pub fn is_valid_blake3_string(s: &str) -> bool {
    let Some(hex_part) = s.strip_prefix("blake3:") else {
        return false;
    };
    hex_part.len() == 64 && hex_part.bytes().all(|b| b.is_ascii_hexdigit())
}

/// Lexically resolves a potentially relative path against `base_dir`, avoiding uncleaned `.` / `..` segments.
pub fn resolve_relative_path(base_dir: &Path, raw: &str) -> Result<PathBuf, GateError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() || trimmed.contains('\0') {
        return Err(GateError::PolicyInvalid(
            "Policy path entry cannot be empty or contain NUL bytes".into(),
        ));
    }
    let candidate = Path::new(trimmed);
    let joined = if candidate.is_absolute() {
        candidate.to_path_buf()
    } else {
        base_dir.join(candidate)
    };
    Ok(lexical_clean_path(&joined))
}

fn lexical_clean_path(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push(comp.as_os_str());
                }
            }
            other => out.push(other.as_os_str()),
        }
    }
    out
}

impl GatePolicy {
    /// Loads and deserializes a `GatePolicy` JSON file from disk.
    pub fn load_from_file(path: &Path) -> Result<Self, GateError> {
        let raw = fs::read_to_string(path).map_err(|e| {
            GateError::PolicyInvalid(format!(
                "Failed reading policy file '{}': {e}",
                path.display()
            ))
        })?;
        serde_json::from_str(&raw).map_err(|e| {
            GateError::PolicyInvalid(format!(
                "Malformed policy JSON in '{}': {e}",
                path.display()
            ))
        })
    }

    /// Validates all non-signature fields (used before signing).
    pub fn validate_structure_unsigned(&self) -> Result<(), GateError> {
        if self.schema_version.trim() != GATE_POLICY_SCHEMA_VERSION {
            return Err(GateError::PolicyInvalid(format!(
                "Unsupported schema_version '{}' (expected '{GATE_POLICY_SCHEMA_VERSION}')",
                self.schema_version
            )));
        }
        if self.tool_name.trim().is_empty()
            || !self
                .tool_name
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '-')
        {
            return Err(GateError::PolicyInvalid(format!(
                "Invalid tool_name '{}': must be non-empty alphanumeric/'_'/'-'",
                self.tool_name
            )));
        }
        if self.entry_function.trim().is_empty() {
            return Err(GateError::PolicyInvalid(format!(
                "Policy for '{}' has empty entry_function",
                self.tool_name
            )));
        }
        if !is_valid_blake3_string(&self.module_blake3) {
            return Err(GateError::PolicyInvalid(format!(
                "Policy for '{}' has invalid module_blake3 '{}' (expected blake3:<64 hex>)",
                self.tool_name, self.module_blake3
            )));
        }
        if self.manifest_id.trim().is_empty() {
            return Err(GateError::PolicyInvalid(format!(
                "Policy for '{}' has empty manifest_id",
                self.tool_name
            )));
        }
        if self.signer_public_key.trim().is_empty() {
            return Err(GateError::PolicyInvalid(format!(
                "Policy for '{}' is missing signer_public_key",
                self.tool_name
            )));
        }
        if self.fuel_limit == 0 {
            return Err(GateError::PolicyInvalid(format!(
                "Policy for '{}' must declare fuel_limit > 0",
                self.tool_name
            )));
        }
        if self.execution_backend != "wasm" {
            return Err(GateError::PolicyInvalid(format!(
                "Policy for '{}' requests unsupported execution_backend '{}' (only 'wasm' is supported in zero-trust Gate mode)",
                self.tool_name, self.execution_backend
            )));
        }
        // Reject wildcards in allow_hosts and empty/NUL allow_dirs
        for dir in &self.sandbox.allow_dirs {
            if dir.trim().is_empty() || dir.contains('\0') {
                return Err(GateError::PolicyInvalid(format!(
                    "Policy for '{}' has invalid allow_dirs entry",
                    self.tool_name
                )));
            }
        }
        for host in &self.sandbox.allow_hosts {
            let trimmed = host.trim();
            if trimmed.is_empty() || trimmed.contains('*') || trimmed.contains("://") {
                return Err(GateError::PolicyInvalid(format!(
                    "Policy for '{}' has invalid allow_hosts entry '{host}' (wildcards/schemes forbidden)",
                    self.tool_name
                )));
            }
        }
        for route in &self.sandbox.allow_routes {
            let sch = route.scheme.trim().to_ascii_lowercase();
            if sch != "http" && sch != "https" {
                return Err(GateError::PolicyInvalid(format!(
                    "Policy for '{}' has invalid allow_routes scheme '{}'",
                    self.tool_name, route.scheme
                )));
            }
            if route.host_port.contains('*') || route.host_port.trim().is_empty() {
                return Err(GateError::PolicyInvalid(format!(
                    "Policy for '{}' has invalid allow_routes host_port '{}'",
                    self.tool_name, route.host_port
                )));
            }
            if let Some(ref ct) = route.content_type {
                if ct.is_empty()
                    || ct
                        .bytes()
                        .any(|b| b == b'\r' || b == b'\n' || b == 0 || b < 0x20 || b == 0x7F)
                {
                    return Err(GateError::PolicyInvalid(format!(
                        "Policy for '{}' has invalid allow_routes content_type",
                        self.tool_name
                    )));
                }
            }
        }
        // Validate `pinned_args` and `host_state_args`: disjoint, well-formed, and NEVER exposed
        // in untrusted LLM `input_schema`.
        for key in self.pinned_args.keys() {
            if key.trim().is_empty() {
                return Err(GateError::PolicyInvalid(format!(
                    "Policy for '{}' contains an empty pinned_args key",
                    self.tool_name
                )));
            }
            if self.host_state_args.contains_key(key) {
                return Err(GateError::PolicyInvalid(format!(
                    "Policy for '{}' declares '{key}' in both pinned_args and host_state_args",
                    self.tool_name
                )));
            }
        }
        for (key, spec) in &self.host_state_args {
            if key.trim().is_empty() {
                return Err(GateError::PolicyInvalid(format!(
                    "Policy for '{}' contains an empty host_state_args key",
                    self.tool_name
                )));
            }
            if spec.path.trim().is_empty() || spec.path.contains('\0') {
                return Err(GateError::PolicyInvalid(format!(
                    "Policy for '{}' has invalid host_state_args path for '{key}'",
                    self.tool_name
                )));
            }
            if spec.format == HostStateFormat::U64Json {
                let ptr = spec.json_pointer.as_deref().unwrap_or("");
                if ptr.is_empty() || !ptr.starts_with('/') {
                    return Err(GateError::PolicyInvalid(format!(
                        "Policy for '{}' host_state_args '{key}' with format u64_json requires a '/' json_pointer",
                        self.tool_name
                    )));
                }
            }
        }
        if let Some(schema_obj) = self.input_schema.as_object() {
            if let Some(props) = schema_obj.get("properties").and_then(|v| v.as_object()) {
                for key in self.pinned_args.keys().chain(self.host_state_args.keys()) {
                    if props.contains_key(key) {
                        return Err(GateError::PolicyInvalid(format!(
                            "Policy for '{}' must not expose host-pinned parameter '{key}' in LLM input_schema.properties",
                            self.tool_name
                        )));
                    }
                }
            }
            if let Some(req) = schema_obj.get("required").and_then(|v| v.as_array()) {
                for r in req.iter().filter_map(|v| v.as_str()) {
                    if self.pinned_args.contains_key(r) || self.host_state_args.contains_key(r) {
                        return Err(GateError::PolicyInvalid(format!(
                            "Policy for '{}' must not expose host-pinned parameter '{r}' in LLM input_schema.required",
                            self.tool_name
                        )));
                    }
                }
            }
        }
        Ok(())
    }

    /// Validates full signed policy structure (including non-empty `signature`).
    pub fn validate_structure(&self) -> Result<(), GateError> {
        self.validate_structure_unsigned()?;
        if self.signature.trim().is_empty() {
            return Err(GateError::PolicyInvalid(format!(
                "Policy for '{}' is missing Ed25519 signature",
                self.tool_name
            )));
        }
        Ok(())
    }

    /// Enforces Lock 3 cross-binding between signed `GatePolicy` and TCB-verified `HumanTrustManifest`.
    pub fn validate_against_manifest(
        &self,
        manifest: &HumanTrustManifest,
    ) -> Result<(), GateError> {
        if !self.module_blake3.eq_ignore_ascii_case(&manifest.module_hash) {
            return Err(GateError::HashMismatch(format!(
                "Policy module_blake3 '{}' does not match TCB-verified manifest module_hash '{}' for tool '{}'",
                self.module_blake3, manifest.module_hash, self.tool_name
            )));
        }
        if !self.manifest_id.is_empty() && self.manifest_id != manifest.manifest_id {
            return Err(GateError::HashMismatch(format!(
                "Policy manifest_id '{}' does not match verified manifest_id '{}' for tool '{}'",
                self.manifest_id, manifest.manifest_id, self.tool_name
            )));
        }
        Ok(())
    }

    /// Translates this verified `GatePolicy` + TCB-verified `HumanTrustManifest` into an
    /// `axiom_ffi::CapabilitySandboxPolicy`, resolving relative paths cleanly against `base_dir`.
    pub fn to_capability_sandbox_policy(
        &self,
        manifest: &HumanTrustManifest,
        base_dir: &Path,
    ) -> Result<CapabilitySandboxPolicy, GateError> {
        self.validate_against_manifest(manifest)?;

        let mut resolved_dirs = Vec::with_capacity(self.sandbox.allow_dirs.len());
        for raw_dir in &self.sandbox.allow_dirs {
            let resolved = resolve_relative_path(base_dir, raw_dir)?;
            resolved_dirs.push(resolved);
        }

        let mut policy = CapabilitySandboxPolicy::from_verified_manifest(manifest)
            .with_allow_dirs(resolved_dirs)
            .with_allow_hosts(self.sandbox.allow_hosts.iter().cloned())
            .with_allow_routes(self.sandbox.allow_routes.iter().cloned())
            .with_block_private_ips(self.sandbox.block_private_ips)
            .with_secret_bindings(self.sandbox.secret_bindings.iter().cloned());

        if let Some(max_file) = self.sandbox.max_file_bytes {
            policy = policy.with_max_file_bytes(max_file);
        }
        if let Some(timeout_ms) = self.sandbox.http_timeout_ms {
            policy = policy.with_http_timeout_ms(timeout_ms);
        }
        if let Some(max_resp) = self.sandbox.max_http_response_bytes {
            policy = policy.with_max_http_response_bytes(max_resp);
        }
        if let Some(max_redir) = self.sandbox.max_http_redirects {
            policy = policy.with_max_http_redirects(max_redir);
        }
        if let Some(ref pem_rel) = self.sandbox.custom_ca_pem_path {
            if !pem_rel.trim().is_empty() {
                let pem_path = resolve_relative_path(base_dir, pem_rel)?;
                let pem_bytes = fs::read(&pem_path).map_err(|e| {
                    GateError::PolicyInvalid(format!(
                        "Failed reading custom_ca_pem_path '{}': {e}",
                        pem_path.display()
                    ))
                })?;
                policy = policy.with_custom_ca_pem(pem_bytes);
            }
        }

        Ok(policy)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_manifest(hash: &str) -> HumanTrustManifest {
        HumanTrustManifest {
            context: "https://axiom-lang.org/spec/v0.1/trust.jsonld".into(),
            manifest_id: "axiom_gate_test_manifest".into(),
            module_hash: hash.into(),
            trust_tier: 3,
            max_gas_limit: 50_000_000,
            allowed_capabilities: vec!["fs.read".into(), "net.http".into(), "clock".into()],
            tcb_checker_version: "0.1.0".into(),
            author_public_key: format!("ed25519:{}", "1".repeat(64)),
            resource_bounds: None,
            formal_invariants: Vec::new(),
            signature: format!("ed25519:{}", "2".repeat(128)),
        }
    }

    #[test]
    fn test_policy_hash_mismatch_rejected_with_e0731() {
        let hash_a = format!("blake3:{}", "a".repeat(64));
        let hash_b = format!("blake3:{}", "b".repeat(64));
        let policy = GatePolicy {
            schema_version: GATE_POLICY_SCHEMA_VERSION.into(),
            tool_name: "demo_tool".into(),
            pack_tier: PackTier::Core,
            description: "demo".into(),
            entry_function: "run".into(),
            module_path: "demo.axiom".into(),
            trust_manifest_path: "demo.trust.jsonld".into(),
            pcc_bundle_path: "demo.pcc.json".into(),
            module_blake3: hash_a,
            manifest_id: "axiom_gate_test_manifest".into(),
            execution_backend: "wasm".into(),
            fuel_limit: 10_000_000,
            rate_limit_per_minute: 30,
            sandbox: GateSandboxSpec::default(),
            input_schema: default_input_schema(),
            arg_mapping: Vec::new(),
            pinned_args: BTreeMap::new(),
            host_state_args: BTreeMap::new(),
            signer_public_key: format!("ed25519:{}", "1".repeat(64)),
            signature: format!("ed25519:{}", "2".repeat(128)),
        };

        let err = policy
            .to_capability_sandbox_policy(&sample_manifest(&hash_b), Path::new("."))
            .expect_err("mismatched module_blake3 must fail closed");
        assert_eq!(err.diagnostic_code(), "E0731_GATE_HASH_MISMATCH");
    }

    #[test]
    fn test_policy_to_capability_sandbox_policy_builds_routes_and_dirs() {
        let hash = format!("blake3:{}", "c".repeat(64));
        let policy = GatePolicy {
            schema_version: GATE_POLICY_SCHEMA_VERSION.into(),
            tool_name: "refund_tool".into(),
            pack_tier: PackTier::Core,
            description: "refunds".into(),
            entry_function: "process_refund".into(),
            module_path: "refund.axiom".into(),
            trust_manifest_path: "refund.trust.jsonld".into(),
            pcc_bundle_path: "refund.pcc.json".into(),
            module_blake3: hash.clone(),
            manifest_id: "axiom_gate_test_manifest".into(),
            execution_backend: "wasm".into(),
            fuel_limit: 50_000_000,
            rate_limit_per_minute: 30,
            sandbox: GateSandboxSpec {
                allow_dirs: vec!["./data/refunds".into()],
                allow_hosts: Vec::new(),
                allow_routes: vec![AllowedHttpRoute::new(
                    "https",
                    "POST",
                    "api.stripe.com:443",
                    "/v1/refunds",
                )],
                block_private_ips: true,
                secret_bindings: vec![SecretHeaderBinding::new(
                    "https",
                    "api.stripe.com:443",
                    "/v1/refunds",
                    "Authorization",
                    "STRIPE_API_KEY",
                    "Bearer ",
                )],
                ..Default::default()
            },
            input_schema: default_input_schema(),
            arg_mapping: vec!["order_id".into()],
            pinned_args: BTreeMap::new(),
            host_state_args: BTreeMap::new(),
            signer_public_key: format!("ed25519:{}", "1".repeat(64)),
            signature: format!("ed25519:{}", "2".repeat(128)),
        };

        let base = std::env::temp_dir().join("axiom_gate_pol_test");
        let cap = policy
            .to_capability_sandbox_policy(&sample_manifest(&hash), &base)
            .expect("convert policy");
        assert!(cap.block_private_ips);
        assert_eq!(cap.allow_routes.len(), 1);
        assert_eq!(cap.secret_bindings.len(), 1);
        assert_eq!(cap.allow_dirs, vec![base.join("data").join("refunds")]);
        assert!(cap.is_capability_allowed("fs.read"));
        assert!(cap.is_capability_allowed("net.http"));
    }
}
