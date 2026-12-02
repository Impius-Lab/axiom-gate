#![forbid(unsafe_code)]

//! AXIOM Gate — Proof-Carrying AI Agent Tool Firewall (`crates/axiom-gate`).
//!
//! Enforces a 6-lock fail-closed cryptographic and formal-verification boundary between
//! untrusted LLMs/MCP clients and real host resources (files, HTTPS APIs, secret credentials):
//! 1. Ed25519 Signed `gate.policy.json` Envelope + Trusted Org Keyring + Offline Pro License
//! 2. Frozen `< 2,000` LoC `axiom-tcb` Tier 3 PCC & `HumanTrustManifest` Verification
//! 3. BLAKE3 Hash Cross-Pinning (`policy.module_blake3 == manifest.module_hash == BLAKE3(binwire)`)
//! 4. Strict JSON Argument Schema Validation + Anti-`Cap` Spoofing + Sliding-Window Rate Limiter
//! 5. Fuel-Metered `wasmi 2.0` + `WasiCapabilityHost` Execution (FS Jail, TLS 1.2/1.3, SSRF, Secret Broker)
//! 6. Tamper-Evident BLAKE3 Hash-Chained, Ed25519-Signed `AuditReceipt` Ledger

mod arena_fixtures;
pub mod crypto;
pub mod engine;
pub mod error;
pub mod ledger;
pub mod license;
pub mod linker;
pub mod mcp;
pub mod policy;
pub mod studio;

pub use crypto::{
    constant_time_token_eq, generate_csprng_hex_token, normalize_public_key,
    parse_json_value_no_duplicate_keys, resolve_trusted_pubkeys, sign_policy_document,
    sign_trust_manifest, verify_bytes, verify_policy_signature,
    verify_policy_signature_with_options, verify_policy_value_signature, GateKeypair,
    POLICY_SIGNING_DOMAIN,
};
pub use engine::{
    arena_scenario_catalog, derive_input_schema_and_mapping,
    derive_input_schema_and_mapping_with_pins, run_arena_scenarios, sign_tool_bundle,
    verify_policy_file, verify_policy_file_with_options, ArenaReport, ArenaScenarioResult,
    ArenaScenarioSpec, GateCallOutcome, GateEngine, GateEngineConfig, PolicyVerificationReport,
    SafeSecretBindingView, SignToolResult, ToolSummary,
};
pub use error::{
    GateError, ERR_CAPABILITY_ESCALATION, ERR_CONTRACT_POLICY_BLOCKED, ERR_GATE_COMPILE_ERROR,
    ERR_GATE_CRYPTO_ERROR, ERR_GATE_EXECUTION_ERROR, ERR_GATE_HASH_MISMATCH, ERR_GATE_LEDGER_ERROR,
    ERR_GATE_LICENSE_REQUIRED, ERR_GATE_POLICY_INVALID, ERR_GATE_RATE_LIMITED,
    ERR_GATE_SCHEMA_INVALID, ERR_GATE_TOOL_NOT_FOUND, ERR_UNTRUSTED_CERT,
};
pub use ledger::{
    compute_receipt_hash, compute_receipt_hash_from_value, export_compliance_html,
    export_compliance_json, hash_args_json, read_audit_entries, redact_args_preview,
    verify_audit_ledger, verify_audit_ledger_with_options, AuditLedger, AuditReceipt,
    AuditReceiptInput, LedgerVerificationReport, GENESIS_PREV_HASH,
};
pub use license::{
    base64url_decode, base64url_encode, canonicalize_license_payload, evaluate_license_status,
    hash_holder_email, mint_license, tier_allows_pack, unlocked_packs_for_tier, verify_license,
    LicenseStatusReport, ProLicensePayload, DEFAULT_PRO_LICENSE_PUBKEY, LICENSE_SIGNING_DOMAIN,
    LICENSE_TOKEN_PREFIX, MAX_LICENSE_CLOCK_SKEW_MS, MAX_LICENSE_TOKEN_BYTES, MAX_SAFE_INTEGER,
    VALID_LICENSE_TIERS,
};
pub use mcp::{
    create_mcp_http_router, create_mcp_http_router_with_config, generate_mcp_client_config,
    generate_mcp_client_config_with_pubkeys, handle_mcp_json_line, handle_mcp_request,
    serve_mcp_http, serve_mcp_http_with_config, serve_mcp_http_with_listener,
    serve_mcp_http_with_listener_and_config, serve_mcp_reader_writer, serve_mcp_stdio,
    McpHttpConfig, MAX_MCP_HTTP_BODY_BYTES, MAX_MCP_STDIO_LINE_BYTES, MCP_PROTOCOL_VERSION,
};
pub use policy::{
    is_canonical_blake3_string, is_valid_blake3_string, resolve_relative_path, GatePolicy,
    GatePolicyDraft, GateSandboxSpec, HostStateArgSpec, HostStateFormat, PackTier,
    GATE_POLICY_SCHEMA_VERSION,
};
pub use studio::{
    create_studio_router, serve_studio, serve_studio_with_config, serve_studio_with_listener,
    serve_studio_with_listener_and_config, StudioConfig, StudioState, STUDIO_TOKEN_HEADER,
};
