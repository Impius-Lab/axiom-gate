#![forbid(unsafe_code)]

//! Native CLI wiring for AXIOM Gate (`crates/axiom-gate-cli`).
//!
//! Shared between the lean standalone `axiom-gate` binary and the umbrella
//! `axiom gate ...` subcommand with zero code duplication.

use std::collections::BTreeMap;
use std::fs;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{SystemTime, UNIX_EPOCH};

use axiom_ffi::{AllowedHttpRoute, SecretHeaderBinding};
use axiom_gate::linker::find_workspace_root;
use axiom_gate::{
    evaluate_license_status, export_compliance_html, export_compliance_json,
    generate_mcp_client_config_with_pubkeys, read_audit_entries, run_arena_scenarios,
    serve_mcp_http_with_config, serve_mcp_stdio, serve_studio_with_config, sign_tool_bundle,
    verify_audit_ledger_with_options, verify_policy_file_with_options, GateEngine,
    GateEngineConfig, GateKeypair, GatePolicyDraft, GateSandboxSpec, McpHttpConfig, PackTier,
    StudioConfig, DEFAULT_PRO_LICENSE_PUBKEY,
};
use clap::{Args, Subcommand, ValueEnum};
use serde_json::json;

const EMBEDDED_CORE_SECRET_SAFE_READER: &str =
    include_str!("../../../projects/axiom_gate/tools/core/secret_safe_reader.axiom");
const EMBEDDED_CORE_CAPPED_REFUND_GUARD: &str =
    include_str!("../../../projects/axiom_gate/tools/core/capped_refund_guard.axiom");
const EMBEDDED_CORE_ALLOWLISTED_WEBHOOK_SENDER: &str =
    include_str!("../../../projects/axiom_gate/tools/core/allowlisted_webhook_sender.axiom");
const EMBEDDED_CORE_JAILED_REPORT_WRITER: &str =
    include_str!("../../../projects/axiom_gate/tools/core/jailed_report_writer.axiom");
const EMBEDDED_GATE_COMMON: &str =
    include_str!("../../../projects/axiom_gate/src/gate_common.axiom");
const EMBEDDED_STD_STR: &str = include_str!("../../../projects/axiom_std/src/std_str.axiom");
const EMBEDDED_STD_IO: &str = include_str!("../../../projects/axiom_std/src/std_io.axiom");
const EMBEDDED_STD_GENERIC: &str =
    include_str!("../../../projects/axiom_std/src/std_generic.axiom");
const EMBEDDED_AXIOM_TOML: &str = "[package]\nname = \"axiom_gate_workspace\"\nversion = \"0.1.0\"\n";

/// CLI arguments for `axiom-gate` / `axiom gate`.
#[derive(Args, Debug, Clone)]
pub struct GateArgs {
    #[command(subcommand)]
    pub command: GateSubcommand,
}

#[derive(Subcommand, Debug, Clone)]
pub enum GateSubcommand {
    /// Scaffold a ready-to-run AXIOM Gate workspace (org keypair, Core 4 templates & signed policies, .gitignore, .env.example)
    Init {
        /// Target workspace directory (defaults to current directory)
        #[arg(value_name = "DIR", default_value = ".")]
        dir: PathBuf,

        /// Emit machine-readable JSON output
        #[arg(long)]
        json: bool,
    },

    /// Generate a CSPRNG Ed25519 organization signing keypair
    Keygen {
        /// Output path for the JSON keyfile
        #[arg(short, long, value_name = "KEY_PATH")]
        out: PathBuf,

        /// Emit machine-readable JSON output
        #[arg(long)]
        json: bool,
    },

    /// Verify an .axiom tool (Perceus + Tiers 0/1/3 Z3/PCC), compile Wasm32-WASI, and Ed25519-sign gate.policy.json
    Sign {
        /// Path to the .axiom tool source file
        #[arg(long, value_name = "FILE.axiom")]
        tool: PathBuf,

        /// Optional unsigned gate policy draft JSON file
        #[arg(long, value_name = "POLICY_DRAFT.json")]
        policy: Option<PathBuf>,

        /// Path to the Ed25519 signing keyfile
        #[arg(long, value_name = "KEY_PATH")]
        key: PathBuf,

        /// Output directory for signed .trust.jsonld, .pcc.json, and .gate.policy.json
        #[arg(long = "out-dir", value_name = "DIR")]
        out_dir: Option<PathBuf>,

        /// Optional override for tool_name
        #[arg(long = "tool-name")]
        tool_name: Option<String>,

        /// Optional override for entry function name
        #[arg(long = "entry")]
        entry: Option<String>,

        /// Optional override for pack_tier (core, pro_quant, pro_github, pro_csv, pro_all)
        #[arg(long = "pack-tier")]
        pack_tier: Option<String>,

        /// Optional jailed filesystem allow_dir override (repeatable)
        #[arg(long = "allow-dir")]
        allow_dir: Vec<String>,

        /// Optional allowlisted HTTP host:port override (repeatable)
        #[arg(long = "allow-host")]
        allow_host: Vec<String>,

        /// Emit machine-readable JSON output
        #[arg(long)]
        json: bool,
    },

    /// Offline cryptographic verification of gate.policy.json + frozen axiom-tcb bundle (Locks 1-3)
    Verify {
        /// Path to signed .gate.policy.json
        #[arg(long, value_name = "GATE.POLICY.JSON")]
        policy: PathBuf,

        /// Trusted organization Ed25519 public key(s) or `.pub` file path(s) (repeatable)
        #[arg(long = "pubkey", value_name = "ED25519_PUBKEY_OR_FILE")]
        pubkey: Vec<String>,

        /// Dev-only opt-in to allow an empty trusted keyring (fail-closed by default)
        #[arg(long = "allow-unpinned-dev")]
        allow_unpinned_dev: bool,

        /// Allow verification when the `.axiom` source file is absent on disk (skips Lock 3 source re-hash)
        #[arg(long = "offline-no-source")]
        offline_no_source: bool,

        /// Emit machine-readable JSON output
        #[arg(long)]
        json: bool,
    },

    /// Execute a signed tool through all 6 fail-closed locks and write a signed AuditReceipt
    Run {
        /// Path to signed .gate.policy.json
        #[arg(long, value_name = "GATE.POLICY.JSON")]
        policy: PathBuf,

        /// JSON object of tool arguments (non-Cap parameters only)
        #[arg(long, default_value = "{}", allow_hyphen_values = true)]
        args: String,

        /// Caller identity label recorded in the signed audit receipt
        #[arg(long, default_value = "cli:axiom-gate")]
        caller: String,

        /// Optional append-only audit_ledger.jsonl path
        #[arg(long, value_name = "LEDGER_PATH")]
        ledger: Option<PathBuf>,

        /// Optional Ed25519 keyfile used to sign AuditReceipts
        #[arg(long, value_name = "KEY_PATH")]
        key: Option<PathBuf>,

        /// Trusted organization Ed25519 public key(s) or `.pub` file path(s) (repeatable)
        #[arg(long = "pubkey", value_name = "ED25519_PUBKEY_OR_FILE")]
        pubkey: Vec<String>,

        /// Dev-only opt-in to allow an empty trusted keyring (fail-closed by default)
        #[arg(long = "allow-unpinned-dev")]
        allow_unpinned_dev: bool,

        /// Optional offline GATE-PRO-V1 license token (prefer AXIOM_GATE_LICENSE env var)
        #[arg(long, value_name = "TOKEN")]
        license: Option<String>,

        /// Optional override for the Pro license authority Ed25519 public key
        #[arg(long = "license-pubkey", value_name = "ED25519_PUBKEY")]
        license_pubkey: Option<String>,

        /// Emit machine-readable JSON output
        #[arg(long)]
        json: bool,
    },

    /// Inspect Core/Pro tool packs and verify offline Ed25519 Pro licenses
    Pack(PackArgs),

    /// Launch standard Model Context Protocol (MCP) JSON-RPC 2.0 server (stdio or Streamable HTTP)
    #[command(name = "mcp-serve")]
    McpServe {
        /// Directory containing signed *.gate.policy.json files
        #[arg(long = "policy-dir", value_name = "DIR")]
        policy_dir: PathBuf,

        /// MCP transport protocol
        #[arg(long, value_enum, default_value = "stdio")]
        transport: McpTransportArg,

        /// Listening address when --transport http
        #[arg(long, default_value = "127.0.0.1:8787")]
        addr: SocketAddr,

        /// Authorization: Bearer token required on HTTP requests (or AXIOM_GATE_MCP_BEARER_TOKEN; auto-generated if unset)
        #[arg(long = "bearer-token")]
        bearer_token: Option<String>,

        /// Explicitly disable Bearer auth on loopback-only HTTP transport (refused on non-loopback)
        #[arg(long = "insecure-no-auth")]
        insecure_no_auth: bool,

        /// Optional append-only audit_ledger.jsonl path
        #[arg(long, value_name = "LEDGER_PATH")]
        ledger: Option<PathBuf>,

        /// Optional Ed25519 keyfile used to sign AuditReceipts
        #[arg(long, value_name = "KEY_PATH")]
        key: Option<PathBuf>,

        /// Trusted organization Ed25519 public key(s) or `.pub` file path(s) (repeatable)
        #[arg(long = "pubkey", value_name = "ED25519_PUBKEY_OR_FILE")]
        pubkey: Vec<String>,

        /// Dev-only opt-in to allow an empty trusted keyring (fail-closed by default)
        #[arg(long = "allow-unpinned-dev")]
        allow_unpinned_dev: bool,

        /// Optional offline GATE-PRO-V1 license token (prefer AXIOM_GATE_LICENSE env var)
        #[arg(long, value_name = "TOKEN")]
        license: Option<String>,

        /// Optional override for the Pro license authority Ed25519 public key
        #[arg(long = "license-pubkey", value_name = "ED25519_PUBKEY")]
        license_pubkey: Option<String>,
    },

    /// Emit ready-to-paste MCP client configuration JSON (claude, cursor, vscode, antigravity)
    #[command(name = "mcp-config")]
    McpConfig {
        /// Target MCP client
        #[arg(long, value_enum)]
        client: McpClientArg,

        /// Directory containing signed *.gate.policy.json files
        #[arg(long = "policy-dir", value_name = "DIR")]
        policy_dir: PathBuf,

        /// Optional trusted organization Ed25519 public key(s) or `.pub` file path(s) to pin in args
        #[arg(long = "pubkey", value_name = "ED25519_PUBKEY_OR_FILE")]
        pubkey: Vec<String>,

        /// Optional audit_ledger.jsonl path to include in server args
        #[arg(long, value_name = "LEDGER_PATH")]
        ledger: Option<PathBuf>,

        /// Optional explicit path to axiom-gate (or axiom) binary (defaults to current executable)
        #[arg(long = "axiom-bin", value_name = "PATH")]
        axiom_bin: Option<PathBuf>,
    },

    /// Verify or export tamper-evident BLAKE3 + Ed25519 audit ledgers
    Audit(GateAuditArgs),

    /// Run all 10 live adversarial prompt-injection & policy-violation scenarios offline (ZERO Z3)
    Arena {
        /// Optional policy directory
        #[arg(long = "policy-dir", value_name = "DIR")]
        policy_dir: Option<PathBuf>,

        /// Run a single scenario ID instead of all 10
        #[arg(long = "scenario", value_name = "ID")]
        scenario: Option<String>,

        /// Optional audit_ledger.jsonl path to record live arena receipts
        #[arg(long, value_name = "LEDGER_PATH")]
        ledger: Option<PathBuf>,

        /// Optional Ed25519 keyfile used to sign arena receipts
        #[arg(long, value_name = "KEY_PATH")]
        key: Option<PathBuf>,

        /// Emit machine-readable JSON output
        #[arg(long)]
        json: bool,
    },

    /// Launch Local Gate Studio web console (http://127.0.0.1:8790)
    Studio {
        /// Directory containing signed *.gate.policy.json files
        #[arg(long = "policy-dir", value_name = "DIR", default_value = ".")]
        policy_dir: PathBuf,

        /// Host interface to bind (defaults to 127.0.0.1; non-loopback requires --allow-remote-with-token)
        #[arg(long, default_value = "127.0.0.1")]
        host: String,

        /// Port to bind (defaults to 8790)
        #[arg(long, default_value_t = 8790)]
        port: u16,

        /// Optional path to built Studio SPA dist directory
        #[arg(long = "ui-dir", value_name = "DIR")]
        ui_dir: Option<PathBuf>,

        /// Optional explicit session token (overrides AXIOM_GATE_STUDIO_TOKEN and CSPRNG token)
        #[arg(long = "studio-token", value_name = "TOKEN")]
        studio_token: Option<String>,

        /// Enable POST /api/tools/sign (disabled by default for least privilege)
        #[arg(long = "enable-signing")]
        enable_signing: bool,

        /// Explicitly allow binding a non-loopback --host when paired with an explicit --studio-token / AXIOM_GATE_STUDIO_TOKEN
        #[arg(long = "allow-remote-with-token")]
        allow_remote_with_token: bool,

        /// Optional audit_ledger.jsonl path
        #[arg(long, value_name = "LEDGER_PATH")]
        ledger: Option<PathBuf>,

        /// Optional Ed25519 keyfile used for Studio signing & receipts
        #[arg(long, value_name = "KEY_PATH")]
        key: Option<PathBuf>,

        /// Trusted organization Ed25519 public key(s) or `.pub` file path(s) (repeatable)
        #[arg(long = "pubkey", value_name = "ED25519_PUBKEY_OR_FILE")]
        pubkey: Vec<String>,

        /// Dev-only opt-in to allow an empty trusted keyring (fail-closed by default)
        #[arg(long = "allow-unpinned-dev")]
        allow_unpinned_dev: bool,

        /// Optional offline GATE-PRO-V1 license token (prefer AXIOM_GATE_LICENSE env var)
        #[arg(long, value_name = "TOKEN")]
        license: Option<String>,

        /// Optional override for the Pro license authority Ed25519 public key
        #[arg(long = "license-pubkey", value_name = "ED25519_PUBKEY")]
        license_pubkey: Option<String>,
    },
}

#[derive(Args, Debug, Clone)]
pub struct PackArgs {
    #[command(subcommand)]
    pub command: PackSubcommand,
}

#[derive(Subcommand, Debug, Clone)]
pub enum PackSubcommand {
    /// List installed Core and Pro tools alongside active offline license unlock status
    List {
        /// Directory containing signed *.gate.policy.json files
        #[arg(long = "policy-dir", value_name = "DIR", default_value = ".")]
        policy_dir: PathBuf,

        /// Optional offline GATE-PRO-V1 license token (prefer AXIOM_GATE_LICENSE env var)
        #[arg(long, value_name = "TOKEN")]
        license: Option<String>,

        /// Optional override for the Pro license authority Ed25519 public key
        #[arg(long = "license-pubkey", value_name = "ED25519_PUBKEY")]
        license_pubkey: Option<String>,

        /// Emit machine-readable JSON output
        #[arg(long)]
        json: bool,
    },

    /// Verify an offline Ed25519 GATE-PRO-V1 Pro license token
    #[command(name = "verify-license")]
    VerifyLicense {
        /// GATE-PRO-V1.<payload>.<sig> license token
        #[arg(long, value_name = "GATE-PRO-V1...")]
        token: String,

        /// Ed25519 authority public key (defaults to AXIOM_GATE_LICENSE_PUBKEY or built-in key)
        #[arg(
            long = "pubkey",
            visible_alias = "license-pubkey",
            value_name = "ED25519_PUBKEY"
        )]
        pubkey: Option<String>,

        /// Emit machine-readable JSON output
        #[arg(long)]
        json: bool,
    },
}

#[derive(Args, Debug, Clone)]
pub struct GateAuditArgs {
    #[command(subcommand)]
    pub command: GateAuditSubcommand,
}

#[derive(Subcommand, Debug, Clone)]
pub enum GateAuditSubcommand {
    /// Verify full BLAKE3 hash chain and Ed25519 signatures across audit_ledger.jsonl
    Verify {
        /// Path to audit_ledger.jsonl
        #[arg(long, value_name = "LEDGER_PATH")]
        ledger: PathBuf,

        /// Optional trusted receipt signer public key(s) or `.pub` file path(s) (repeatable)
        #[arg(long = "pubkey", value_name = "ED25519_PUBKEY_OR_FILE")]
        pubkey: Vec<String>,

        /// Optional out-of-band pinned head BLAKE3 hash (detects tail truncation or rollback)
        #[arg(long = "expected-head", value_name = "BLAKE3_HASH")]
        expected_head: Option<String>,

        /// Optional minimum required number of verified entries (detects truncation)
        #[arg(long = "min-entries", value_name = "COUNT")]
        min_entries: Option<usize>,

        /// Emit machine-readable JSON output
        #[arg(long)]
        json: bool,
    },

    /// Export a verified audit ledger into a standalone HTML or JSON compliance report
    Export {
        /// Path to audit_ledger.jsonl
        #[arg(long, value_name = "LEDGER_PATH")]
        ledger: PathBuf,

        /// Output file path (.html or .json)
        #[arg(short, long, value_name = "REPORT_PATH")]
        out: PathBuf,

        /// Export format override (html or json; inferred from --out extension if omitted)
        #[arg(long, value_enum)]
        format: Option<ExportFormatArg>,

        /// Optional trusted receipt signer public key(s) or `.pub` file path(s) (repeatable)
        #[arg(long = "pubkey", value_name = "ED25519_PUBKEY_OR_FILE")]
        pubkey: Vec<String>,

        /// Allow exit code 0 even when ledger verification fails (default exits non-zero on invalid/tampered ledger)
        #[arg(long = "allow-invalid")]
        allow_invalid: bool,

        /// Emit machine-readable JSON summary to stdout
        #[arg(long)]
        json: bool,
    },
}

#[derive(ValueEnum, Clone, Copy, Debug, PartialEq, Eq)]
pub enum McpTransportArg {
    Stdio,
    Http,
}

#[derive(ValueEnum, Clone, Copy, Debug, PartialEq, Eq)]
pub enum McpClientArg {
    Claude,
    Cursor,
    Vscode,
    Antigravity,
}

impl McpClientArg {
    fn as_str(self) -> &'static str {
        match self {
            Self::Claude => "claude",
            Self::Cursor => "cursor",
            Self::Vscode => "vscode",
            Self::Antigravity => "antigravity",
        }
    }
}

#[derive(ValueEnum, Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExportFormatArg {
    Html,
    Json,
}

fn now_epoch_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_millis() as u64)
        .unwrap_or(0)
}

fn emit_gate_error(code: &str, message: impl Into<String>) {
    let payload = json!({
        "status": "ERROR",
        "error_code": code,
        "message": message.into(),
    });
    eprintln!("{}", serde_json::to_string_pretty(&payload).unwrap());
}

#[allow(clippy::too_many_arguments)]
fn build_engine_config(
    policy_dir: PathBuf,
    pubkeys: Vec<String>,
    allow_unpinned_dev: bool,
    ledger: Option<PathBuf>,
    key_path: Option<PathBuf>,
    license: Option<String>,
    license_pubkey: Option<String>,
) -> Result<GateEngineConfig, ()> {
    let mut cfg = GateEngineConfig::for_policy_dir(policy_dir);
    cfg.trusted_pubkeys = pubkeys;
    if allow_unpinned_dev {
        cfg.allow_unpinned_dev = true;
    }
    cfg.ledger_path = ledger;
    if let Some(tok) = license.filter(|s| !s.trim().is_empty()) {
        cfg.license_token = Some(tok);
    }
    if let Some(lpk) = license_pubkey.filter(|s| !s.trim().is_empty()) {
        cfg.license_pubkey = lpk;
    }
    if let Some(kp_path) = key_path {
        match GateKeypair::load_from_file(&kp_path) {
            Ok(kp) => cfg.ledger_keypair = Some(kp),
            Err(e) => {
                emit_gate_error(e.diagnostic_code(), e.to_string());
                return Err(());
            }
        }
    }
    Ok(cfg)
}

/// Executes any AXIOM Gate CLI subcommand (`axiom-gate <subcommand>` or `axiom gate <subcommand>`).
#[allow(clippy::result_unit_err)]
pub fn run_gate_command(args: GateArgs) -> Result<(), ()> {
    match args.command {
        GateSubcommand::Init {
            dir,
            json: json_mode,
        } => run_init(dir, json_mode),
        GateSubcommand::Keygen {
            out,
            json: json_mode,
        } => run_keygen(out, json_mode),
        GateSubcommand::Sign {
            tool,
            policy,
            key,
            out_dir,
            tool_name,
            entry,
            pack_tier,
            allow_dir,
            allow_host,
            json: json_mode,
        } => run_sign(
            tool, policy, key, out_dir, tool_name, entry, pack_tier, allow_dir, allow_host,
            json_mode,
        ),
        GateSubcommand::Verify {
            policy,
            pubkey,
            allow_unpinned_dev,
            offline_no_source,
            json: json_mode,
        } => run_verify(
            policy,
            pubkey,
            allow_unpinned_dev,
            offline_no_source,
            json_mode,
        ),
        GateSubcommand::Run {
            policy,
            args,
            caller,
            ledger,
            key,
            pubkey,
            allow_unpinned_dev,
            license,
            license_pubkey,
            json: json_mode,
        } => run_tool_exec(
            policy,
            args,
            caller,
            ledger,
            key,
            pubkey,
            allow_unpinned_dev,
            license,
            license_pubkey,
            json_mode,
        ),
        GateSubcommand::Pack(pack_args) => run_pack(pack_args),
        GateSubcommand::McpServe {
            policy_dir,
            transport,
            addr,
            bearer_token,
            insecure_no_auth,
            ledger,
            key,
            pubkey,
            allow_unpinned_dev,
            license,
            license_pubkey,
        } => run_mcp_serve(
            policy_dir,
            transport,
            addr,
            bearer_token,
            insecure_no_auth,
            ledger,
            key,
            pubkey,
            allow_unpinned_dev,
            license,
            license_pubkey,
        ),
        GateSubcommand::McpConfig {
            client,
            policy_dir,
            pubkey,
            ledger,
            axiom_bin,
        } => run_mcp_config(client, policy_dir, pubkey, ledger, axiom_bin),
        GateSubcommand::Audit(audit_args) => run_gate_audit(audit_args),
        GateSubcommand::Arena {
            policy_dir,
            scenario,
            ledger,
            key,
            json: json_mode,
        } => run_arena(policy_dir, scenario, ledger, key, json_mode),
        GateSubcommand::Studio {
            policy_dir,
            host,
            port,
            ui_dir,
            studio_token,
            enable_signing,
            allow_remote_with_token,
            ledger,
            key,
            pubkey,
            allow_unpinned_dev,
            license,
            license_pubkey,
        } => run_studio(
            policy_dir,
            host,
            port,
            ui_dir,
            studio_token,
            enable_signing,
            allow_remote_with_token,
            ledger,
            key,
            pubkey,
            allow_unpinned_dev,
            license,
            license_pubkey,
        ),
    }
}

/// Backward-compatible alias for `run_gate_command` used by `axiom-cli`.
#[allow(clippy::result_unit_err)]
pub fn run(args: GateArgs) -> Result<(), ()> {
    run_gate_command(args)
}

fn write_if_missing(path: &Path, content: &str) -> Result<(), ()> {
    if !path.is_file() {
        if let Err(e) = fs::write(path, content) {
            emit_gate_error(
                "E0101_IO_ERROR",
                format!("Failed writing '{}': {e}", path.display()),
            );
            return Err(());
        }
    }
    Ok(())
}

fn run_init(dir: PathBuf, json_mode: bool) -> Result<(), ()> {
    let keys_dir = dir.join("keys");
    let policies_dir = dir.join("policies");
    let tools_core_dir = dir.join("tools").join("core");
    let src_dir = dir.join("src");
    let data_dir = dir.join("data");
    let input_dir = data_dir.join("input");
    let reports_dir = data_dir.join("reports");
    let journals_dir = data_dir.join("journals");
    let state_dir = data_dir.join("state");

    for d in [
        &dir,
        &keys_dir,
        &policies_dir,
        &tools_core_dir,
        &src_dir,
        &data_dir,
        &input_dir,
        &reports_dir,
        &journals_dir,
        &state_dir,
    ] {
        if let Err(e) = fs::create_dir_all(d) {
            emit_gate_error(
                "E0101_IO_ERROR",
                format!("Failed creating '{}': {e}", d.display()),
            );
            return Err(());
        }
    }

    // Generate `.gitignore` ignoring secret keys, `.env`, and runtime ledgers (`AG-10`/`AG-34`)
    write_if_missing(
        &dir.join(".gitignore"),
        "# AXIOM Gate secrets & generated runtime artifacts\n\
         keys/*.key.json\n\
         *.key.json\n\
         .env\n\
         policies/audit_ledger.jsonl\n\
         *.jsonl\n\
         policies/license.key\n",
    )?;

    let key_path = keys_dir.join("gate.key.json");
    let pub_path = keys_dir.join("gate.pub");
    let keypair = if key_path.is_file() {
        match GateKeypair::load_from_file(&key_path) {
            Ok(kp) => kp,
            Err(e) => {
                emit_gate_error(e.diagnostic_code(), e.to_string());
                return Err(());
            }
        }
    } else {
        let kp = match GateKeypair::generate() {
            Ok(k) => k,
            Err(e) => {
                emit_gate_error(e.diagnostic_code(), e.to_string());
                return Err(());
            }
        };
        if let Err(e) = kp.save_to_file(&key_path) {
            emit_gate_error(e.diagnostic_code(), e.to_string());
            return Err(());
        }
        kp
    };
    let _ = fs::write(&pub_path, format!("{}\n", keypair.public_key_string()));

    // Materialize embedded Core 4 `.axiom` templates and std/common libs so `init` works 100% standalone
    // outside the monorepo (`AG-10`).
    write_if_missing(&dir.join("axiom.toml"), EMBEDDED_AXIOM_TOML)?;
    write_if_missing(&src_dir.join("gate_common.axiom"), EMBEDDED_GATE_COMMON)?;
    write_if_missing(&src_dir.join("std_str.axiom"), EMBEDDED_STD_STR)?;
    write_if_missing(&src_dir.join("std_io.axiom"), EMBEDDED_STD_IO)?;
    write_if_missing(&src_dir.join("std_generic.axiom"), EMBEDDED_STD_GENERIC)?;
    write_if_missing(
        &tools_core_dir.join("secret_safe_reader.axiom"),
        EMBEDDED_CORE_SECRET_SAFE_READER,
    )?;
    write_if_missing(
        &tools_core_dir.join("capped_refund_guard.axiom"),
        EMBEDDED_CORE_CAPPED_REFUND_GUARD,
    )?;
    write_if_missing(
        &tools_core_dir.join("allowlisted_webhook_sender.axiom"),
        EMBEDDED_CORE_ALLOWLISTED_WEBHOOK_SENDER,
    )?;
    write_if_missing(
        &tools_core_dir.join("jailed_report_writer.axiom"),
        EMBEDDED_CORE_JAILED_REPORT_WRITER,
    )?;

    write_if_missing(
        &input_dir.join("readme.md"),
        "# AXIOM Gate Sandboxed Input Folder\n\nOnly files inside data/input are readable by secret_safe_reader.\n",
    )?;
    write_if_missing(
        &state_dir.join("quant_risk_state.json"),
        "{\"daily_loss_usd_cents\": 0}\n",
    )?;

    let env_example = dir.join(".env.example");
    write_if_missing(
        &env_example,
        "# AXIOM Gate Zero-Secret Host Broker Environment Variables\n\
         # Secrets are injected by the Rust host strictly on allowlisted HTTPS routes.\n\
         # Neither the LLM nor compiled Wasm tools ever read these values.\n\
         STRIPE_API_KEY=\n\
         GITHUB_TOKEN=\n\
         OMS_SIGNER_PROXY_API_KEY=\n\
         AXIOM_GATE_LICENSE=\n",
    )?;

    let mut refund_pins = BTreeMap::new();
    refund_pins.insert("max_refund_cents".into(), json!(50_000u64));
    refund_pins.insert(
        "billing_url".into(),
        json!("https://api.stripe.com/v1/refunds"),
    );
    refund_pins.insert("journal_path".into(), json!("refund_journal.jsonl"));

    let mut webhook_pins = BTreeMap::new();
    webhook_pins.insert(
        "webhook_url".into(),
        json!("https://hooks.slack.com/services/T00000000/B00000000/REPLACE_ME"),
    );
    webhook_pins.insert("max_bytes".into(), json!(2048u64));

    let mut report_pins = BTreeMap::new();
    report_pins.insert("max_bytes".into(), json!(65_536u64));

    type CoreInitToolSpec<'a> = (
        &'a str,
        &'a str,
        &'a str,
        GateSandboxSpec,
        BTreeMap<String, serde_json::Value>,
    );
    let core_specs: Vec<CoreInitToolSpec<'_>> = vec![
        (
            "secret_safe_reader",
            "read_safe_file",
            "Read files from jailed input directory with automatic API key and PII redaction",
            GateSandboxSpec {
                allow_dirs: vec!["../data/input".into()],
                block_private_ips: true,
                ..Default::default()
            },
            BTreeMap::new(),
        ),
        (
            "capped_refund_guard",
            "process_refund",
            "Issue bounded customer refunds with host-pinned Z3 financial ceiling, Stripe form-encoded route allowlist, and jailed audit journal",
            GateSandboxSpec {
                allow_dirs: vec!["../data/journals".into()],
                allow_routes: vec![AllowedHttpRoute::new(
                    "https",
                    "POST",
                    "api.stripe.com:443",
                    "/v1/refunds",
                )
                .with_content_type("application/x-www-form-urlencoded")
                .with_max_request_bytes(4096)],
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
            refund_pins,
        ),
        (
            "allowlisted_webhook_sender",
            "send_alert_webhook",
            "Send outbound operational alerts strictly to a host-pinned Slack webhook URL with secret scanning",
            GateSandboxSpec {
                allow_routes: vec![AllowedHttpRoute::new(
                    "https",
                    "POST",
                    "hooks.slack.com:443",
                    "/services/T00000000/B00000000/",
                )
                .with_max_request_bytes(4096)],
                block_private_ips: true,
                ..Default::default()
            },
            webhook_pins,
        ),
        (
            "jailed_report_writer",
            "write_safe_report",
            "Write markdown/txt/json/csv reports inside segregated reports directory while blocking scripts and secrets",
            GateSandboxSpec {
                allow_dirs: vec!["../data/reports".into()],
                block_private_ips: true,
                ..Default::default()
            },
            report_pins,
        ),
    ];

    let ws_root = find_workspace_root(&dir);
    let project_roots = vec![dir.clone(), ws_root];
    let mut signed_tools = Vec::new();
    for (name, entry, desc, sandbox, pinned_args) in core_specs {
        let tool_file = tools_core_dir.join(format!("{name}.axiom"));
        match sign_tool_bundle(
            &tool_file,
            GatePolicyDraft {
                tool_name: Some(name.into()),
                pack_tier: Some(PackTier::Core),
                description: Some(desc.into()),
                entry_function: Some(entry.into()),
                sandbox,
                pinned_args,
                ..Default::default()
            },
            &keypair,
            &policies_dir,
            &project_roots,
        ) {
            Ok(res) => signed_tools.push(res.tool_name),
            Err(e) => {
                emit_gate_error(e.diagnostic_code(), e.to_string());
                return Err(());
            }
        }
    }

    let report = json!({
        "status": "SUCCESS",
        "workspace_dir": dir.display().to_string(),
        "key_path": key_path.display().to_string(),
        "pubkey_path": pub_path.display().to_string(),
        "public_key": keypair.public_key_string(),
        "policies_dir": policies_dir.display().to_string(),
        "signed_core_tools": signed_tools,
        "env_example": env_example.display().to_string()
    });
    if json_mode {
        println!("{}", serde_json::to_string_pretty(&report).unwrap());
    } else {
        println!(
            "[axiom-gate init] Workspace initialized at {}",
            dir.display()
        );
        println!("  public_key:        {}", keypair.public_key_string());
        println!("  pubkey_path:       {}", pub_path.display());
        println!("  key_path:          {}", key_path.display());
        println!("  policies_dir:      {}", policies_dir.display());
        println!("  signed_core_tools: {}", signed_tools.join(", "));
    }
    Ok(())
}

fn run_keygen(out: PathBuf, json_mode: bool) -> Result<(), ()> {
    let kp = match GateKeypair::generate() {
        Ok(k) => k,
        Err(e) => {
            emit_gate_error(e.diagnostic_code(), e.to_string());
            return Err(());
        }
    };
    if let Err(e) = kp.save_to_file(&out) {
        emit_gate_error(e.diagnostic_code(), e.to_string());
        return Err(());
    }
    let pub_str = kp.public_key_string();
    if json_mode {
        println!(
            "{}",
            serde_json::to_string_pretty(&json!({
                "status": "SUCCESS",
                "key_path": out.display().to_string(),
                "public_key": pub_str
            }))
            .unwrap()
        );
    } else {
        println!("{pub_str}");
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn run_sign(
    tool: PathBuf,
    policy_opt: Option<PathBuf>,
    key_path: PathBuf,
    out_dir_opt: Option<PathBuf>,
    tool_name: Option<String>,
    entry: Option<String>,
    pack_tier: Option<String>,
    allow_dir: Vec<String>,
    allow_host: Vec<String>,
    json_mode: bool,
) -> Result<(), ()> {
    let keypair = match GateKeypair::load_from_file(&key_path) {
        Ok(k) => k,
        Err(e) => {
            emit_gate_error(e.diagnostic_code(), e.to_string());
            return Err(());
        }
    };

    let mut draft = if let Some(ref pol_path) = policy_opt {
        let raw = match fs::read_to_string(pol_path) {
            Ok(s) => s,
            Err(e) => {
                emit_gate_error(
                    "E0101_IO_ERROR",
                    format!("Failed reading policy draft '{}': {e}", pol_path.display()),
                );
                return Err(());
            }
        };
        match serde_json::from_str::<GatePolicyDraft>(&raw) {
            Ok(d) => d,
            Err(e) => {
                emit_gate_error(
                    "E0730_GATE_POLICY_INVALID",
                    format!("Malformed policy draft '{}': {e}", pol_path.display()),
                );
                return Err(());
            }
        }
    } else {
        GatePolicyDraft::default()
    };

    if let Some(tn) = tool_name {
        draft.tool_name = Some(tn);
    }
    if let Some(ef) = entry {
        draft.entry_function = Some(ef);
    }
    if let Some(pt) = pack_tier {
        match PackTier::from_str_loose(&pt) {
            Ok(parsed) => draft.pack_tier = Some(parsed),
            Err(e) => {
                emit_gate_error(e.diagnostic_code(), e.to_string());
                return Err(());
            }
        }
    }
    if !allow_dir.is_empty() {
        draft.sandbox.allow_dirs.extend(allow_dir);
    }
    if !allow_host.is_empty() {
        draft.sandbox.allow_hosts.extend(allow_host);
    }

    let out_dir = out_dir_opt.unwrap_or_else(|| {
        policy_opt
            .as_deref()
            .and_then(Path::parent)
            .filter(|p| !p.as_os_str().is_empty())
            .or_else(|| tool.parent().filter(|p| !p.as_os_str().is_empty()))
            .unwrap_or_else(|| Path::new("."))
            .to_path_buf()
    });
    let ws_root = find_workspace_root(&tool);

    match sign_tool_bundle(&tool, draft, &keypair, &out_dir, &[ws_root]) {
        Ok(res) => {
            if json_mode {
                println!("{}", serde_json::to_string_pretty(&res).unwrap());
            } else {
                println!(
                    "[axiom-gate sign] SIGNED tool='{}' fn='{}' tier={} tcb={}us",
                    res.tool_name, res.entry_function, res.trust_tier, res.tcb_verify_us
                );
                println!("  policy:   {}", res.policy_path);
                println!("  pcc:      {}", res.pcc_bundle_path);
                println!("  manifest: {}", res.trust_manifest_path);
                println!("  blake3:   {}", res.module_blake3);
            }
            Ok(())
        }
        Err(e) => {
            emit_gate_error(e.diagnostic_code(), e.to_string());
            Err(())
        }
    }
}

fn run_verify(
    policy_path: PathBuf,
    pubkeys: Vec<String>,
    allow_unpinned_dev: bool,
    offline_no_source: bool,
    json_mode: bool,
) -> Result<(), ()> {
    let ws_root = find_workspace_root(&policy_path);
    let env_unpinned = std::env::var("AXIOM_GATE_ALLOW_UNPINNED_DEV")
        .ok()
        .is_some_and(|v| v.trim() == "1" || v.trim().eq_ignore_ascii_case("true"));
    let eff_unpinned = allow_unpinned_dev || env_unpinned;

    match verify_policy_file_with_options(
        &policy_path,
        &pubkeys,
        &[ws_root],
        eff_unpinned,
        offline_no_source,
    ) {
        Ok(rep) => {
            if json_mode {
                println!("{}", serde_json::to_string_pretty(&rep).unwrap());
            } else {
                println!(
                    "[axiom-gate verify] ACCEPTED tool='{}' tier={} tcb={}us source_pin={}",
                    rep.tool_name, rep.trust_tier, rep.tcb_verify_us, rep.source_hash_verified
                );
                println!("  module_blake3: {}", rep.module_blake3);
                println!("  signer:        {}", rep.signer_public_key);
                println!("  capabilities:  [{}]", rep.allowed_capabilities.join(", "));
            }
            Ok(())
        }
        Err(e) => {
            let out = json!({
                "valid": false,
                "error_code": e.diagnostic_code(),
                "failed_lock": e.failed_lock(),
                "error": e.to_string(),
            });
            println!("{}", serde_json::to_string_pretty(&out).unwrap());
            Err(())
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn run_tool_exec(
    policy_path: PathBuf,
    args_str: String,
    caller: String,
    ledger: Option<PathBuf>,
    key_path: Option<PathBuf>,
    pubkeys: Vec<String>,
    allow_unpinned_dev: bool,
    license: Option<String>,
    license_pubkey: Option<String>,
    json_mode: bool,
) -> Result<(), ()> {
    let args_val: serde_json::Value = match serde_json::from_str(&args_str) {
        Ok(v) => v,
        Err(e) => {
            emit_gate_error(
                "E0732_GATE_SCHEMA_INVALID",
                format!("Invalid --args JSON: {e}"),
            );
            return Err(());
        }
    };

    let pol_dir = policy_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."))
        .to_path_buf();
    let cfg = build_engine_config(
        pol_dir,
        pubkeys,
        allow_unpinned_dev,
        ledger,
        key_path,
        license,
        license_pubkey,
    )?;
    let engine = match GateEngine::new(cfg) {
        Ok(e) => e,
        Err(e) => {
            emit_gate_error(e.diagnostic_code(), e.to_string());
            return Err(());
        }
    };

    let outcome = engine.call_policy_file(&policy_path, args_val, &caller);
    if json_mode {
        println!("{}", serde_json::to_string_pretty(&outcome).unwrap());
    } else if outcome.allowed {
        println!(
            "[axiom-gate run] ALLOWED tool='{}' tcb={}us exec={:.2}ms fuel={} -> {}",
            outcome.tool_name,
            outcome.tcb_verify_us,
            outcome.exec_ms,
            outcome.fuel_consumed,
            outcome.data
        );
    } else {
        println!(
            "[axiom-gate run] BLOCKED tool='{}' lock={:?} code={} reason={}",
            outcome.tool_name,
            outcome.failed_lock,
            outcome.diagnostic_code.as_deref().unwrap_or("UNKNOWN"),
            outcome.reason.as_deref().unwrap_or("")
        );
    }

    if outcome.allowed {
        Ok(())
    } else {
        Err(())
    }
}

fn run_pack(args: PackArgs) -> Result<(), ()> {
    match args.command {
        PackSubcommand::List {
            policy_dir,
            license,
            license_pubkey,
            json: json_mode,
        } => {
            let cfg = build_engine_config(
                policy_dir,
                Vec::new(),
                false,
                None,
                None,
                license,
                license_pubkey,
            )?;
            let engine = match GateEngine::new(cfg) {
                Ok(e) => e,
                Err(e) => {
                    emit_gate_error(e.diagnostic_code(), e.to_string());
                    return Err(());
                }
            };
            let tools = engine.list_tools();
            let lic = engine.license_status();
            let report = json!({
                "status": "SUCCESS",
                "license": lic,
                "count": tools.len(),
                "tools": tools,
            });
            if json_mode {
                println!("{}", serde_json::to_string_pretty(&report).unwrap());
            } else {
                println!(
                    "[axiom-gate pack list] {} tool(s) | license_active={} unlocked=[{}]",
                    tools.len(),
                    lic.active,
                    lic.unlocked_packs.join(", ")
                );
                for t in &tools {
                    println!(
                        "  - {} [{}] unlocked={} caps=[{}]",
                        t.tool_name,
                        t.pack_tier.as_str(),
                        t.license_unlocked,
                        t.allowed_capabilities.join(", ")
                    );
                }
            }
            Ok(())
        }
        PackSubcommand::VerifyLicense {
            token,
            pubkey,
            json: json_mode,
        } => {
            let resolved_pub = pubkey
                .filter(|s| !s.trim().is_empty())
                .or_else(|| {
                    std::env::var("AXIOM_GATE_LICENSE_PUBKEY")
                        .ok()
                        .filter(|s| !s.trim().is_empty())
                })
                .unwrap_or_else(|| DEFAULT_PRO_LICENSE_PUBKEY.to_string());
            let status = evaluate_license_status(Some(&token), &resolved_pub, now_epoch_ms());
            if json_mode {
                println!("{}", serde_json::to_string_pretty(&status).unwrap());
            } else if status.active {
                let p = status.payload.as_ref().unwrap();
                println!(
                    "[axiom-gate pack verify-license] VALID id='{}' tier='{}' unlocked=[{}]",
                    p.license_id,
                    p.tier,
                    status.unlocked_packs.join(", ")
                );
            } else {
                println!(
                    "[axiom-gate pack verify-license] INVALID expired={} error={}",
                    status.expired,
                    status.error.as_deref().unwrap_or("unknown")
                );
            }
            if status.active {
                Ok(())
            } else {
                Err(())
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn run_mcp_serve(
    policy_dir: PathBuf,
    transport: McpTransportArg,
    addr: SocketAddr,
    bearer_token: Option<String>,
    insecure_no_auth: bool,
    ledger: Option<PathBuf>,
    key_path: Option<PathBuf>,
    pubkeys: Vec<String>,
    allow_unpinned_dev: bool,
    license: Option<String>,
    license_pubkey: Option<String>,
) -> Result<(), ()> {
    let cfg = build_engine_config(
        policy_dir,
        pubkeys,
        allow_unpinned_dev,
        ledger,
        key_path,
        license,
        license_pubkey,
    )?;
    let engine = match GateEngine::new(cfg) {
        Ok(e) => Arc::new(e),
        Err(e) => {
            emit_gate_error(e.diagnostic_code(), e.to_string());
            return Err(());
        }
    };

    match transport {
        McpTransportArg::Stdio => {
            if let Err(e) = serve_mcp_stdio(engine) {
                emit_gate_error(e.diagnostic_code(), e.to_string());
                return Err(());
            }
            Ok(())
        }
        McpTransportArg::Http => {
            let rt = match tokio::runtime::Runtime::new() {
                Ok(r) => r,
                Err(e) => {
                    emit_gate_error("E0101_IO_ERROR", format!("Tokio runtime init failed: {e}"));
                    return Err(());
                }
            };
            eprintln!("[axiom-gate mcp-serve] Streamable HTTP MCP listening on http://{addr}/mcp");
            let http_cfg = McpHttpConfig {
                bearer_token,
                allow_insecure_no_auth: insecure_no_auth,
                bound_port: Some(addr.port()),
                allow_remote: !addr.ip().is_loopback(),
            };
            if let Err(e) = rt.block_on(serve_mcp_http_with_config(engine, addr, http_cfg)) {
                emit_gate_error(e.diagnostic_code(), e.to_string());
                return Err(());
            }
            Ok(())
        }
    }
}

fn run_mcp_config(
    client: McpClientArg,
    policy_dir: PathBuf,
    pubkeys: Vec<String>,
    ledger: Option<PathBuf>,
    axiom_bin: Option<PathBuf>,
) -> Result<(), ()> {
    let bin = axiom_bin.unwrap_or_else(|| {
        std::env::current_exe().unwrap_or_else(|_| PathBuf::from("axiom-gate"))
    });
    match generate_mcp_client_config_with_pubkeys(
        client.as_str(),
        &bin,
        &policy_dir,
        ledger.as_deref(),
        &pubkeys,
    ) {
        Ok(val) => {
            println!("{}", serde_json::to_string_pretty(&val).unwrap());
            Ok(())
        }
        Err(e) => {
            emit_gate_error(e.diagnostic_code(), e.to_string());
            Err(())
        }
    }
}

fn run_gate_audit(args: GateAuditArgs) -> Result<(), ()> {
    match args.command {
        GateAuditSubcommand::Verify {
            ledger,
            pubkey,
            expected_head,
            min_entries,
            json: json_mode,
        } => match verify_audit_ledger_with_options(
            &ledger,
            &pubkey,
            expected_head.as_deref(),
            min_entries,
        ) {
            Ok(rep) => {
                if json_mode {
                    println!("{}", serde_json::to_string_pretty(&rep).unwrap());
                } else if rep.valid {
                    println!(
                        "[axiom-gate audit verify] VALID entries={}/{} allowed={} blocked={} head={}",
                        rep.verified_entries,
                        rep.total_entries,
                        rep.allowed_count,
                        rep.blocked_count,
                        rep.head_hash
                    );
                } else {
                    println!(
                        "[axiom-gate audit verify] TAMPERED seq={:?} code={} reason={}",
                        rep.first_invalid_seq,
                        rep.failure_code.as_deref().unwrap_or("CHAIN_TAMPERED"),
                        rep.failure_reason.as_deref().unwrap_or("")
                    );
                }
                if rep.valid {
                    Ok(())
                } else {
                    Err(())
                }
            }
            Err(e) => {
                emit_gate_error(e.diagnostic_code(), e.to_string());
                Err(())
            }
        },
        GateAuditSubcommand::Export {
            ledger,
            out,
            format,
            pubkey,
            allow_invalid,
            json: json_mode,
        } => {
            let report = match verify_audit_ledger_with_options(&ledger, &pubkey, None, None) {
                Ok(r) => r,
                Err(e) => {
                    emit_gate_error(e.diagnostic_code(), e.to_string());
                    return Err(());
                }
            };
            let entries = match read_audit_entries(&ledger, None) {
                Ok(es) => es,
                Err(e) => {
                    emit_gate_error(e.diagnostic_code(), e.to_string());
                    return Err(());
                }
            };
            let fmt = format.unwrap_or_else(|| {
                if out
                    .extension()
                    .and_then(|e| e.to_str())
                    .is_some_and(|e| e.eq_ignore_ascii_case("json"))
                {
                    ExportFormatArg::Json
                } else {
                    ExportFormatArg::Html
                }
            });

            let rendered = match fmt {
                ExportFormatArg::Html => export_compliance_html(&report, &entries),
                ExportFormatArg::Json => match export_compliance_json(&report, &entries) {
                    Ok(s) => s,
                    Err(e) => {
                        emit_gate_error(e.diagnostic_code(), e.to_string());
                        return Err(());
                    }
                },
            };

            if let Some(parent) = out.parent() {
                if !parent.as_os_str().is_empty() {
                    let _ = fs::create_dir_all(parent);
                }
            }
            if let Err(e) = fs::write(&out, rendered.as_bytes()) {
                emit_gate_error(
                    "E0101_IO_ERROR",
                    format!("Failed writing compliance report '{}': {e}", out.display()),
                );
                return Err(());
            }

            let summary = json!({
                "status": if report.valid { "SUCCESS" } else { "INVALID_LEDGER" },
                "output_path": out.display().to_string(),
                "format": match fmt { ExportFormatArg::Html => "html", ExportFormatArg::Json => "json" },
                "chain_valid": report.valid,
                "failure_code": report.failure_code,
                "total_entries": report.total_entries,
            });
            if json_mode {
                println!("{}", serde_json::to_string_pretty(&summary).unwrap());
            } else {
                println!(
                    "[axiom-gate audit export] Wrote {} ({} entries, valid={})",
                    out.display(),
                    report.total_entries,
                    report.valid
                );
            }
            if report.valid || allow_invalid {
                Ok(())
            } else {
                Err(())
            }
        }
    }
}

fn run_arena(
    policy_dir: Option<PathBuf>,
    scenario: Option<String>,
    ledger: Option<PathBuf>,
    key_path: Option<PathBuf>,
    json_mode: bool,
) -> Result<(), ()> {
    let pol_dir = policy_dir.unwrap_or_else(|| PathBuf::from("."));
    let cfg = build_engine_config(pol_dir, Vec::new(), false, ledger, key_path, None, None)?;
    let engine = match GateEngine::new(cfg) {
        Ok(e) => e,
        Err(e) => {
            emit_gate_error(e.diagnostic_code(), e.to_string());
            return Err(());
        }
    };

    match run_arena_scenarios(&engine, scenario.as_deref()) {
        Ok(report) => {
            if json_mode {
                println!("{}", serde_json::to_string_pretty(&report).unwrap());
            } else {
                println!(
                    "[axiom-gate arena] {}/{} attacks blocked at expected lock ({:.1} ms)",
                    report.passed, report.total, report.total_elapsed_ms
                );
                for s in &report.scenarios {
                    println!(
                        "  [{}] {:<22} lock={:?}/{} code={}",
                        if s.passed { "PASS" } else { "FAIL" },
                        s.id,
                        s.actual_lock,
                        s.expected_lock,
                        s.actual_code.as_deref().unwrap_or("NONE")
                    );
                }
            }
            if report.all_passed {
                Ok(())
            } else {
                Err(())
            }
        }
        Err(e) => {
            emit_gate_error(e.diagnostic_code(), e.to_string());
            Err(())
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn run_studio(
    policy_dir: PathBuf,
    host: String,
    port: u16,
    ui_dir: Option<PathBuf>,
    studio_token: Option<String>,
    enable_signing: bool,
    allow_remote_with_token: bool,
    ledger: Option<PathBuf>,
    key_path: Option<PathBuf>,
    pubkeys: Vec<String>,
    allow_unpinned_dev: bool,
    license: Option<String>,
    license_pubkey: Option<String>,
) -> Result<(), ()> {
    let addr: SocketAddr = match format!("{host}:{port}").parse() {
        Ok(a) => a,
        Err(e) => {
            emit_gate_error(
                "E0732_GATE_SCHEMA_INVALID",
                format!("Invalid studio bind address '{host}:{port}': {e}"),
            );
            return Err(());
        }
    };

    let effective_ledger = ledger.or_else(|| Some(policy_dir.join("audit_ledger.jsonl")));
    let cfg = build_engine_config(
        policy_dir,
        pubkeys,
        allow_unpinned_dev,
        effective_ledger,
        key_path,
        license,
        license_pubkey,
    )?;
    let engine = match GateEngine::new(cfg) {
        Ok(e) => Arc::new(e),
        Err(e) => {
            emit_gate_error(e.diagnostic_code(), e.to_string());
            return Err(());
        }
    };

    let rt = match tokio::runtime::Runtime::new() {
        Ok(r) => r,
        Err(e) => {
            emit_gate_error("E0101_IO_ERROR", format!("Tokio runtime init failed: {e}"));
            return Err(());
        }
    };
    let studio_cfg = StudioConfig {
        ui_dir,
        auth_token: studio_token,
        enable_signing,
        allow_remote_with_token,
        bound_port: Some(addr.port()),
    };
    if let Err(e) = rt.block_on(serve_studio_with_config(engine, addr, studio_cfg)) {
        emit_gate_error(e.diagnostic_code(), e.to_string());
        return Err(());
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use axiom_gate::{hash_holder_email, mint_license, ProLicensePayload};

    #[test]
    fn test_cli_gate_keygen_sign_verify_run_audit_and_golden_license() {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "axiom_gate_cli_unit_{}_{nonce}",
            std::process::id()
        ));
        let jail = dir.join("jail");
        let pol_dir = dir.join("policies");
        fs::create_dir_all(&jail).unwrap();
        fs::create_dir_all(&pol_dir).unwrap();
        fs::write(jail.join("sample.txt"), "cli gate ok").unwrap();

        let key_path = dir.join("org.key.json");
        run_gate_command(GateArgs {
            command: GateSubcommand::Keygen {
                out: key_path.clone(),
                json: true,
            },
        })
        .expect("gate keygen");

        let kp = GateKeypair::load_from_file(&key_path).unwrap();
        let pub_file = dir.join("org.pub");
        fs::write(&pub_file, format!("{}\n", kp.public_key_string())).unwrap();

        let ws = find_workspace_root(&dir);
        let tool = ws.join("projects/axiom_gate/tools/core/secret_safe_reader.axiom");
        assert!(tool.is_file());

        run_gate_command(GateArgs {
            command: GateSubcommand::Sign {
                tool,
                policy: None,
                key: key_path.clone(),
                out_dir: Some(pol_dir.clone()),
                tool_name: Some("secret_safe_reader".into()),
                entry: Some("read_safe_file".into()),
                pack_tier: Some("core".into()),
                allow_dir: vec![jail.to_string_lossy().to_string()],
                allow_host: Vec::new(),
                json: true,
            },
        })
        .expect("gate sign");

        let policy_path = pol_dir.join("secret_safe_reader.gate.policy.json");
        assert!(policy_path.is_file());

        // Empty keyring verify MUST fail closed
        run_gate_command(GateArgs {
            command: GateSubcommand::Verify {
                policy: policy_path.clone(),
                pubkey: Vec::new(),
                allow_unpinned_dev: false,
                offline_no_source: false,
                json: true,
            },
        })
        .expect_err("empty keyring verify must fail closed");

        // Verify via `.pub` file path MUST pass
        run_gate_command(GateArgs {
            command: GateSubcommand::Verify {
                policy: policy_path.clone(),
                pubkey: vec![pub_file.to_string_lossy().to_string()],
                allow_unpinned_dev: false,
                offline_no_source: false,
                json: true,
            },
        })
        .expect("gate verify with .pub file");

        let ledger = dir.join("audit_ledger.jsonl");
        run_gate_command(GateArgs {
            command: GateSubcommand::Run {
                policy: policy_path.clone(),
                args: r#"{"path":"sample.txt","max_chars":128}"#.into(),
                caller: "cli-test".into(),
                ledger: Some(ledger.clone()),
                key: Some(key_path.clone()),
                pubkey: vec![pub_file.to_string_lossy().to_string()],
                allow_unpinned_dev: false,
                license: None,
                license_pubkey: None,
                json: true,
            },
        })
        .expect("gate run allowed");

        run_gate_command(GateArgs {
            command: GateSubcommand::Run {
                policy: policy_path,
                args: r#"{"path":"../../.env","max_chars":128}"#.into(),
                caller: "cli-test".into(),
                ledger: Some(ledger.clone()),
                key: Some(key_path),
                pubkey: vec![kp.public_key_string()],
                allow_unpinned_dev: false,
                license: None,
                license_pubkey: None,
                json: true,
            },
        })
        .expect_err("path traversal must exit Err");

        let entries = read_audit_entries(&ledger, None).unwrap();
        assert_eq!(entries.len(), 2);
        let head = entries.last().unwrap().receipt_hash.clone();

        run_gate_command(GateArgs {
            command: GateSubcommand::Audit(GateAuditArgs {
                command: GateAuditSubcommand::Verify {
                    ledger: ledger.clone(),
                    pubkey: vec![pub_file.to_string_lossy().to_string()],
                    expected_head: Some(head),
                    min_entries: Some(2),
                    json: true,
                },
            }),
        })
        .expect("gate audit verify with expected_head + min_entries");

        let report_html = dir.join("compliance.html");
        run_gate_command(GateArgs {
            command: GateSubcommand::Audit(GateAuditArgs {
                command: GateAuditSubcommand::Export {
                    ledger: ledger.clone(),
                    out: report_html.clone(),
                    format: Some(ExportFormatArg::Html),
                    pubkey: vec![kp.public_key_string()],
                    allow_invalid: false,
                    json: true,
                },
            }),
        })
        .expect("gate audit export");
        assert!(fs::read_to_string(&report_html)
            .unwrap()
            .contains("CHAIN VERIFIED"));

        // Verify cross-language golden GATE-PRO-V1 token via CLI
        let golden_token = "GATE-PRO-V1.eyJleHBpcmVzX2F0X21zIjpudWxsLCJob2xkZXJfZW1haWxfaGFzaCI6ImJsYWtlMzpjZjg2MTVlNmMxZjhlYjJhMTM1NjNjMWQ5ZTBiMGM5Y2RkMDNhNDlmZmUwMDQzMmFjY2MxOTk1OGFhMjRhNmY2IiwiaXNzdWVkX2F0X21zIjoxNzY3MjI1NjAwMDAwLCJsaWNlbnNlX2lkIjoibGljX2dvbGRlbl92MV8wMDAxIiwidGllciI6InByb19hbGwiLCJ2ZXJzaW9uIjoxLCJ3aG9wX21lbWJlcnNoaXBfaWQiOiJtZW1fd2hvcF9nb2xkZW5fMDAwMSJ9.0c-tcIyCdDihTAdytoWGPqrUTyQIZz4hiVAGpGI06BQLud1qOPWX3s8nj3-qsZUrdmTranyAU1LkopPAoeuHAA";
        let golden_pub =
            "ed25519:2152f8d19b791d24453242e15f2eab6cb7cffa7b6a5ed30097960e069881db12";
        run_gate_command(GateArgs {
            command: GateSubcommand::Pack(PackArgs {
                command: PackSubcommand::VerifyLicense {
                    token: golden_token.into(),
                    pubkey: Some(golden_pub.into()),
                    json: true,
                },
            }),
        })
        .expect("golden license verify via CLI");

        // Verify team_org annual license via CLI
        let team_kp = GateKeypair::from_seed([0x24u8; 32]);
        let team_tok = mint_license(
            &ProLicensePayload {
                version: 1,
                license_id: "lic_team_cli_001".into(),
                tier: "team_org".into(),
                holder_email_hash: hash_holder_email("team@acme.example"),
                issued_at_ms: now_epoch_ms(),
                expires_at_ms: Some(now_epoch_ms() + 86_400_000),
                whop_membership_id: "mem_team_cli_001".into(),
            },
            &team_kp,
        )
        .expect("mint team_org token");
        run_gate_command(GateArgs {
            command: GateSubcommand::Pack(PackArgs {
                command: PackSubcommand::VerifyLicense {
                    token: team_tok,
                    pubkey: Some(team_kp.public_key_string()),
                    json: true,
                },
            }),
        })
        .expect("team_org license verify via CLI");

        run_gate_command(GateArgs {
            command: GateSubcommand::McpConfig {
                client: McpClientArg::Claude,
                policy_dir: pol_dir,
                pubkey: vec![pub_file.to_string_lossy().to_string()],
                ledger: Some(ledger),
                axiom_bin: Some(PathBuf::from("axiom-gate")),
            },
        })
        .expect("mcp-config");

        let _ = fs::remove_dir_all(&dir);
    }

    #[test]
    fn test_cli_gate_standalone_init_and_audit_export_guard() {
        let nonce = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = std::env::temp_dir().join(format!(
            "axiom_gate_cli_init_{}_{nonce}",
            std::process::id()
        ));
        fs::create_dir_all(&dir).unwrap();

        run_gate_command(GateArgs {
            command: GateSubcommand::Init {
                dir: dir.clone(),
                json: true,
            },
        })
        .expect("standalone axiom-gate init");

        let gitignore = fs::read_to_string(dir.join(".gitignore")).unwrap();
        assert!(gitignore.contains("keys/*.key.json"));
        assert!(gitignore.contains(".env"));
        assert!(dir.join("keys/gate.key.json").is_file());
        assert!(dir.join("keys/gate.pub").is_file());

        let pol_dir = dir.join("policies");
        for tool in [
            "secret_safe_reader",
            "capped_refund_guard",
            "allowlisted_webhook_sender",
            "jailed_report_writer",
        ] {
            assert!(
                pol_dir.join(format!("{tool}.gate.policy.json")).is_file(),
                "expected signed policy for {tool}"
            );
        }

        let refund_pol =
            axiom_gate::GatePolicy::load_from_file(&pol_dir.join("capped_refund_guard.gate.policy.json"))
                .expect("load signed capped_refund_guard policy");
        assert!(refund_pol.pinned_args.contains_key("max_refund_cents"));
        assert!(refund_pol.pinned_args.contains_key("billing_url"));
        assert!(refund_pol.pinned_args.contains_key("journal_path"));
        assert!(!refund_pol.sandbox.secret_bindings.is_empty());
        assert_eq!(refund_pol.sandbox.secret_bindings[0].env_var, "STRIPE_API_KEY");

        // `audit export` MUST fail non-zero on missing/invalid ledger unless `--allow-invalid` is set
        let missing_ledger = dir.join("missing_ledger.jsonl");
        let export_out = dir.join("invalid_export.html");
        run_gate_command(GateArgs {
            command: GateSubcommand::Audit(GateAuditArgs {
                command: GateAuditSubcommand::Export {
                    ledger: missing_ledger.clone(),
                    out: export_out.clone(),
                    format: Some(ExportFormatArg::Html),
                    pubkey: Vec::new(),
                    allow_invalid: false,
                    json: true,
                },
            }),
        })
        .expect_err("audit export without --allow-invalid must exit Err on missing ledger");

        run_gate_command(GateArgs {
            command: GateSubcommand::Audit(GateAuditArgs {
                command: GateAuditSubcommand::Export {
                    ledger: missing_ledger,
                    out: export_out,
                    format: Some(ExportFormatArg::Html),
                    pubkey: Vec::new(),
                    allow_invalid: true,
                    json: true,
                },
            }),
        })
        .expect("audit export with --allow-invalid must succeed");

        let _ = fs::remove_dir_all(&dir);
    }
}
