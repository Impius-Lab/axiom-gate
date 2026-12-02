#![forbid(unsafe_code)]

//! Native CLI wiring for AXIOM Gate (`crates/axiom-gate-cli`).
//!
//! Shared between the lean standalone `axiom-gate` binary and the umbrella
//! `axiom gate ...` subcommand with zero code duplication.

use std::fs;
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::sync::Arc;
use std::time::{SystemTime, UNIX_EPOCH};

use axiom_ffi::AllowedHttpRoute;
use axiom_gate::linker::find_workspace_root;
use axiom_gate::{
    evaluate_license_status, export_compliance_html, export_compliance_json,
    generate_mcp_client_config, read_audit_entries, run_arena_scenarios, serve_mcp_http,
    serve_mcp_stdio, serve_studio, sign_tool_bundle, verify_audit_ledger, verify_policy_file,
    GateEngine, GateEngineConfig, GateKeypair, GatePolicyDraft, GateSandboxSpec, PackTier,
    DEFAULT_PRO_LICENSE_PUBKEY,
};
use clap::{Args, Subcommand, ValueEnum};
use serde_json::json;

/// CLI arguments for `axiom-gate` / `axiom gate`.
#[derive(Args, Debug, Clone)]
pub struct GateArgs {
    #[command(subcommand)]
    pub command: GateSubcommand,
}

#[derive(Subcommand, Debug, Clone)]
pub enum GateSubcommand {
    /// Scaffold a ready-to-run AXIOM Gate workspace (org keypair, Core 4 signed policies, .env.example)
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

        /// Trusted organization Ed25519 public key(s) (repeatable)
        #[arg(long = "pubkey", value_name = "ED25519_PUBKEY")]
        pubkey: Vec<String>,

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

        /// Trusted organization Ed25519 public key(s) (repeatable)
        #[arg(long = "pubkey", value_name = "ED25519_PUBKEY")]
        pubkey: Vec<String>,

        /// Optional offline GATE-PRO-V1 license token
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

        /// Optional Authorization: Bearer token required on HTTP requests
        #[arg(long = "bearer-token")]
        bearer_token: Option<String>,

        /// Optional append-only audit_ledger.jsonl path
        #[arg(long, value_name = "LEDGER_PATH")]
        ledger: Option<PathBuf>,

        /// Optional Ed25519 keyfile used to sign AuditReceipts
        #[arg(long, value_name = "KEY_PATH")]
        key: Option<PathBuf>,

        /// Trusted organization Ed25519 public key(s) (repeatable)
        #[arg(long = "pubkey", value_name = "ED25519_PUBKEY")]
        pubkey: Vec<String>,

        /// Optional offline GATE-PRO-V1 license token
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

        /// Optional audit_ledger.jsonl path to include in server args
        #[arg(long, value_name = "LEDGER_PATH")]
        ledger: Option<PathBuf>,

        /// Optional explicit path to axiom-gate (or axiom) binary (defaults to current executable)
        #[arg(long = "axiom-bin", value_name = "PATH")]
        axiom_bin: Option<PathBuf>,
    },

    /// Verify or export tamper-evident BLAKE3 + Ed25519 audit ledgers
    Audit(GateAuditArgs),

    /// Run all 10 live adversarial prompt-injection & policy-violation scenarios against real compiled tools
    Arena {
        /// Optional policy directory (uses loaded tools when present, or workspace tools)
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

        /// Host interface to bind (defaults to 127.0.0.1)
        #[arg(long, default_value = "127.0.0.1")]
        host: String,

        /// Port to bind (defaults to 8790)
        #[arg(long, default_value_t = 8790)]
        port: u16,

        /// Optional path to built Studio SPA dist directory
        #[arg(long = "ui-dir", value_name = "DIR")]
        ui_dir: Option<PathBuf>,

        /// Optional audit_ledger.jsonl path
        #[arg(long, value_name = "LEDGER_PATH")]
        ledger: Option<PathBuf>,

        /// Optional Ed25519 keyfile used for Studio signing & receipts
        #[arg(long, value_name = "KEY_PATH")]
        key: Option<PathBuf>,

        /// Trusted organization Ed25519 public key(s) (repeatable)
        #[arg(long = "pubkey", value_name = "ED25519_PUBKEY")]
        pubkey: Vec<String>,

        /// Optional offline GATE-PRO-V1 license token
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

        /// Optional offline GATE-PRO-V1 license token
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

        /// Optional trusted receipt signer public key(s) (repeatable)
        #[arg(long = "pubkey", value_name = "ED25519_PUBKEY")]
        pubkey: Vec<String>,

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

        /// Optional trusted receipt signer public key(s) (repeatable)
        #[arg(long = "pubkey", value_name = "ED25519_PUBKEY")]
        pubkey: Vec<String>,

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

fn build_engine_config(
    policy_dir: PathBuf,
    pubkeys: Vec<String>,
    ledger: Option<PathBuf>,
    key_path: Option<PathBuf>,
    license: Option<String>,
    license_pubkey: Option<String>,
) -> Result<GateEngineConfig, ()> {
    let mut cfg = GateEngineConfig::for_policy_dir(policy_dir);
    cfg.trusted_pubkeys = pubkeys;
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
            json: json_mode,
        } => run_verify(policy, pubkey, json_mode),
        GateSubcommand::Run {
            policy,
            args,
            caller,
            ledger,
            key,
            pubkey,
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
            ledger,
            key,
            pubkey,
            license,
            license_pubkey,
        } => run_mcp_serve(
            policy_dir,
            transport,
            addr,
            bearer_token,
            ledger,
            key,
            pubkey,
            license,
            license_pubkey,
        ),
        GateSubcommand::McpConfig {
            client,
            policy_dir,
            ledger,
            axiom_bin,
        } => run_mcp_config(client, policy_dir, ledger, axiom_bin),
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
            ledger,
            key,
            pubkey,
            license,
            license_pubkey,
        } => run_studio(
            policy_dir,
            host,
            port,
            ui_dir,
            ledger,
            key,
            pubkey,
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

fn run_init(dir: PathBuf, json_mode: bool) -> Result<(), ()> {
    let keys_dir = dir.join("keys");
    let policies_dir = dir.join("policies");
    let data_dir = dir.join("data");
    let reports_dir = data_dir.join("reports");
    let refunds_dir = data_dir.join("refund_logs");

    for d in [
        &dir,
        &keys_dir,
        &policies_dir,
        &data_dir,
        &reports_dir,
        &refunds_dir,
    ] {
        if let Err(e) = fs::create_dir_all(d) {
            emit_gate_error(
                "E0101_IO_ERROR",
                format!("Failed creating '{}': {e}", d.display()),
            );
            return Err(());
        }
    }

    let key_path = keys_dir.join("gate.key.json");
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

    let sample_doc = data_dir.join("readme.md");
    if !sample_doc.is_file() {
        let _ = fs::write(
            &sample_doc,
            "# AXIOM Gate Sandboxed Data Folder\n\nOnly files inside this directory are readable by jailed tools.\n",
        );
    }

    let env_example = dir.join(".env.example");
    if !env_example.is_file() {
        let _ = fs::write(
            &env_example,
            "# AXIOM Gate Zero-Secret Host Broker Environment Variables\n\
             # Secrets are injected by the Rust host strictly on allowlisted HTTPS routes.\n\
             # Neither the LLM nor compiled Wasm tools ever read these values.\n\
             STRIPE_API_KEY=\n\
             SLACK_WEBHOOK_TOKEN=\n\
             GITHUB_TOKEN=\n\
             HYPERLIQUID_API_KEY=\n\
             AXIOM_GATE_LICENSE=\n",
        );
    }

    // Automatically sign the Core 4 Starter Pack if present in the AXIOM workspace
    let ws_root = find_workspace_root(&dir);
    let core_dir = ws_root
        .join("projects")
        .join("axiom_gate")
        .join("tools")
        .join("core");
    let mut signed_tools = Vec::new();
    let core_specs: [(&str, &str, &str, GateSandboxSpec); 4] = [
        (
            "secret_safe_reader",
            "read_safe_file",
            "Read files from jailed directory with automatic API key and PII redaction",
            GateSandboxSpec {
                allow_dirs: vec![data_dir.to_string_lossy().to_string()],
                block_private_ips: true,
                ..Default::default()
            },
        ),
        (
            "capped_refund_guard",
            "process_refund",
            "Issue bounded customer refunds with Z3-proven financial ceiling",
            GateSandboxSpec {
                allow_dirs: vec![refunds_dir.to_string_lossy().to_string()],
                allow_routes: vec![AllowedHttpRoute::new(
                    "https",
                    "POST",
                    "api.stripe.com:443",
                    "/v1/refunds",
                )],
                block_private_ips: true,
                ..Default::default()
            },
        ),
        (
            "allowlisted_webhook_sender",
            "send_alert_webhook",
            "Send outbound operational alerts strictly to allowlisted webhooks with secret scanning",
            GateSandboxSpec {
                allow_routes: vec![AllowedHttpRoute::new(
                    "https",
                    "POST",
                    "hooks.slack.com:443",
                    "/services/",
                )],
                block_private_ips: true,
                ..Default::default()
            },
        ),
        (
            "jailed_report_writer",
            "write_safe_report",
            "Write markdown/txt/json/csv reports inside jailed directory while blocking scripts",
            GateSandboxSpec {
                allow_dirs: vec![reports_dir.to_string_lossy().to_string()],
                block_private_ips: true,
                ..Default::default()
            },
        ),
    ];

    for (name, entry, desc, sandbox) in core_specs {
        let tool_file = core_dir.join(format!("{name}.axiom"));
        if tool_file.is_file() {
            match sign_tool_bundle(
                &tool_file,
                GatePolicyDraft {
                    tool_name: Some(name.into()),
                    pack_tier: Some(PackTier::Core),
                    description: Some(desc.into()),
                    entry_function: Some(entry.into()),
                    sandbox,
                    ..Default::default()
                },
                &keypair,
                &policies_dir,
                std::slice::from_ref(&ws_root),
            ) {
                Ok(res) => signed_tools.push(res.tool_name),
                Err(e) => {
                    emit_gate_error(e.diagnostic_code(), e.to_string());
                    return Err(());
                }
            }
        }
    }

    let report = json!({
        "status": "SUCCESS",
        "workspace_dir": dir.display().to_string(),
        "key_path": key_path.display().to_string(),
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

fn run_verify(policy_path: PathBuf, pubkeys: Vec<String>, json_mode: bool) -> Result<(), ()> {
    let ws_root = find_workspace_root(&policy_path);
    match verify_policy_file(&policy_path, &pubkeys, &[ws_root]) {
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
    let cfg = build_engine_config(pol_dir, pubkeys, ledger, key_path, license, license_pubkey)?;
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
            let cfg =
                build_engine_config(policy_dir, Vec::new(), None, None, license, license_pubkey)?;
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
    ledger: Option<PathBuf>,
    key_path: Option<PathBuf>,
    pubkeys: Vec<String>,
    license: Option<String>,
    license_pubkey: Option<String>,
) -> Result<(), ()> {
    let cfg = build_engine_config(policy_dir, pubkeys, ledger, key_path, license, license_pubkey)?;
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
            if let Err(e) = rt.block_on(serve_mcp_http(engine, addr, bearer_token)) {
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
    ledger: Option<PathBuf>,
    axiom_bin: Option<PathBuf>,
) -> Result<(), ()> {
    let bin = axiom_bin.unwrap_or_else(|| {
        std::env::current_exe().unwrap_or_else(|_| PathBuf::from("axiom-gate"))
    });
    match generate_mcp_client_config(client.as_str(), &bin, &policy_dir, ledger.as_deref()) {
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
            json: json_mode,
        } => match verify_audit_ledger(&ledger, &pubkey) {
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
            json: json_mode,
        } => {
            let report = match verify_audit_ledger(&ledger, &pubkey) {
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
                "status": "SUCCESS",
                "output_path": out.display().to_string(),
                "format": match fmt { ExportFormatArg::Html => "html", ExportFormatArg::Json => "json" },
                "chain_valid": report.valid,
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
            Ok(())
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
    let cfg = build_engine_config(pol_dir, Vec::new(), ledger, key_path, None, None)?;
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
    ledger: Option<PathBuf>,
    key_path: Option<PathBuf>,
    pubkeys: Vec<String>,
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
    eprintln!("[axiom-gate studio] Local Gate Studio running at http://{addr}");
    if let Err(e) = rt.block_on(serve_studio(engine, addr, ui_dir)) {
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

        run_gate_command(GateArgs {
            command: GateSubcommand::Verify {
                policy: policy_path.clone(),
                pubkey: vec![kp.public_key_string()],
                json: true,
            },
        })
        .expect("gate verify");

        let ledger = dir.join("audit_ledger.jsonl");
        run_gate_command(GateArgs {
            command: GateSubcommand::Run {
                policy: policy_path.clone(),
                args: r#"{"path":"sample.txt","max_chars":128}"#.into(),
                caller: "cli-test".into(),
                ledger: Some(ledger.clone()),
                key: Some(key_path.clone()),
                pubkey: vec![kp.public_key_string()],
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
                license: None,
                license_pubkey: None,
                json: true,
            },
        })
        .expect_err("path traversal must exit Err");

        run_gate_command(GateArgs {
            command: GateSubcommand::Audit(GateAuditArgs {
                command: GateAuditSubcommand::Verify {
                    ledger: ledger.clone(),
                    pubkey: vec![kp.public_key_string()],
                    json: true,
                },
            }),
        })
        .expect("gate audit verify");

        let report_html = dir.join("compliance.html");
        run_gate_command(GateArgs {
            command: GateSubcommand::Audit(GateAuditArgs {
                command: GateAuditSubcommand::Export {
                    ledger: ledger.clone(),
                    out: report_html.clone(),
                    format: Some(ExportFormatArg::Html),
                    pubkey: vec![kp.public_key_string()],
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
                ledger: Some(ledger),
                axiom_bin: Some(PathBuf::from("axiom-gate")),
            },
        })
        .expect("mcp-config");

        let _ = fs::remove_dir_all(&dir);
    }
}
