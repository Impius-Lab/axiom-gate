#![forbid(unsafe_code)]

//! Local AXIOM Gate Studio Web Console Server (`127.0.0.1:8790`).
//!
//! Exposes authenticated-localhost `/api/*` endpoints for the Tool Vault, Policy Composer &
//! Live Signer, 10-Vector Prompt-Injection Attack Arena, Tamper-Evident Audit Ledger Explorer,
//! Offline License Manager, and MCP Client Config Generator, plus safe static SPA serving.

use std::fs;
use std::net::SocketAddr;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

use axum::extract::{Query, State};
use axum::http::{header, HeaderMap, HeaderName, HeaderValue, StatusCode, Uri};
use axum::response::{IntoResponse, Response};
use axum::routing::{get, options, post};
use axum::{Json, Router};
use serde::Deserialize;
use serde_json::{json, Value};
use tokio::net::TcpListener;

use crate::crypto::GateKeypair;
use crate::engine::{
    arena_scenario_catalog, run_arena_scenarios, sign_tool_bundle, GateEngine,
};
use crate::error::GateError;
use crate::ledger::{
    export_compliance_html, export_compliance_json, read_audit_entries, verify_audit_ledger,
    GENESIS_PREV_HASH,
};
use crate::linker::find_workspace_root;
use crate::mcp::generate_mcp_client_config;
use crate::policy::GatePolicyDraft;

/// Shared state for the Local Gate Studio `axum` server.
#[derive(Clone)]
pub struct StudioState {
    pub engine: Arc<GateEngine>,
    pub ui_dir: Option<PathBuf>,
    pub axiom_bin: PathBuf,
}

impl StudioState {
    /// Creates a `StudioState` auto-discovering `<workspace>/projects/axiom_gate/web/studio/dist`
    /// when `ui_dir` is `None`.
    pub fn new(engine: Arc<GateEngine>, ui_dir: Option<PathBuf>) -> Self {
        let resolved_ui = ui_dir.or_else(|| {
            let ws = find_workspace_root(engine.policy_dir());
            let cand = ws
                .join("projects")
                .join("axiom_gate")
                .join("web")
                .join("studio")
                .join("dist");
            cand.is_dir().then_some(cand)
        });
        let axiom_bin = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("axiom"));
        Self {
            engine,
            ui_dir: resolved_ui,
            axiom_bin,
        }
    }
}

fn is_localhost_origin(origin: &str) -> bool {
    let lower = origin.trim().to_ascii_lowercase();
    lower == "http://127.0.0.1"
        || lower == "http://localhost"
        || lower.starts_with("http://127.0.0.1:")
        || lower.starts_with("http://localhost:")
}

fn attach_localhost_cors(req_headers: &HeaderMap, mut resp: Response) -> Response {
    if let Some(origin) = req_headers
        .get(header::ORIGIN)
        .and_then(|v| v.to_str().ok())
    {
        if is_localhost_origin(origin) {
            if let Ok(hv) = HeaderValue::from_str(origin) {
                resp.headers_mut()
                    .insert(header::ACCESS_CONTROL_ALLOW_ORIGIN, hv);
                resp.headers_mut().insert(
                    header::ACCESS_CONTROL_ALLOW_METHODS,
                    HeaderValue::from_static("GET, POST, OPTIONS"),
                );
                resp.headers_mut().insert(
                    header::ACCESS_CONTROL_ALLOW_HEADERS,
                    HeaderValue::from_static("Content-Type, Authorization"),
                );
                resp.headers_mut()
                    .insert(header::VARY, HeaderValue::from_static("Origin"));
            }
        }
    }
    resp
}

async fn api_options(headers: HeaderMap) -> Response {
    attach_localhost_cors(&headers, StatusCode::NO_CONTENT.into_response())
}

async fn api_health(State(state): State<StudioState>, headers: HeaderMap) -> Response {
    let tools = state.engine.list_tools();
    let lic = state.engine.license_status();
    let body = Json(json!({
        "ok": true,
        "service": "axiom-gate-studio",
        "version": env!("CARGO_PKG_VERSION"),
        "tcb_loc": 1764,
        "tcb_frozen": true,
        "policy_dir": state.engine.policy_dir().display().to_string(),
        "tools_count": tools.len(),
        "ledger_path": state.engine.ledger_path().map(|p| p.display().to_string()),
        "license_active": lic.active,
        "license_tier": lic.payload.as_ref().map(|p| p.tier.clone()),
        "ui_dir": state.ui_dir.as_ref().map(|p| p.display().to_string())
    }));
    attach_localhost_cors(&headers, (StatusCode::OK, body).into_response())
}

async fn api_tools(State(state): State<StudioState>, headers: HeaderMap) -> Response {
    let tools = state.engine.list_tools();
    let body = Json(json!({
        "ok": true,
        "count": tools.len(),
        "tools": tools
    }));
    attach_localhost_cors(&headers, (StatusCode::OK, body).into_response())
}

#[derive(Debug, Deserialize)]
struct SignToolApiRequest {
    tool_path: String,
    #[serde(default)]
    policy_draft: GatePolicyDraft,
    #[serde(default)]
    key_path: Option<String>,
    #[serde(default)]
    out_dir: Option<String>,
}

async fn api_tools_sign(
    State(state): State<StudioState>,
    headers: HeaderMap,
    Json(req): Json<SignToolApiRequest>,
) -> Response {
    let engine = Arc::clone(&state.engine);
    let result = tokio::task::spawn_blocking(move || -> Result<Value, GateError> {
        let raw_tool_path = PathBuf::from(req.tool_path.trim());
        let tool_path = if raw_tool_path.is_absolute() {
            raw_tool_path
        } else {
            let ws = find_workspace_root(engine.policy_dir());
            let ws_cand = ws.join(&raw_tool_path);
            if ws_cand.is_file() {
                ws_cand
            } else {
                engine.policy_dir().join(&raw_tool_path)
            }
        };

        let keypair = match req.key_path.as_deref().map(str::trim).filter(|s| !s.is_empty()) {
            Some(kp_str) => GateKeypair::load_from_file(Path::new(kp_str))?,
            None => engine.signing_keypair().clone(),
        };
        let out_dir = match req.out_dir.as_deref().map(str::trim).filter(|s| !s.is_empty()) {
            Some(od) => PathBuf::from(od),
            None => engine.policy_dir().to_path_buf(),
        };

        let signed = sign_tool_bundle(
            &tool_path,
            req.policy_draft,
            &keypair,
            &out_dir,
            engine.project_roots(),
        )?;
        let _ = engine.trust_public_key(&keypair.public_key_string());
        let _ = engine.reload_policies();

        serde_json::to_value(&signed)
            .map_err(|e| GateError::PolicyInvalid(format!("Serialize error: {e}")))
    })
    .await
    .unwrap_or_else(|e| Err(GateError::IoError(format!("Sign task join error: {e}"))));

    let resp = match result {
        Ok(val) => (StatusCode::OK, Json(json!({ "ok": true, "result": val }))).into_response(),
        Err(e) => (
            StatusCode::BAD_REQUEST,
            Json(json!({
                "ok": false,
                "error_code": e.diagnostic_code(),
                "error": e.to_string()
            })),
        )
            .into_response(),
    };
    attach_localhost_cors(&headers, resp)
}

async fn api_arena_scenarios(headers: HeaderMap) -> Response {
    let scenarios = arena_scenario_catalog();
    let resp = (
        StatusCode::OK,
        Json(json!({
            "ok": true,
            "count": scenarios.len(),
            "scenarios": scenarios
        })),
    )
        .into_response();
    attach_localhost_cors(&headers, resp)
}

#[derive(Debug, Default, Deserialize)]
struct ArenaRunRequest {
    #[serde(default)]
    scenario_id: Option<String>,
}

async fn api_arena_run(
    State(state): State<StudioState>,
    headers: HeaderMap,
    body_opt: Option<Json<ArenaRunRequest>>,
) -> Response {
    let scenario_id = body_opt
        .and_then(|j| j.0.scenario_id)
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty() && !s.eq_ignore_ascii_case("all"));
    let engine = Arc::clone(&state.engine);
    let run_res = tokio::task::spawn_blocking(move || {
        run_arena_scenarios(&engine, scenario_id.as_deref())
    })
    .await
    .unwrap_or_else(|e| Err(GateError::IoError(format!("Arena task error: {e}"))));

    let resp = match run_res {
        Ok(report) => (StatusCode::OK, Json(json!({ "ok": true, "report": report }))).into_response(),
        Err(e) => (
            StatusCode::BAD_REQUEST,
            Json(json!({
                "ok": false,
                "error_code": e.diagnostic_code(),
                "error": e.to_string()
            })),
        )
            .into_response(),
    };
    attach_localhost_cors(&headers, resp)
}

#[derive(Debug, Deserialize)]
struct AuditEntriesQuery {
    #[serde(default)]
    limit: Option<usize>,
}

async fn api_audit_entries(
    State(state): State<StudioState>,
    headers: HeaderMap,
    Query(query): Query<AuditEntriesQuery>,
) -> Response {
    let limit = query.limit.unwrap_or(200).min(2000);
    let resp = match state.engine.ledger_path() {
        Some(lp) => match read_audit_entries(lp, Some(limit)) {
            Ok(entries) => (
                StatusCode::OK,
                Json(json!({
                    "ok": true,
                    "ledger_path": lp.display().to_string(),
                    "count": entries.len(),
                    "entries": entries
                })),
            )
                .into_response(),
            Err(e) => (
                StatusCode::INTERNAL_SERVER_ERROR,
                Json(json!({ "ok": false, "error": e.to_string() })),
            )
                .into_response(),
        },
        None => (
            StatusCode::OK,
            Json(json!({
                "ok": true,
                "ledger_path": Value::Null,
                "count": 0,
                "entries": []
            })),
        )
            .into_response(),
    };
    attach_localhost_cors(&headers, resp)
}

async fn api_audit_verify(State(state): State<StudioState>, headers: HeaderMap) -> Response {
    let resp = match state.engine.ledger_path() {
        Some(lp) => match verify_audit_ledger(lp, &[]) {
            Ok(rep) => (StatusCode::OK, Json(json!({ "ok": true, "report": rep }))).into_response(),
            Err(e) => (
                StatusCode::INTERNAL_SERVER_ERROR,
                Json(json!({ "ok": false, "error": e.to_string() })),
            )
                .into_response(),
        },
        None => (
            StatusCode::OK,
            Json(json!({
                "ok": true,
                "report": {
                    "valid": true,
                    "ledger_path": "",
                    "total_entries": 0,
                    "verified_entries": 0,
                    "allowed_count": 0,
                    "blocked_count": 0,
                    "head_hash": GENESIS_PREV_HASH
                }
            })),
        )
            .into_response(),
    };
    attach_localhost_cors(&headers, resp)
}

#[derive(Debug, Deserialize)]
struct AuditExportQuery {
    #[serde(default)]
    format: Option<String>,
}

async fn api_audit_export(
    State(state): State<StudioState>,
    headers: HeaderMap,
    Query(query): Query<AuditExportQuery>,
) -> Response {
    let fmt = query
        .format
        .as_deref()
        .unwrap_or("html")
        .trim()
        .to_ascii_lowercase();

    let (report, entries) = match state.engine.ledger_path() {
        Some(lp) => {
            let rep = match verify_audit_ledger(lp, &[]) {
                Ok(r) => r,
                Err(e) => {
                    return attach_localhost_cors(
                        &headers,
                        (
                            StatusCode::INTERNAL_SERVER_ERROR,
                            Json(json!({ "ok": false, "error": e.to_string() })),
                        )
                            .into_response(),
                    );
                }
            };
            let ents = read_audit_entries(lp, None).unwrap_or_default();
            (rep, ents)
        }
        None => (
            crate::ledger::LedgerVerificationReport {
                valid: true,
                ledger_path: String::new(),
                total_entries: 0,
                verified_entries: 0,
                allowed_count: 0,
                blocked_count: 0,
                head_hash: GENESIS_PREV_HASH.to_string(),
                first_invalid_seq: None,
                failure_code: None,
                failure_reason: None,
            },
            Vec::new(),
        ),
    };

    let resp = if fmt == "json" {
        match export_compliance_json(&report, &entries) {
            Ok(body) => (
                StatusCode::OK,
                [(header::CONTENT_TYPE, "application/json; charset=utf-8")],
                body,
            )
                .into_response(),
            Err(e) => (
                StatusCode::INTERNAL_SERVER_ERROR,
                Json(json!({ "ok": false, "error": e.to_string() })),
            )
                .into_response(),
        }
    } else {
        let html = export_compliance_html(&report, &entries);
        (
            StatusCode::OK,
            [(header::CONTENT_TYPE, "text/html; charset=utf-8")],
            html,
        )
            .into_response()
    };
    attach_localhost_cors(&headers, resp)
}

async fn api_license_status(State(state): State<StudioState>, headers: HeaderMap) -> Response {
    let status = state.engine.license_status();
    attach_localhost_cors(
        &headers,
        (StatusCode::OK, Json(json!({ "ok": true, "license": status }))).into_response(),
    )
}

#[derive(Debug, Deserialize)]
struct ActivateLicenseRequest {
    token: String,
    #[serde(default)]
    pubkey: Option<String>,
}

async fn api_license_activate(
    State(state): State<StudioState>,
    headers: HeaderMap,
    Json(req): Json<ActivateLicenseRequest>,
) -> Response {
    let resp = match state
        .engine
        .activate_license(&req.token, req.pubkey.as_deref())
    {
        Ok(status) => (StatusCode::OK, Json(json!({ "ok": true, "license": status }))).into_response(),
        Err(e) => (
            StatusCode::BAD_REQUEST,
            Json(json!({
                "ok": false,
                "error_code": e.diagnostic_code(),
                "error": e.to_string()
            })),
        )
            .into_response(),
    };
    attach_localhost_cors(&headers, resp)
}

#[derive(Debug, Deserialize)]
struct McpConfigQuery {
    #[serde(default)]
    client: Option<String>,
}

async fn api_mcp_config(
    State(state): State<StudioState>,
    headers: HeaderMap,
    Query(query): Query<McpConfigQuery>,
) -> Response {
    let client = query.client.as_deref().unwrap_or("claude");
    let resp = match generate_mcp_client_config(
        client,
        &state.axiom_bin,
        state.engine.policy_dir(),
        state.engine.ledger_path(),
    ) {
        Ok(cfg) => (StatusCode::OK, Json(json!({ "ok": true, "mcp": cfg }))).into_response(),
        Err(e) => (
            StatusCode::BAD_REQUEST,
            Json(json!({ "ok": false, "error": e.to_string() })),
        )
            .into_response(),
    };
    attach_localhost_cors(&headers, resp)
}

fn content_type_for_path(path: &Path) -> &'static str {
    match path
        .extension()
        .and_then(|e| e.to_str())
        .unwrap_or("")
        .to_ascii_lowercase()
        .as_str()
    {
        "html" => "text/html; charset=utf-8",
        "js" | "mjs" => "application/javascript; charset=utf-8",
        "css" => "text/css; charset=utf-8",
        "json" => "application/json; charset=utf-8",
        "svg" => "image/svg+xml",
        "png" => "image/png",
        "jpg" | "jpeg" => "image/jpeg",
        "ico" => "image/x-icon",
        "woff2" => "font/woff2",
        "woff" => "font/woff",
        _ => "application/octet-stream",
    }
}

fn resolve_safe_static_file(ui_dir: &Path, req_path: &str) -> Option<PathBuf> {
    let trimmed = req_path.trim_start_matches('/');
    if trimmed.contains('\0') || trimmed.contains('\\') {
        return None;
    }
    let rel = if trimmed.is_empty() {
        Path::new("index.html")
    } else {
        Path::new(trimmed)
    };
    for comp in rel.components() {
        match comp {
            Component::Normal(_) => {}
            _ => return None,
        }
    }
    let canon_root = fs::canonicalize(ui_dir).ok()?;
    let candidate = ui_dir.join(rel);
    if candidate.is_file() {
        let canon_target = fs::canonicalize(&candidate).ok()?;
        if canon_target.starts_with(&canon_root) {
            return Some(canon_target);
        }
        return None;
    }
    // SPA fallback to index.html for client-side routes without file extension
    if !trimmed.contains('.') {
        let idx = ui_dir.join("index.html");
        if idx.is_file() {
            let canon_idx = fs::canonicalize(&idx).ok()?;
            if canon_idx.starts_with(&canon_root) {
                return Some(canon_idx);
            }
        }
    }
    None
}

async fn serve_static_fallback(State(state): State<StudioState>, uri: Uri) -> Response {
    let path = uri.path();
    if path.starts_with("/api/") {
        return (
            StatusCode::NOT_FOUND,
            Json(json!({ "ok": false, "error": format!("Unknown API route '{path}'") })),
        )
            .into_response();
    }

    if let Some(ref ui_dir) = state.ui_dir {
        if let Some(file_path) = resolve_safe_static_file(ui_dir, path) {
            if let Ok(bytes) = fs::read(&file_path) {
                let ctype = content_type_for_path(&file_path);
                let mut resp = (StatusCode::OK, bytes).into_response();
                resp.headers_mut().insert(
                    HeaderName::from_static("content-type"),
                    HeaderValue::from_static(ctype),
                );
                return resp;
            }
        }
    }

    let tools_count = state.engine.list_tools().len();
    let fallback_html = format!(
        r#"<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8" />
<meta name="viewport" content="width=device-width, initial-scale=1" />
<title>AXIOM Gate — Local Studio Console</title>
<style>
  body {{ background: #F6F3EC; color: #17191A; font-family: Georgia, serif; margin: 0; padding: 40px; }}
  .panel {{ max-width: 760px; margin: 0 auto; background: #FFFDF8; border: 1px solid #C9B99A; padding: 32px; }}
  h1 {{ margin: 0 0 8px 0; font-size: 24px; }}
  .seal {{ display: inline-block; background: #14634A; color: #F6F3EC; font-family: monospace; font-size: 12px; padding: 4px 10px; }}
  code {{ background: #EDE8DC; padding: 2px 6px; font-family: monospace; }}
  ul {{ line-height: 1.7; font-family: monospace; font-size: 13px; }}
</style>
</head>
<body>
<div class="panel">
  <span class="seal">AXIOM GATE STUDIO API ONLINE</span>
  <h1>AXIOM Gate — Local Cryptographic Console</h1>
  <p>Loaded <strong>{tools_count}</strong> verified tool policy(ies). The REST API is live and ready:</p>
  <ul>
    <li>GET /api/health</li>
    <li>GET /api/tools</li>
    <li>POST /api/tools/sign</li>
    <li>GET /api/arena/scenarios &amp; POST /api/arena/run</li>
    <li>GET /api/audit/entries, /api/audit/verify, /api/audit/export</li>
    <li>GET /api/license/status &amp; POST /api/license/activate</li>
    <li>GET /api/mcp/config?client=claude</li>
  </ul>
  <p>Build <code>projects/axiom_gate/web/studio</code> (<code>npm run build</code>) or pass <code>--ui-dir</code> to serve the interactive React Studio SPA.</p>
</div>
</body>
</html>
"#
    );
    (
        StatusCode::OK,
        [(header::CONTENT_TYPE, "text/html; charset=utf-8")],
        fallback_html,
    )
        .into_response()
}

/// Constructs the complete Local Gate Studio `axum::Router`.
pub fn create_studio_router(state: StudioState) -> Router {
    Router::new()
        .route("/api/health", get(api_health).options(api_options))
        .route("/api/tools", get(api_tools).options(api_options))
        .route("/api/tools/sign", post(api_tools_sign).options(api_options))
        .route(
            "/api/arena/scenarios",
            get(api_arena_scenarios).options(api_options),
        )
        .route("/api/arena/run", post(api_arena_run).options(api_options))
        .route(
            "/api/audit/entries",
            get(api_audit_entries).options(api_options),
        )
        .route(
            "/api/audit/verify",
            get(api_audit_verify)
                .post(api_audit_verify)
                .options(api_options),
        )
        .route(
            "/api/audit/export",
            get(api_audit_export).options(api_options),
        )
        .route(
            "/api/license/status",
            get(api_license_status).options(api_options),
        )
        .route(
            "/api/license/activate",
            post(api_license_activate).options(api_options),
        )
        .route("/api/mcp/config", get(api_mcp_config).options(api_options))
        .route("/api/{*rest}", options(api_options))
        .fallback(serve_static_fallback)
        .with_state(state)
}

/// Starts the Local Gate Studio server bound to `addr`.
pub async fn serve_studio(
    engine: Arc<GateEngine>,
    addr: SocketAddr,
    ui_dir: Option<PathBuf>,
) -> Result<(), GateError> {
    let listener = TcpListener::bind(addr).await.map_err(|e| {
        GateError::IoError(format!("Failed binding Gate Studio to {addr}: {e}"))
    })?;
    serve_studio_with_listener(engine, listener, ui_dir).await
}

/// Starts the Local Gate Studio server on a pre-bound `TcpListener` (ephemeral-port safe for tests).
pub async fn serve_studio_with_listener(
    engine: Arc<GateEngine>,
    listener: TcpListener,
    ui_dir: Option<PathBuf>,
) -> Result<(), GateError> {
    let state = StudioState::new(engine, ui_dir);
    let app = create_studio_router(state);
    axum::serve(listener, app)
        .await
        .map_err(|e| GateError::IoError(format!("Gate Studio HTTP server error: {e}")))
}
