#![forbid(unsafe_code)]

//! Local AXIOM Gate Studio Web Console Server (`127.0.0.1:8790`).
//!
//! Enforces per-session CSPRNG token authentication (`X-Axiom-Studio-Token` or
//! `Authorization: Bearer`), exact-port `Host` and `Origin` CSRF/DNS-rebinding defenses,
//! strict `Content-Type: application/json` on mutating POSTs, strict CSP/XFO/nosniff headers,
//! workspace-jailed opt-in `--enable-signing`, and startup-pinned license verification (`AG-08`).

use std::fs;
use std::net::SocketAddr;
use std::path::{Component, Path, PathBuf};
use std::sync::Arc;

use axum::extract::{DefaultBodyLimit, Query, State};
use axum::http::{header, HeaderMap, HeaderName, HeaderValue, StatusCode, Uri};
use axum::response::{IntoResponse, Response};
use axum::routing::{get, options, post};
use axum::{Json, Router};
use serde::Deserialize;
use serde_json::{json, Value};
use tokio::net::TcpListener;

use crate::crypto::{constant_time_token_eq, generate_csprng_hex_token};
use crate::engine::{
    arena_scenario_catalog, run_arena_scenarios, sign_tool_bundle, GateEngine,
};
use crate::error::GateError;
use crate::ledger::{
    export_compliance_html, export_compliance_json, read_audit_entries, verify_audit_ledger,
    GENESIS_PREV_HASH,
};
use crate::linker::find_workspace_root;
use crate::mcp::{
    generate_mcp_client_config_with_pubkeys, is_allowed_loopback_host, is_allowed_loopback_origin,
    is_json_content_type,
};
use crate::policy::GatePolicyDraft;

/// Custom HTTP request header carrying the per-session Studio CSPRNG token.
pub const STUDIO_TOKEN_HEADER: &str = "X-Axiom-Studio-Token";

/// Maximum request body size accepted by Local Gate Studio (`1 MiB`).
pub const MAX_STUDIO_BODY_BYTES: usize = 1024 * 1024;

const STUDIO_HTML_CSP: &str = "default-src 'self'; script-src 'self'; style-src 'self' 'unsafe-inline'; img-src 'self' data:; font-src 'self' data:; connect-src 'self'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'";
const STUDIO_API_CSP: &str = "default-src 'none'; frame-ancestors 'none'";
const STUDIO_EXPORT_HTML_CSP: &str =
    "default-src 'none'; style-src 'unsafe-inline'; frame-ancestors 'none'; base-uri 'none'; form-action 'none'";

/// Startup security configuration for Local Gate Studio (`AG-08`).
#[derive(Debug, Clone, Default)]
pub struct StudioConfig {
    pub ui_dir: Option<PathBuf>,
    /// Optional explicit session token (overrides `AXIOM_GATE_STUDIO_TOKEN` and CSPRNG generation).
    pub auth_token: Option<String>,
    /// Enables `POST /api/tools/sign` (`false` by default; requires explicit `--enable-signing`).
    pub enable_signing: bool,
    /// Allows binding a non-loopback `--host` ONLY when paired with an explicit token (`false` by default).
    pub allow_remote_with_token: bool,
    /// Bound port used for exact-port `Host` / `Origin` enforcement.
    pub bound_port: Option<u16>,
}

/// Shared state for the Local Gate Studio `axum` server.
#[derive(Clone)]
pub struct StudioState {
    pub engine: Arc<GateEngine>,
    pub ui_dir: Option<PathBuf>,
    pub axiom_bin: PathBuf,
    pub auth_token: String,
    pub enable_signing: bool,
    pub bound_port: Option<u16>,
    pub allow_remote: bool,
}

impl StudioState {
    /// Creates a `StudioState` with a fresh CSPRNG session token (or `AXIOM_GATE_STUDIO_TOKEN`),
    /// signing disabled by default, and auto-discovered SPA `dist` directory when `ui_dir` is `None`.
    pub fn new(engine: Arc<GateEngine>, ui_dir: Option<PathBuf>) -> Self {
        Self::with_config(
            engine,
            StudioConfig {
                ui_dir,
                ..Default::default()
            },
        )
        .expect("Failed generating CSPRNG Studio session token")
    }

    /// Creates a `StudioState` from explicit `StudioConfig`.
    pub fn with_config(engine: Arc<GateEngine>, config: StudioConfig) -> Result<Self, GateError> {
        let resolved_ui = config.ui_dir.or_else(|| {
            let ws = find_workspace_root(engine.policy_dir());
            let cand = ws
                .join("projects")
                .join("axiom_gate")
                .join("web")
                .join("studio")
                .join("dist");
            cand.is_dir().then_some(cand)
        });
        let axiom_bin = std::env::current_exe().unwrap_or_else(|_| PathBuf::from("axiom-gate"));

        let explicit_tok = config
            .auth_token
            .as_deref()
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .map(str::to_string);
        let env_tok = std::env::var("AXIOM_GATE_STUDIO_TOKEN")
            .ok()
            .map(|s| s.trim().to_string())
            .filter(|s| !s.is_empty());
        let auth_token = match explicit_tok.or(env_tok) {
            Some(tok) => tok,
            None => generate_csprng_hex_token()?,
        };

        Ok(Self {
            engine,
            ui_dir: resolved_ui,
            axiom_bin,
            auth_token,
            enable_signing: config.enable_signing,
            bound_port: config.bound_port,
            allow_remote: config.allow_remote_with_token,
        })
    }
}

fn attach_security_headers(mut resp: Response, csp: &'static str) -> Response {
    let h = resp.headers_mut();
    h.insert(
        HeaderName::from_static("content-security-policy"),
        HeaderValue::from_static(csp),
    );
    h.insert(header::X_FRAME_OPTIONS, HeaderValue::from_static("DENY"));
    h.insert(
        header::X_CONTENT_TYPE_OPTIONS,
        HeaderValue::from_static("nosniff"),
    );
    h.insert(
        header::REFERRER_POLICY,
        HeaderValue::from_static("no-referrer"),
    );
    resp
}

fn attach_same_port_cors(state: &StudioState, req_headers: &HeaderMap, mut resp: Response) -> Response {
    if !state.allow_remote {
        if let Some(origin) = req_headers
            .get(header::ORIGIN)
            .and_then(|v| v.to_str().ok())
        {
            if is_allowed_loopback_origin(origin, state.bound_port) {
                if let Ok(hv) = HeaderValue::from_str(origin) {
                    let h = resp.headers_mut();
                    h.insert(header::ACCESS_CONTROL_ALLOW_ORIGIN, hv);
                    h.insert(
                        header::ACCESS_CONTROL_ALLOW_METHODS,
                        HeaderValue::from_static("GET, POST, OPTIONS"),
                    );
                    h.insert(
                        header::ACCESS_CONTROL_ALLOW_HEADERS,
                        HeaderValue::from_static(
                            "Content-Type, Authorization, X-Axiom-Studio-Token",
                        ),
                    );
                    h.insert(header::VARY, HeaderValue::from_static("Origin"));
                }
            }
        }
    }
    resp
}

fn studio_api_response(state: &StudioState, req_headers: &HeaderMap, resp: Response) -> Response {
    let with_sec = attach_security_headers(resp, STUDIO_API_CSP);
    attach_same_port_cors(state, req_headers, with_sec)
}

fn check_studio_host_and_origin(
    state: &StudioState,
    headers: &HeaderMap,
) -> Result<(), Box<Response>> {
    if !state.allow_remote {
        let host = headers
            .get(header::HOST)
            .and_then(|v| v.to_str().ok())
            .unwrap_or("");
        if !is_allowed_loopback_host(host, state.bound_port) {
            return Err(Box::new(studio_api_response(
                state,
                headers,
                (
                    StatusCode::FORBIDDEN,
                    Json(json!({
                        "ok": false,
                        "error_code": "E0730_GATE_POLICY_INVALID",
                        "error": "Forbidden: invalid Host header (DNS rebinding protection)"
                    })),
                )
                    .into_response(),
            )));
        }
    }
    if let Some(origin) = headers.get(header::ORIGIN) {
        let origin_str = origin.to_str().unwrap_or("");
        let ok = !state.allow_remote && is_allowed_loopback_origin(origin_str, state.bound_port);
        if !ok {
            return Err(Box::new(studio_api_response(
                state,
                headers,
                (
                    StatusCode::FORBIDDEN,
                    Json(json!({
                        "ok": false,
                        "error_code": "E0730_GATE_POLICY_INVALID",
                        "error": "Forbidden: cross-origin Origin header rejected"
                    })),
                )
                    .into_response(),
            )));
        }
    }
    Ok(())
}

fn extract_provided_studio_token(headers: &HeaderMap) -> Option<&str> {
    if let Some(tok) = headers
        .get(STUDIO_TOKEN_HEADER)
        .and_then(|v| v.to_str().ok())
        .map(str::trim)
        .filter(|s| !s.is_empty())
    {
        return Some(tok);
    }
    headers
        .get(header::AUTHORIZATION)
        .and_then(|v| v.to_str().ok())
        .and_then(|v| v.strip_prefix("Bearer "))
        .map(str::trim)
        .filter(|s| !s.is_empty())
}

fn authorize_studio_request(
    state: &StudioState,
    headers: &HeaderMap,
    require_json_content_type: bool,
) -> Result<(), Box<Response>> {
    check_studio_host_and_origin(state, headers)?;

    if require_json_content_type && !is_json_content_type(headers) {
        return Err(Box::new(studio_api_response(
            state,
            headers,
            (
                StatusCode::UNSUPPORTED_MEDIA_TYPE,
                Json(json!({
                    "ok": false,
                    "error_code": "E0732_GATE_SCHEMA_INVALID",
                    "error": "Unsupported Media Type: Content-Type must be application/json"
                })),
            )
                .into_response(),
        )));
    }

    let provided = extract_provided_studio_token(headers).unwrap_or("");
    if provided.is_empty() || !constant_time_token_eq(provided, &state.auth_token) {
        return Err(Box::new(studio_api_response(
            state,
            headers,
            (
                StatusCode::UNAUTHORIZED,
                Json(json!({
                    "ok": false,
                    "error_code": "E0730_GATE_POLICY_INVALID",
                    "error": "Unauthorized: missing or invalid X-Axiom-Studio-Token / Bearer token"
                })),
            )
                .into_response(),
        )));
    }
    Ok(())
}

async fn api_options(State(state): State<StudioState>, headers: HeaderMap) -> Response {
    studio_api_response(&state, &headers, StatusCode::NO_CONTENT.into_response())
}

async fn api_health(State(state): State<StudioState>, headers: HeaderMap) -> Response {
    if let Err(rej) = authorize_studio_request(&state, &headers, false) {
        return *rej;
    }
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
        "signing_enabled": state.enable_signing,
        "ledger_path": state.engine.ledger_path().map(|p| p.display().to_string()),
        "license_active": lic.active,
        "license_tier": lic.payload.as_ref().map(|p| p.tier.clone()),
        "ui_dir": state.ui_dir.as_ref().map(|p| p.display().to_string())
    }));
    studio_api_response(&state, &headers, (StatusCode::OK, body).into_response())
}

async fn api_tools(State(state): State<StudioState>, headers: HeaderMap) -> Response {
    if let Err(rej) = authorize_studio_request(&state, &headers, false) {
        return *rej;
    }
    let tools = state.engine.list_tools();
    let body = Json(json!({
        "ok": true,
        "policy_dir": state.engine.policy_dir().display().to_string(),
        "count": tools.len(),
        "tools": tools
    }));
    studio_api_response(&state, &headers, (StatusCode::OK, body).into_response())
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct SignToolApiRequest {
    tool_path: String,
    #[serde(default)]
    policy_draft: GatePolicyDraft,
}

fn resolve_jailed_studio_tool_path(
    engine: &GateEngine,
    raw_tool_path: &str,
) -> Result<PathBuf, GateError> {
    let trimmed = raw_tool_path.trim();
    if trimmed.is_empty() || trimmed.contains('\0') {
        return Err(GateError::PolicyInvalid(
            "tool_path cannot be empty or contain NUL bytes".into(),
        ));
    }

    let ws = find_workspace_root(engine.policy_dir());
    let mut allowed_roots = Vec::new();
    for cand_root in [
        ws.join("projects").join("axiom_gate").join("tools"),
        engine.policy_dir().join("..").join("tools"),
        engine.policy_dir().join("tools"),
    ] {
        if cand_root.is_dir() {
            if let Ok(canon) = fs::canonicalize(&cand_root) {
                if !allowed_roots.contains(&canon) {
                    allowed_roots.push(canon);
                }
            }
        }
    }
    if allowed_roots.is_empty() {
        return Err(GateError::PolicyInvalid(
            "No valid workspace tools root directory exists for Studio signing".into(),
        ));
    }

    let raw_path = Path::new(trimmed);
    let candidate = if raw_path.is_absolute() {
        raw_path.to_path_buf()
    } else {
        let ws_cand = ws.join(raw_path);
        if ws_cand.is_file() {
            ws_cand
        } else {
            let pol_cand = engine.policy_dir().join(raw_path);
            if pol_cand.is_file() {
                pol_cand
            } else {
                allowed_roots[0].join(raw_path)
            }
        }
    };

    let canon_target = fs::canonicalize(&candidate).map_err(|e| {
        GateError::PolicyInvalid(format!(
            "Tool source '{}' could not be resolved inside tools root: {e}",
            trimmed
        ))
    })?;
    if !canon_target.is_file() {
        return Err(GateError::PolicyInvalid(format!(
            "Tool source '{}' is not a regular file",
            trimmed
        )));
    }
    if !canon_target
        .extension()
        .and_then(|e| e.to_str())
        .is_some_and(|e| e.eq_ignore_ascii_case("axiom"))
    {
        return Err(GateError::PolicyInvalid(format!(
            "Tool source '{}' must have .axiom extension",
            trimmed
        )));
    }
    if !allowed_roots.iter().any(|root| canon_target.starts_with(root)) {
        return Err(GateError::PolicyInvalid(format!(
            "Tool source '{}' escapes the allowed workspace tools root jail",
            trimmed
        )));
    }
    Ok(canon_target)
}

async fn api_tools_sign(
    State(state): State<StudioState>,
    headers: HeaderMap,
    body: String,
) -> Response {
    if let Err(rej) = authorize_studio_request(&state, &headers, true) {
        return *rej;
    }
    if !state.enable_signing {
        return studio_api_response(
            &state,
            &headers,
            (
                StatusCode::FORBIDDEN,
                Json(json!({
                    "ok": false,
                    "error_code": "E0730_GATE_POLICY_INVALID",
                    "error": "Live policy signing is disabled by default; restart Studio with --enable-signing to allow POST /api/tools/sign"
                })),
            )
                .into_response(),
        );
    }

    let req: SignToolApiRequest = match serde_json::from_str(&body) {
        Ok(r) => r,
        Err(e) => {
            return studio_api_response(
                &state,
                &headers,
                (
                    StatusCode::BAD_REQUEST,
                    Json(json!({
                        "ok": false,
                        "error_code": "E0732_GATE_SCHEMA_INVALID",
                        "error": format!("Invalid sign request JSON (note: key_path and out_dir overrides are forbidden): {e}")
                    })),
                )
                    .into_response(),
            );
        }
    };

    let engine = Arc::clone(&state.engine);
    let result = tokio::task::spawn_blocking(move || -> Result<Value, GateError> {
        let tool_path = resolve_jailed_studio_tool_path(&engine, &req.tool_path)?;
        let keypair = engine.signing_keypair().clone();
        let out_dir = engine.policy_dir().to_path_buf();

        let signed = sign_tool_bundle(
            &tool_path,
            req.policy_draft,
            &keypair,
            &out_dir,
            engine.project_roots(),
        )?;
        // AG-08: NEVER auto-call `engine.trust_public_key`; reload vault strictly under existing keyring/isolation checks
        engine.reload_policies()?;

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
    studio_api_response(&state, &headers, resp)
}

async fn api_arena_scenarios(State(state): State<StudioState>, headers: HeaderMap) -> Response {
    if let Err(rej) = authorize_studio_request(&state, &headers, false) {
        return *rej;
    }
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
    studio_api_response(&state, &headers, resp)
}

#[derive(Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
struct ArenaRunRequest {
    #[serde(default)]
    scenario_id: Option<String>,
}

async fn api_arena_run(
    State(state): State<StudioState>,
    headers: HeaderMap,
    body: String,
) -> Response {
    if let Err(rej) = authorize_studio_request(&state, &headers, true) {
        return *rej;
    }
    let req: ArenaRunRequest = if body.trim().is_empty() {
        ArenaRunRequest::default()
    } else {
        match serde_json::from_str(&body) {
            Ok(r) => r,
            Err(e) => {
                return studio_api_response(
                    &state,
                    &headers,
                    (
                        StatusCode::BAD_REQUEST,
                        Json(json!({
                            "ok": false,
                            "error_code": "E0732_GATE_SCHEMA_INVALID",
                            "error": format!("Invalid arena request JSON: {e}")
                        })),
                    )
                        .into_response(),
                );
            }
        }
    };

    let scenario_id = req
        .scenario_id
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
    studio_api_response(&state, &headers, resp)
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
    if let Err(rej) = authorize_studio_request(&state, &headers, false) {
        return *rej;
    }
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
    studio_api_response(&state, &headers, resp)
}

async fn api_audit_verify_get(State(state): State<StudioState>, headers: HeaderMap) -> Response {
    if let Err(rej) = authorize_studio_request(&state, &headers, false) {
        return *rej;
    }
    api_audit_verify_inner(&state, &headers)
}

async fn api_audit_verify_post(State(state): State<StudioState>, headers: HeaderMap) -> Response {
    if let Err(rej) = authorize_studio_request(&state, &headers, true) {
        return *rej;
    }
    api_audit_verify_inner(&state, &headers)
}

fn api_audit_verify_inner(state: &StudioState, headers: &HeaderMap) -> Response {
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
                    "valid": false,
                    "ledger_path": "",
                    "total_entries": 0,
                    "verified_entries": 0,
                    "allowed_count": 0,
                    "blocked_count": 0,
                    "head_hash": GENESIS_PREV_HASH,
                    "failure_code": "LEDGER_NOT_FOUND",
                    "failure_reason": "No persistent audit ledger configured"
                }
            })),
        )
            .into_response(),
    };
    studio_api_response(state, headers, resp)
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
    if let Err(rej) = authorize_studio_request(&state, &headers, false) {
        return *rej;
    }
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
                    return studio_api_response(
                        &state,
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
                valid: false,
                ledger_path: String::new(),
                total_entries: 0,
                verified_entries: 0,
                allowed_count: 0,
                blocked_count: 0,
                head_hash: GENESIS_PREV_HASH.to_string(),
                first_invalid_seq: None,
                failure_code: Some("LEDGER_NOT_FOUND".into()),
                failure_reason: Some("No persistent audit ledger configured".into()),
            },
            Vec::new(),
        ),
    };

    if fmt == "json" {
        let resp = match export_compliance_json(&report, &entries) {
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
        };
        studio_api_response(&state, &headers, resp)
    } else {
        let html = export_compliance_html(&report, &entries);
        let resp = (
            StatusCode::OK,
            [(header::CONTENT_TYPE, "text/html; charset=utf-8")],
            html,
        )
            .into_response();
        attach_same_port_cors(
            &state,
            &headers,
            attach_security_headers(resp, STUDIO_EXPORT_HTML_CSP),
        )
    }
}

async fn api_license_status(State(state): State<StudioState>, headers: HeaderMap) -> Response {
    if let Err(rej) = authorize_studio_request(&state, &headers, false) {
        return *rej;
    }
    let status = state.engine.license_status();
    studio_api_response(
        &state,
        &headers,
        (StatusCode::OK, Json(json!({ "ok": true, "license": status }))).into_response(),
    )
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct ActivateLicenseRequest {
    token: String,
}

async fn api_license_activate(
    State(state): State<StudioState>,
    headers: HeaderMap,
    body: String,
) -> Response {
    if let Err(rej) = authorize_studio_request(&state, &headers, true) {
        return *rej;
    }
    let req: ActivateLicenseRequest = match serde_json::from_str(&body) {
        Ok(r) => r,
        Err(e) => {
            return studio_api_response(
                &state,
                &headers,
                (
                    StatusCode::BAD_REQUEST,
                    Json(json!({
                        "ok": false,
                        "error_code": "E0732_GATE_SCHEMA_INVALID",
                        "error": format!("Invalid license activation JSON (caller pubkey overrides are forbidden): {e}")
                    })),
                )
                    .into_response(),
            );
        }
    };

    // AG-08: Always verify against startup/compiled license_pubkey (never caller-supplied!)
    let resp = match state.engine.activate_license(&req.token, None) {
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
    studio_api_response(&state, &headers, resp)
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
    if let Err(rej) = authorize_studio_request(&state, &headers, false) {
        return *rej;
    }
    let client = query.client.as_deref().unwrap_or("claude");
    let pubkeys = state.engine.trusted_pubkeys();
    let resp = match generate_mcp_client_config_with_pubkeys(
        client,
        &state.axiom_bin,
        state.engine.policy_dir(),
        state.engine.ledger_path(),
        &pubkeys,
    ) {
        Ok(cfg) => (StatusCode::OK, Json(json!({ "ok": true, "mcp": cfg }))).into_response(),
        Err(e) => (
            StatusCode::BAD_REQUEST,
            Json(json!({ "ok": false, "error": e.to_string() })),
        )
            .into_response(),
    };
    studio_api_response(&state, &headers, resp)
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

fn escape_html_attr(raw: &str) -> String {
    let mut out = String::with_capacity(raw.len());
    for ch in raw.chars() {
        match ch {
            '&' => out.push_str("&amp;"),
            '"' => out.push_str("&quot;"),
            '\'' => out.push_str("&#x27;"),
            '<' => out.push_str("&lt;"),
            '>' => out.push_str("&gt;"),
            other => out.push(other),
        }
    }
    out
}

fn inject_studio_token_meta(html: &str, token: &str) -> String {
    let safe_token = escape_html_attr(token);
    let meta_tag = format!(r#"<meta name="axiom-studio-token" content="{safe_token}" />"#);
    if let Some(pos) = html.find("</head>") {
        let mut out = String::with_capacity(html.len() + meta_tag.len() + 2);
        out.push_str(&html[..pos]);
        out.push_str(&meta_tag);
        out.push('\n');
        out.push_str(&html[pos..]);
        out
    } else if let Some(pos) = html.find("<head>") {
        let insert_at = pos + "<head>".len();
        let mut out = String::with_capacity(html.len() + meta_tag.len() + 2);
        out.push_str(&html[..insert_at]);
        out.push('\n');
        out.push_str(&meta_tag);
        out.push_str(&html[insert_at..]);
        out
    } else {
        format!("{meta_tag}\n{html}")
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

async fn serve_static_fallback(
    State(state): State<StudioState>,
    headers: HeaderMap,
    uri: Uri,
) -> Response {
    if let Err(rej) = check_studio_host_and_origin(&state, &headers) {
        return *rej;
    }

    let path = uri.path();
    if path.starts_with("/api/") {
        return studio_api_response(
            &state,
            &headers,
            (
                StatusCode::NOT_FOUND,
                Json(json!({ "ok": false, "error": format!("Unknown API route '{path}'") })),
            )
                .into_response(),
        );
    }

    if let Some(ref ui_dir) = state.ui_dir {
        if let Some(file_path) = resolve_safe_static_file(ui_dir, path) {
            if let Ok(bytes) = fs::read(&file_path) {
                let ctype = content_type_for_path(&file_path);
                let is_index_html = file_path
                    .file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.eq_ignore_ascii_case("index.html"));
                let body_bytes = if is_index_html {
                    if let Ok(html_str) = String::from_utf8(bytes.clone()) {
                        inject_studio_token_meta(&html_str, &state.auth_token).into_bytes()
                    } else {
                        bytes
                    }
                } else {
                    bytes
                };
                let mut resp = (StatusCode::OK, body_bytes).into_response();
                resp.headers_mut().insert(
                    HeaderName::from_static("content-type"),
                    HeaderValue::from_static(ctype),
                );
                if is_index_html {
                    resp.headers_mut()
                        .insert(header::CACHE_CONTROL, HeaderValue::from_static("no-store"));
                }
                return attach_security_headers(resp, STUDIO_HTML_CSP);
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
<meta name="axiom-studio-token" content="{token}" />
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
  <p>Loaded <strong>{tools_count}</strong> verified tool policy(ies). Authenticate API calls via <code>X-Axiom-Studio-Token</code> or <code>Authorization: Bearer</code>:</p>
  <ul>
    <li>GET /api/health</li>
    <li>GET /api/tools</li>
    <li>POST /api/tools/sign (requires --enable-signing)</li>
    <li>GET /api/arena/scenarios &amp; POST /api/arena/run</li>
    <li>GET /api/audit/entries, /api/audit/verify, /api/audit/export</li>
    <li>GET /api/license/status &amp; POST /api/license/activate</li>
    <li>GET /api/mcp/config?client=claude</li>
  </ul>
  <p>Build <code>projects/axiom_gate/web/studio</code> (<code>npm run build</code>) or pass <code>--ui-dir</code> to serve the interactive React Studio SPA.</p>
</div>
</body>
</html>
"#,
        token = escape_html_attr(&state.auth_token),
        tools_count = tools_count
    );
    let mut resp = (
        StatusCode::OK,
        [(header::CONTENT_TYPE, "text/html; charset=utf-8")],
        fallback_html,
    )
        .into_response();
    resp.headers_mut()
        .insert(header::CACHE_CONTROL, HeaderValue::from_static("no-store"));
    attach_security_headers(resp, STUDIO_HTML_CSP)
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
            get(api_audit_verify_get)
                .post(api_audit_verify_post)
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
        .layer(DefaultBodyLimit::max(MAX_STUDIO_BODY_BYTES))
        .with_state(state)
}

fn validate_studio_bind_config(
    addr: SocketAddr,
    mut config: StudioConfig,
) -> Result<StudioConfig, GateError> {
    let explicit_tok = config
        .auth_token
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .or_else(|| {
            std::env::var("AXIOM_GATE_STUDIO_TOKEN")
                .ok()
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
        });

    if !addr.ip().is_loopback() {
        if !config.allow_remote_with_token {
            return Err(GateError::PolicyInvalid(format!(
                "Refusing to bind Local Gate Studio to non-loopback address {addr}; pass --allow-remote-with-token with an explicit --studio-token / AXIOM_GATE_STUDIO_TOKEN"
            )));
        }
        let Some(tok) = explicit_tok else {
            return Err(GateError::PolicyInvalid(format!(
                "Non-loopback Gate Studio bind ({addr}) requires an explicit --studio-token or AXIOM_GATE_STUDIO_TOKEN"
            )));
        };
        if tok.len() < 32 {
            return Err(GateError::PolicyInvalid(
                "Remote Studio auth token must be at least 32 characters".into(),
            ));
        }
        config.auth_token = Some(tok);
    } else {
        config.allow_remote_with_token = false;
        config.auth_token = Some(match explicit_tok {
            Some(tok) => tok,
            None => generate_csprng_hex_token()?,
        });
    }
    config.bound_port = Some(addr.port());
    Ok(config)
}

/// Starts the Local Gate Studio server bound to `addr` with explicit `StudioConfig`.
pub async fn serve_studio_with_config(
    engine: Arc<GateEngine>,
    addr: SocketAddr,
    config: StudioConfig,
) -> Result<(), GateError> {
    let validated = validate_studio_bind_config(addr, config)?;
    let listener = TcpListener::bind(addr).await.map_err(|e| {
        GateError::IoError(format!("Failed binding Gate Studio to {addr}: {e}"))
    })?;
    serve_studio_with_listener_and_config(engine, listener, validated).await
}

/// Starts the Local Gate Studio server bound to `addr` (with per-session CSPRNG token & default signing off).
pub async fn serve_studio(
    engine: Arc<GateEngine>,
    addr: SocketAddr,
    ui_dir: Option<PathBuf>,
) -> Result<(), GateError> {
    serve_studio_with_config(
        engine,
        addr,
        StudioConfig {
            ui_dir,
            ..Default::default()
        },
    )
    .await
}

/// Starts the Local Gate Studio server on a pre-bound `TcpListener` with explicit `StudioConfig`.
pub async fn serve_studio_with_listener_and_config(
    engine: Arc<GateEngine>,
    listener: TcpListener,
    config: StudioConfig,
) -> Result<(), GateError> {
    let addr = listener.local_addr().map_err(|e| {
        GateError::IoError(format!("Failed reading Gate Studio listener address: {e}"))
    })?;
    let validated = validate_studio_bind_config(addr, config)?;
    let state = StudioState::with_config(engine, validated)?;
    eprintln!(
        "[axiom-gate studio] Local Gate Studio running at http://{addr}/?token={}",
        state.auth_token
    );
    let app = create_studio_router(state);
    axum::serve(listener, app)
        .await
        .map_err(|e| GateError::IoError(format!("Gate Studio HTTP server error: {e}")))
}

/// Starts the Local Gate Studio server on a pre-bound `TcpListener` (ephemeral-port safe for tests).
pub async fn serve_studio_with_listener(
    engine: Arc<GateEngine>,
    listener: TcpListener,
    ui_dir: Option<PathBuf>,
) -> Result<(), GateError> {
    serve_studio_with_listener_and_config(
        engine,
        listener,
        StudioConfig {
            ui_dir,
            ..Default::default()
        },
    )
    .await
}
