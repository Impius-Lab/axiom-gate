#![forbid(unsafe_code)]

//! Standard Model Context Protocol (MCP) JSON-RPC 2.0 Server (`stdio` & Streamable HTTP/SSE).

use std::io::{self, BufRead, Write};
use std::net::SocketAddr;
use std::path::{Path, PathBuf};
use std::sync::Arc;

use axum::extract::{DefaultBodyLimit, State};
use axum::http::{header, HeaderMap, HeaderValue, StatusCode};
use axum::response::{IntoResponse, Response};
use axum::routing::{get, post};
use axum::{Json, Router};
use serde_json::{json, Value};
use tokio::net::TcpListener;
use tokio::sync::Semaphore;

use crate::crypto::{constant_time_token_eq, generate_csprng_hex_token};
use crate::engine::GateEngine;
use crate::error::GateError;
use crate::ledger::{verify_audit_ledger, GENESIS_PREV_HASH};

/// Normative MCP protocol version advertised during `initialize`.
pub const MCP_PROTOCOL_VERSION: &str = "2024-11-05";

/// Hard upper bound on a single MCP stdio JSON-RPC line (`4 MiB`).
pub const MAX_MCP_STDIO_LINE_BYTES: usize = 4 * 1024 * 1024;

/// Hard upper bound on a single MCP HTTP POST request body (`1 MiB`).
pub const MAX_MCP_HTTP_BODY_BYTES: usize = 1024 * 1024;

/// Maximum concurrent blocking tool executions on the Streamable HTTP MCP transport.
pub const MAX_MCP_HTTP_CONCURRENCY: usize = 16;

/// Configuration for the hardened Streamable HTTP MCP transport (`AG-07`, `AG-34`).
#[derive(Debug, Clone, Default)]
pub struct McpHttpConfig {
    /// Required Bearer token (`None` only permitted when `allow_insecure_no_auth == true` on loopback).
    pub bearer_token: Option<String>,
    /// Explicit loopback-only opt-in to disable Bearer auth (`false` by default).
    pub allow_insecure_no_auth: bool,
    /// Bound port used for exact-port `Host` & `Origin` CSRF/DNS-rebinding validation.
    pub bound_port: Option<u16>,
    /// True when explicitly bound to a non-loopback interface (requires non-empty `bearer_token`).
    pub allow_remote: bool,
}

/// Processes a single JSON-RPC 2.0 MCP message string against `engine`.
/// Returns `None` for notifications (messages without an `"id"` field) which must not emit responses.
pub fn handle_mcp_json_line(
    engine: &GateEngine,
    raw_line: &str,
    caller_id: &str,
) -> Option<Value> {
    let trimmed = raw_line.trim();
    if trimmed.is_empty() {
        return None;
    }

    let req: Value = match serde_json::from_str(trimmed) {
        Ok(v) => v,
        Err(e) => {
            return Some(json!({
                "jsonrpc": "2.0",
                "id": Value::Null,
                "error": {
                    "code": -32700,
                    "message": format!("Parse error: {e}")
                }
            }));
        }
    };

    handle_mcp_request(engine, &req, caller_id)
}

/// Processes a parsed JSON-RPC 2.0 MCP request value against `engine`.
pub fn handle_mcp_request(
    engine: &GateEngine,
    req: &Value,
    caller_id: &str,
) -> Option<Value> {
    let obj = match req.as_object() {
        Some(o) => o,
        None => {
            return Some(json!({
                "jsonrpc": "2.0",
                "id": Value::Null,
                "error": { "code": -32600, "message": "Invalid Request: expected JSON object" }
            }));
        }
    };

    let has_id = obj.contains_key("id");
    let id = obj.get("id").cloned();

    // Enforce strict JSON-RPC 2.0 envelope version
    if obj.get("jsonrpc").and_then(Value::as_str) != Some("2.0") {
        return Some(json!({
            "jsonrpc": "2.0",
            "id": id.unwrap_or(Value::Null),
            "error": { "code": -32600, "message": "Invalid Request: jsonrpc must be \"2.0\"" }
        }));
    }

    let method = match obj.get("method").and_then(Value::as_str) {
        Some(m) if !m.trim().is_empty() => m,
        _ => {
            return Some(json!({
                "jsonrpc": "2.0",
                "id": id.unwrap_or(Value::Null),
                "error": { "code": -32600, "message": "Invalid Request: missing method string" }
            }));
        }
    };
    let params = obj.get("params").cloned().unwrap_or_else(|| json!({}));

    // Strict JSON-RPC 2.0 notification handling: messages omitting `"id"` are notifications
    // and MUST NOT produce a response or trigger mutating tool side effects.
    if !has_id {
        return None;
    }
    if method == "notifications/initialized"
        || method == "notifications/cancelled"
        || method.starts_with("notifications/")
    {
        return None;
    }

    let req_id = id.unwrap_or(Value::Null);

    match method {
        "initialize" => Some(json!({
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {
                "protocolVersion": MCP_PROTOCOL_VERSION,
                "capabilities": {
                    "tools": { "listChanged": false },
                    "resources": { "listChanged": false }
                },
                "serverInfo": {
                    "name": "axiom-gate",
                    "version": env!("CARGO_PKG_VERSION")
                }
            }
        })),
        "ping" => Some(json!({
            "jsonrpc": "2.0",
            "id": req_id,
            "result": {}
        })),
        "tools/list" => {
            let tools: Vec<Value> = engine
                .list_tools()
                .into_iter()
                .map(|t| {
                    json!({
                        "name": t.tool_name,
                        "description": t.description,
                        "inputSchema": t.input_schema
                    })
                })
                .collect();
            Some(json!({
                "jsonrpc": "2.0",
                "id": req_id,
                "result": { "tools": tools }
            }))
        }
        "tools/call" => {
            let Some(tool_name) = params.get("name").and_then(Value::as_str) else {
                return Some(json!({
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "error": { "code": -32602, "message": "Invalid params: missing tool 'name'" }
                }));
            };
            let arguments = params
                .get("arguments")
                .cloned()
                .unwrap_or_else(|| json!({}));
            let outcome = engine.call_tool(tool_name, arguments, caller_id);
            let text_payload =
                serde_json::to_string(&outcome).unwrap_or_else(|_| "{}".to_string());
            Some(json!({
                "jsonrpc": "2.0",
                "id": req_id,
                "result": {
                    "content": [
                        {
                            "type": "text",
                            "text": text_payload
                        }
                    ],
                    "isError": !outcome.allowed,
                    "structuredContent": outcome,
                    "_meta": {
                        "verdict": outcome.verdict,
                        "failed_lock": outcome.failed_lock,
                        "diagnostic_code": outcome.diagnostic_code,
                        "audit_receipt": outcome.receipt
                    }
                }
            }))
        }
        "resources/list" => {
            let mut resources: Vec<Value> = engine
                .list_tools()
                .into_iter()
                .map(|t| {
                    json!({
                        "uri": format!("axiom-gate://manifests/{}", t.tool_name),
                        "name": format!("{} Human Trust Manifest", t.tool_name),
                        "mimeType": "application/ld+json",
                        "description": format!("Ed25519-signed Human Trust Manifest for '{}'", t.tool_name)
                    })
                })
                .collect();
            resources.push(json!({
                "uri": "axiom-gate://audit/summary",
                "name": "AXIOM Gate Audit Ledger Summary",
                "mimeType": "application/json",
                "description": "Cryptographic BLAKE3 + Ed25519 verification summary of the active audit ledger"
            }));
            Some(json!({
                "jsonrpc": "2.0",
                "id": req_id,
                "result": { "resources": resources }
            }))
        }
        "resources/read" => {
            let Some(uri) = params.get("uri").and_then(Value::as_str) else {
                return Some(json!({
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "error": { "code": -32602, "message": "Invalid params: missing resource 'uri'" }
                }));
            };

            if let Some(tool_name) = uri.strip_prefix("axiom-gate://manifests/") {
                match engine.read_tool_trust_manifest(tool_name) {
                    Ok(text) => Some(json!({
                        "jsonrpc": "2.0",
                        "id": req_id,
                        "result": {
                            "contents": [{
                                "uri": uri,
                                "mimeType": "application/ld+json",
                                "text": text
                            }]
                        }
                    })),
                    Err(e) => Some(json!({
                        "jsonrpc": "2.0",
                        "id": req_id,
                        "error": { "code": -32002, "message": e.to_string() }
                    })),
                }
            } else if uri == "axiom-gate://audit/summary" {
                let summary_val = match engine.ledger_path() {
                    Some(lp) => match verify_audit_ledger(lp, &[]) {
                        Ok(rep) => serde_json::to_value(&rep).unwrap_or_else(|_| json!({})),
                        Err(e) => json!({ "valid": false, "error": e.to_string() }),
                    },
                    None => json!({
                        "valid": true,
                        "total_entries": 0,
                        "verified_entries": 0,
                        "head_hash": GENESIS_PREV_HASH,
                        "note": "No persistent audit ledger configured"
                    }),
                };
                let text = serde_json::to_string_pretty(&summary_val)
                    .unwrap_or_else(|_| "{}".to_string());
                Some(json!({
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "result": {
                        "contents": [{
                            "uri": uri,
                            "mimeType": "application/json",
                            "text": text
                        }]
                    }
                }))
            } else {
                Some(json!({
                    "jsonrpc": "2.0",
                    "id": req_id,
                    "error": { "code": -32002, "message": format!("Unknown MCP resource URI '{uri}'") }
                }))
            }
        }
        other => Some(json!({
            "jsonrpc": "2.0",
            "id": req_id,
            "error": {
                "code": -32601,
                "message": format!("Method not found: '{other}'")
            }
        })),
    }
}

fn read_bounded_line<R: BufRead>(
    reader: &mut R,
    max_bytes: usize,
) -> Result<Option<String>, GateError> {
    let mut buf = Vec::new();
    loop {
        let available = reader
            .fill_buf()
            .map_err(|e| GateError::IoError(format!("MCP stdio read error: {e}")))?;
        if available.is_empty() {
            if buf.is_empty() {
                return Ok(None);
            }
            break;
        }
        if let Some(nl_pos) = available.iter().position(|&b| b == b'\n') {
            let take = nl_pos + 1;
            if buf.len().saturating_add(take) > max_bytes {
                reader.consume(take);
                return Err(GateError::SchemaInvalid(format!(
                    "MCP stdio line exceeds maximum permitted length ({max_bytes} bytes)"
                )));
            }
            buf.extend_from_slice(&available[..take]);
            reader.consume(take);
            break;
        } else {
            let chunk_len = available.len();
            if buf.len().saturating_add(chunk_len) > max_bytes {
                reader.consume(chunk_len);
                return Err(GateError::SchemaInvalid(format!(
                    "MCP stdio line exceeds maximum permitted length ({max_bytes} bytes)"
                )));
            }
            buf.extend_from_slice(available);
            reader.consume(chunk_len);
        }
    }
    while matches!(buf.last(), Some(b'\n' | b'\r')) {
        buf.pop();
    }
    String::from_utf8(buf)
        .map(Some)
        .map_err(|e| GateError::SchemaInvalid(format!("MCP stdio line is not valid UTF-8: {e}")))
}

/// Runs the bounded (`<= 4 MiB`/line) line-delimited MCP JSON-RPC 2.0 loop over arbitrary
/// `BufRead` / `Write` streams.
pub fn serve_mcp_reader_writer<R: BufRead, W: Write>(
    engine: &GateEngine,
    mut reader: R,
    mut writer: W,
    caller_id: &str,
) -> Result<(), GateError> {
    while let Some(line) = read_bounded_line(&mut reader, MAX_MCP_STDIO_LINE_BYTES)? {
        if let Some(resp) = handle_mcp_json_line(engine, &line, caller_id) {
            let serialized = serde_json::to_string(&resp)
                .map_err(|e| GateError::IoError(format!("MCP JSON serialize error: {e}")))?;
            writeln!(writer, "{serialized}")
                .map_err(|e| GateError::IoError(format!("MCP stdio write error: {e}")))?;
            writer
                .flush()
                .map_err(|e| GateError::IoError(format!("MCP stdio flush error: {e}")))?;
        }
    }
    Ok(())
}

/// Launches the standard `stdio` MCP server (writing strictly valid JSON-RPC 2.0 lines to stdout).
pub fn serve_mcp_stdio(engine: Arc<GateEngine>) -> Result<(), GateError> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    serve_mcp_reader_writer(&engine, stdin.lock(), stdout.lock(), "mcp:stdio")
}

#[derive(Clone)]
struct McpHttpState {
    engine: Arc<GateEngine>,
    bearer_token: Option<String>,
    allow_insecure_no_auth: bool,
    bound_port: Option<u16>,
    allow_remote: bool,
    concurrency: Arc<Semaphore>,
}

fn check_bearer_auth(
    headers: &HeaderMap,
    expected_opt: Option<&str>,
    allow_insecure_no_auth: bool,
) -> bool {
    let expected = expected_opt.map(str::trim).filter(|t| !t.is_empty());
    let Some(expected) = expected else {
        return allow_insecure_no_auth;
    };
    let Some(val) = headers
        .get(header::AUTHORIZATION)
        .and_then(|v| v.to_str().ok())
    else {
        return false;
    };
    let Some(provided) = val.strip_prefix("Bearer ").map(str::trim) else {
        return false;
    };
    if provided.is_empty() {
        return false;
    }
    constant_time_token_eq(provided, expected)
}

pub(crate) fn is_allowed_loopback_host(host: &str, bound_port: Option<u16>) -> bool {
    let lower = host.trim().to_ascii_lowercase();
    if let Some(port) = bound_port {
        lower == format!("127.0.0.1:{port}")
            || lower == format!("localhost:{port}")
            || lower == format!("[::1]:{port}")
            || (port == 80 && (lower == "127.0.0.1" || lower == "localhost" || lower == "[::1]"))
    } else {
        lower == "127.0.0.1"
            || lower == "localhost"
            || lower == "[::1]"
            || lower
                .strip_prefix("127.0.0.1:")
                .is_some_and(|p| p.parse::<u16>().is_ok())
            || lower
                .strip_prefix("localhost:")
                .is_some_and(|p| p.parse::<u16>().is_ok())
            || lower
                .strip_prefix("[::1]:")
                .is_some_and(|p| p.parse::<u16>().is_ok())
    }
}

pub(crate) fn is_allowed_loopback_origin(origin: &str, bound_port: Option<u16>) -> bool {
    let lower = origin.trim().to_ascii_lowercase();
    let Some(rest) = lower.strip_prefix("http://") else {
        return false;
    };
    is_allowed_loopback_host(rest, bound_port)
}

fn validate_mcp_host_and_origin(
    headers: &HeaderMap,
    state: &McpHttpState,
) -> Result<(), Box<Response>> {
    if !state.allow_remote {
        let host = headers
            .get(header::HOST)
            .and_then(|v| v.to_str().ok())
            .unwrap_or("");
        if !is_allowed_loopback_host(host, state.bound_port) {
            return Err(Box::new(attach_mcp_security_headers(
                (
                    StatusCode::FORBIDDEN,
                    Json(json!({
                        "jsonrpc": "2.0",
                        "id": Value::Null,
                        "error": { "code": -32001, "message": "Forbidden: invalid Host header (DNS rebinding protection)" }
                    })),
                )
                    .into_response(),
            )));
        }
    }
    if let Some(origin) = headers.get(header::ORIGIN) {
        let origin_str = origin.to_str().unwrap_or("");
        let ok = if state.allow_remote {
            false
        } else {
            is_allowed_loopback_origin(origin_str, state.bound_port)
        };
        if !ok {
            return Err(Box::new(attach_mcp_security_headers(
                (
                    StatusCode::FORBIDDEN,
                    Json(json!({
                        "jsonrpc": "2.0",
                        "id": Value::Null,
                        "error": { "code": -32001, "message": "Forbidden: cross-origin browser request rejected" }
                    })),
                )
                    .into_response(),
            )));
        }
    }
    Ok(())
}

pub(crate) fn is_json_content_type(headers: &HeaderMap) -> bool {
    let Some(raw) = headers
        .get(header::CONTENT_TYPE)
        .and_then(|v| v.to_str().ok())
    else {
        return false;
    };
    let media_type = raw.split(';').next().map(str::trim).unwrap_or("");
    media_type.eq_ignore_ascii_case("application/json")
}

fn attach_mcp_security_headers(mut resp: Response) -> Response {
    let h = resp.headers_mut();
    h.insert(
        header::X_CONTENT_TYPE_OPTIONS,
        HeaderValue::from_static("nosniff"),
    );
    h.insert(header::X_FRAME_OPTIONS, HeaderValue::from_static("DENY"));
    h.insert(
        header::CACHE_CONTROL,
        HeaderValue::from_static("no-store"),
    );
    resp
}

async fn mcp_http_health(State(state): State<McpHttpState>, headers: HeaderMap) -> Response {
    if let Err(rej) = validate_mcp_host_and_origin(&headers, &state) {
        return *rej;
    }
    let tools_loaded = state.engine.list_tools().len();
    attach_mcp_security_headers(
        Json(json!({
            "ok": true,
            "service": "axiom-gate-mcp",
            "protocolVersion": MCP_PROTOCOL_VERSION,
            "tools_loaded": tools_loaded,
            "auth_required": !state.allow_insecure_no_auth || state.bearer_token.is_some()
        }))
        .into_response(),
    )
}

async fn mcp_http_post(
    State(state): State<McpHttpState>,
    headers: HeaderMap,
    body: String,
) -> Response {
    if let Err(rej) = validate_mcp_host_and_origin(&headers, &state) {
        return *rej;
    }

    if !is_json_content_type(&headers) {
        return attach_mcp_security_headers(
            (
                StatusCode::UNSUPPORTED_MEDIA_TYPE,
                Json(json!({
                    "jsonrpc": "2.0",
                    "id": Value::Null,
                    "error": {
                        "code": -32600,
                        "message": "Unsupported Media Type: Content-Type must be application/json"
                    }
                })),
            )
                .into_response(),
        );
    }

    if !check_bearer_auth(
        &headers,
        state.bearer_token.as_deref(),
        state.allow_insecure_no_auth,
    ) {
        return attach_mcp_security_headers(
            (
                StatusCode::UNAUTHORIZED,
                Json(json!({
                    "jsonrpc": "2.0",
                    "id": Value::Null,
                    "error": { "code": -32001, "message": "Unauthorized: invalid or missing Bearer token" }
                })),
            )
                .into_response(),
        );
    }

    let Ok(_permit) = state.concurrency.clone().try_acquire_owned() else {
        return attach_mcp_security_headers(
            (
                StatusCode::SERVICE_UNAVAILABLE,
                Json(json!({
                    "jsonrpc": "2.0",
                    "id": Value::Null,
                    "error": { "code": -32000, "message": "Server busy: max concurrent MCP calls reached" }
                })),
            )
                .into_response(),
        );
    };

    let engine = Arc::clone(&state.engine);
    let reply_opt = tokio::task::spawn_blocking(move || {
        handle_mcp_json_line(&engine, &body, "mcp:http")
    })
    .await
    .unwrap_or_else(|e| {
        Some(json!({
            "jsonrpc": "2.0",
            "id": Value::Null,
            "error": { "code": -32603, "message": format!("Internal server error: {e}") }
        }))
    });

    let resp = match reply_opt {
        Some(resp) => (StatusCode::OK, Json(resp)).into_response(),
        None => StatusCode::ACCEPTED.into_response(),
    };
    attach_mcp_security_headers(resp)
}

async fn mcp_http_sse(State(state): State<McpHttpState>, headers: HeaderMap) -> Response {
    if let Err(rej) = validate_mcp_host_and_origin(&headers, &state) {
        return *rej;
    }
    if !check_bearer_auth(
        &headers,
        state.bearer_token.as_deref(),
        state.allow_insecure_no_auth,
    ) {
        return attach_mcp_security_headers(StatusCode::UNAUTHORIZED.into_response());
    }
    attach_mcp_security_headers(
        (
            StatusCode::OK,
            [
                (header::CONTENT_TYPE, "text/event-stream"),
                (header::CACHE_CONTROL, "no-cache"),
            ],
            "event: endpoint\ndata: /mcp\n\n",
        )
            .into_response(),
    )
}

/// Builds the Streamable HTTP / SSE MCP `axum::Router` with explicit security configuration.
pub fn create_mcp_http_router_with_config(
    engine: Arc<GateEngine>,
    config: McpHttpConfig,
) -> Router {
    let state = McpHttpState {
        engine,
        bearer_token: config.bearer_token,
        allow_insecure_no_auth: config.allow_insecure_no_auth,
        bound_port: config.bound_port,
        allow_remote: config.allow_remote,
        concurrency: Arc::new(Semaphore::new(MAX_MCP_HTTP_CONCURRENCY)),
    };
    Router::new()
        .route("/mcp", post(mcp_http_post))
        .route("/mcp/health", get(mcp_http_health))
        .route("/mcp/sse", get(mcp_http_sse))
        .layer(DefaultBodyLimit::max(MAX_MCP_HTTP_BODY_BYTES))
        .with_state(state)
}

/// Builds the Streamable HTTP / SSE MCP `axum::Router` (fail-closed: requires `bearer_token` unless
/// explicitly opted out via `create_mcp_http_router_with_config`).
pub fn create_mcp_http_router(engine: Arc<GateEngine>, bearer_token: Option<String>) -> Router {
    create_mcp_http_router_with_config(
        engine,
        McpHttpConfig {
            bearer_token,
            allow_insecure_no_auth: false,
            bound_port: None,
            allow_remote: false,
        },
    )
}

fn resolve_mcp_http_config(
    addr: SocketAddr,
    mut config: McpHttpConfig,
) -> Result<McpHttpConfig, GateError> {
    let is_loopback = addr.ip().is_loopback();
    let explicit_tok = config
        .bearer_token
        .as_deref()
        .map(str::trim)
        .filter(|s| !s.is_empty())
        .map(str::to_string);
    let env_tok = std::env::var("AXIOM_GATE_MCP_BEARER_TOKEN")
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    let resolved_tok = explicit_tok.or(env_tok);

    if !is_loopback {
        let Some(tok) = resolved_tok else {
            return Err(GateError::PolicyInvalid(format!(
                "Refusing to bind MCP HTTP server to non-loopback address {addr} without an explicit --bearer-token or AXIOM_GATE_MCP_BEARER_TOKEN"
            )));
        };
        config.bearer_token = Some(tok);
        config.allow_insecure_no_auth = false;
        config.allow_remote = true;
    } else if let Some(tok) = resolved_tok {
        config.bearer_token = Some(tok);
        config.allow_remote = false;
    } else if config.allow_insecure_no_auth {
        eprintln!(
            "[axiom-gate mcp-serve] WARNING: running loopback HTTP MCP with --insecure-no-auth (Host/Origin/Content-Type checks remain active)"
        );
        config.bearer_token = None;
        config.allow_remote = false;
    } else {
        let generated = generate_csprng_hex_token()?;
        eprintln!(
            "[axiom-gate mcp-serve] Generated ephemeral Bearer token (set AXIOM_GATE_MCP_BEARER_TOKEN or --bearer-token to override):"
        );
        eprintln!("  Authorization: Bearer {generated}");
        config.bearer_token = Some(generated);
        config.allow_remote = false;
    }

    config.bound_port = Some(addr.port());
    Ok(config)
}

/// Serves MCP over Streamable HTTP bound to `addr` with explicit security config.
pub async fn serve_mcp_http_with_config(
    engine: Arc<GateEngine>,
    addr: SocketAddr,
    config: McpHttpConfig,
) -> Result<(), GateError> {
    let validated = resolve_mcp_http_config(addr, config)?;
    let listener = TcpListener::bind(addr).await.map_err(|e| {
        GateError::IoError(format!("Failed binding MCP HTTP server to {addr}: {e}"))
    })?;
    serve_mcp_http_with_listener_and_config(engine, listener, validated).await
}

/// Serves MCP over Streamable HTTP bound to `addr` (auto-generating a CSPRNG Bearer token if unset).
pub async fn serve_mcp_http(
    engine: Arc<GateEngine>,
    addr: SocketAddr,
    bearer_token: Option<String>,
) -> Result<(), GateError> {
    serve_mcp_http_with_config(
        engine,
        addr,
        McpHttpConfig {
            bearer_token,
            ..Default::default()
        },
    )
    .await
}

/// Serves MCP over Streamable HTTP using a pre-bound `TcpListener` and explicit `McpHttpConfig`.
pub async fn serve_mcp_http_with_listener_and_config(
    engine: Arc<GateEngine>,
    listener: TcpListener,
    config: McpHttpConfig,
) -> Result<(), GateError> {
    let addr = listener.local_addr().map_err(|e| {
        GateError::IoError(format!("Failed reading MCP listener local_addr: {e}"))
    })?;
    let validated = resolve_mcp_http_config(addr, config)?;
    let app = create_mcp_http_router_with_config(engine, validated);
    axum::serve(listener, app)
        .await
        .map_err(|e| GateError::IoError(format!("MCP HTTP server error: {e}")))
}

/// Serves MCP over Streamable HTTP using a pre-bound `TcpListener` (eliminates ephemeral-port TOCTOU).
pub async fn serve_mcp_http_with_listener(
    engine: Arc<GateEngine>,
    listener: TcpListener,
    bearer_token: Option<String>,
) -> Result<(), GateError> {
    serve_mcp_http_with_listener_and_config(
        engine,
        listener,
        McpHttpConfig {
            bearer_token,
            ..Default::default()
        },
    )
    .await
}

fn discover_default_pubkey_arg(policy_dir: &Path) -> Option<String> {
    for candidate in [
        policy_dir.join("demo_org.pub"),
        policy_dir.join("gate.pub"),
        policy_dir.join("org.pub"),
    ] {
        if candidate.is_file() {
            return Some(candidate.to_string_lossy().to_string());
        }
    }
    if let Some(parent) = policy_dir.parent() {
        let sibling_key_pub = parent.join("keys").join("gate.pub");
        if sibling_key_pub.is_file() {
            return Some(sibling_key_pub.to_string_lossy().to_string());
        }
    }
    if let Ok(rd) = std::fs::read_dir(policy_dir) {
        let mut pubs: Vec<PathBuf> = rd
            .flatten()
            .map(|e| e.path())
            .filter(|p| {
                p.is_file()
                    && p.extension()
                        .and_then(|e| e.to_str())
                        .is_some_and(|e| e.eq_ignore_ascii_case("pub"))
            })
            .collect();
        pubs.sort();
        if let Some(first) = pubs.first() {
            return Some(first.to_string_lossy().to_string());
        }
    }
    None
}

/// Emits ready-to-paste client MCP configuration JSON for `claude`, `cursor`, `vscode`, or `antigravity`,
/// automatically pinning `--pubkey` from `pubkeys` or auto-discovered `.pub` files in `policy_dir`.
pub fn generate_mcp_client_config_with_pubkeys(
    client: &str,
    axiom_bin: &Path,
    policy_dir: &Path,
    ledger_path: Option<&Path>,
    pubkeys: &[String],
) -> Result<Value, GateError> {
    let bin_str = axiom_bin.to_string_lossy().to_string();
    let pol_str = policy_dir.to_string_lossy().to_string();
    let is_standalone_gate_bin = bin_str
        .rsplit(['/', '\\'])
        .next()
        .is_some_and(|fname| {
            let lower = fname.to_ascii_lowercase();
            let stem = lower.strip_suffix(".exe").unwrap_or(&lower);
            stem == "axiom-gate" || stem.starts_with("axiom-gate-") || stem == "axiom_gate"
        });
    let mut args = Vec::with_capacity(12);
    if !is_standalone_gate_bin {
        args.push("gate".to_string());
    }
    args.extend([
        "mcp-serve".to_string(),
        "--transport".to_string(),
        "stdio".to_string(),
        "--policy-dir".to_string(),
        pol_str,
    ]);
    if !pubkeys.is_empty() {
        for pk in pubkeys {
            let trimmed = pk.trim();
            if !trimmed.is_empty() {
                args.push("--pubkey".to_string());
                args.push(trimmed.to_string());
            }
        }
    } else if let Some(discovered) = discover_default_pubkey_arg(policy_dir) {
        args.push("--pubkey".to_string());
        args.push(discovered);
    }
    if let Some(lp) = ledger_path {
        args.push("--ledger".to_string());
        args.push(lp.to_string_lossy().to_string());
    }

    let server_entry = json!({
        "command": bin_str,
        "args": args
    });

    match client.trim().to_ascii_lowercase().as_str() {
        "claude" | "claude-desktop" => Ok(json!({
            "client": "claude",
            "config_path_hint": "%APPDATA%/Claude/claude_desktop_config.json",
            "config": {
                "mcpServers": {
                    "axiom-gate": server_entry
                }
            }
        })),
        "cursor" => Ok(json!({
            "client": "cursor",
            "config_path_hint": ".cursor/mcp.json",
            "config": {
                "mcpServers": {
                    "axiom-gate": server_entry
                }
            }
        })),
        "vscode" | "vs-code" => Ok(json!({
            "client": "vscode",
            "config_path_hint": ".vscode/mcp.json",
            "config": {
                "servers": {
                    "axiom-gate": {
                        "type": "stdio",
                        "command": bin_str,
                        "args": args
                    }
                }
            }
        })),
        "antigravity" | "agy" => Ok(json!({
            "client": "antigravity",
            "config_path_hint": "~/.gemini/antigravity/mcp_config.json",
            "config": {
                "mcpServers": {
                    "axiom-gate": server_entry
                }
            }
        })),
        other => Err(GateError::SchemaInvalid(format!(
            "Unsupported MCP client '{other}' (expected claude|cursor|vscode|antigravity)"
        ))),
    }
}

/// Emits ready-to-paste client MCP configuration JSON, auto-discovering `.pub` keyring files in `policy_dir`.
pub fn generate_mcp_client_config(
    client: &str,
    axiom_bin: &Path,
    policy_dir: &Path,
    ledger_path: Option<&Path>,
) -> Result<Value, GateError> {
    generate_mcp_client_config_with_pubkeys(client, axiom_bin, policy_dir, ledger_path, &[])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_generate_mcp_client_config_matches_binary_stem_and_includes_pubkey() {
        let pol = Path::new("./policies");
        let pub_keys = vec!["./policies/demo_org.pub".to_string()];
        let standalone = generate_mcp_client_config_with_pubkeys(
            "claude",
            Path::new("/usr/local/bin/axiom-gate"),
            pol,
            None,
            &pub_keys,
        )
        .expect("standalone config");
        let standalone_args = standalone["config"]["mcpServers"]["axiom-gate"]["args"]
            .as_array()
            .expect("args array");
        assert_eq!(standalone_args[0], "mcp-serve");
        assert_eq!(standalone_args[1], "--transport");
        assert!(standalone_args.iter().any(|v| v == "--pubkey"));
        assert!(standalone_args
            .iter()
            .any(|v| v == "./policies/demo_org.pub"));

        let standalone_win = generate_mcp_client_config(
            "vscode",
            Path::new(r"C:\bin\axiom-gate.exe"),
            pol,
            None,
        )
        .expect("standalone win config");
        let win_args = standalone_win["config"]["servers"]["axiom-gate"]["args"]
            .as_array()
            .expect("args array");
        assert_eq!(win_args[0], "mcp-serve");

        let legacy = generate_mcp_client_config("cursor", Path::new("axiom.exe"), pol, None)
            .expect("legacy axiom config");
        let legacy_args = legacy["config"]["mcpServers"]["axiom-gate"]["args"]
            .as_array()
            .expect("args array");
        assert_eq!(legacy_args[0], "gate");
        assert_eq!(legacy_args[1], "mcp-serve");
    }

    #[test]
    fn test_bounded_stdio_reader_rejects_oversized_line() {
        let oversized = format!("{}\n", "a".repeat(128));
        let mut cursor = std::io::Cursor::new(oversized.as_bytes());
        let err = read_bounded_line(&mut cursor, 64).expect_err("line > 64 bytes must fail");
        assert_eq!(err.diagnostic_code(), "E0732_GATE_SCHEMA_INVALID");
    }
}
