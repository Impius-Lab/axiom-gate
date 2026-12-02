#![forbid(unsafe_code)]

//! Standard Model Context Protocol (MCP) JSON-RPC 2.0 Server (`stdio` & Streamable HTTP/SSE).

use std::io::{self, BufRead, Write};
use std::net::SocketAddr;
use std::path::Path;
use std::sync::Arc;

use axum::extract::State;
use axum::http::{header, HeaderMap, StatusCode};
use axum::response::{IntoResponse, Response};
use axum::routing::{get, post};
use axum::{Json, Router};
use serde_json::{json, Value};
use tokio::net::TcpListener;

use crate::engine::GateEngine;
use crate::error::GateError;
use crate::ledger::{verify_audit_ledger, GENESIS_PREV_HASH};

/// Normative MCP protocol version advertised during `initialize`.
pub const MCP_PROTOCOL_VERSION: &str = "2024-11-05";

/// Processes a single JSON-RPC 2.0 MCP message string against `engine`.
/// Returns `None` for notifications (e.g. `notifications/initialized`) which must not emit responses.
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

    let id = obj.get("id").cloned();
    let method = match obj.get("method").and_then(Value::as_str) {
        Some(m) => m,
        None => {
            return Some(json!({
                "jsonrpc": "2.0",
                "id": id.unwrap_or(Value::Null),
                "error": { "code": -32600, "message": "Invalid Request: missing method string" }
            }));
        }
    };
    let params = obj.get("params").cloned().unwrap_or_else(|| json!({}));

    // JSON-RPC notifications have no `id` (or begin with `notifications/`) and produce no reply
    if method == "notifications/initialized"
        || method == "notifications/cancelled"
        || (method.starts_with("notifications/") && id.is_none())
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

/// Runs the line-delimited MCP JSON-RPC 2.0 loop over arbitrary `BufRead` / `Write` streams.
pub fn serve_mcp_reader_writer<R: BufRead, W: Write>(
    engine: &GateEngine,
    reader: R,
    mut writer: W,
    caller_id: &str,
) -> Result<(), GateError> {
    for line_res in reader.lines() {
        let line = line_res
            .map_err(|e| GateError::IoError(format!("MCP stdio read error: {e}")))?;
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
}

fn check_bearer_auth(headers: &HeaderMap, expected_opt: Option<&str>) -> bool {
    let Some(expected) = expected_opt.map(str::trim).filter(|t| !t.is_empty()) else {
        return true;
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
    constant_time_str_eq(provided, expected)
}

fn constant_time_str_eq(a: &str, b: &str) -> bool {
    let ab = a.as_bytes();
    let bb = b.as_bytes();
    if ab.len() != bb.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in ab.iter().zip(bb.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

async fn mcp_http_health(State(state): State<McpHttpState>) -> impl IntoResponse {
    let tools_loaded = state.engine.list_tools().len();
    Json(json!({
        "ok": true,
        "service": "axiom-gate-mcp",
        "protocolVersion": MCP_PROTOCOL_VERSION,
        "tools_loaded": tools_loaded
    }))
}

async fn mcp_http_post(
    State(state): State<McpHttpState>,
    headers: HeaderMap,
    body: String,
) -> Response {
    if !check_bearer_auth(&headers, state.bearer_token.as_deref()) {
        return (
            StatusCode::UNAUTHORIZED,
            Json(json!({
                "jsonrpc": "2.0",
                "id": Value::Null,
                "error": { "code": -32001, "message": "Unauthorized: invalid or missing Bearer token" }
            })),
        )
            .into_response();
    }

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

    match reply_opt {
        Some(resp) => (StatusCode::OK, Json(resp)).into_response(),
        None => StatusCode::ACCEPTED.into_response(),
    }
}

async fn mcp_http_sse(
    State(state): State<McpHttpState>,
    headers: HeaderMap,
) -> Response {
    if !check_bearer_auth(&headers, state.bearer_token.as_deref()) {
        return StatusCode::UNAUTHORIZED.into_response();
    }
    (
        StatusCode::OK,
        [
            (header::CONTENT_TYPE, "text/event-stream"),
            (header::CACHE_CONTROL, "no-cache"),
        ],
        "event: endpoint\ndata: /mcp\n\n",
    )
        .into_response()
}

/// Builds the Streamable HTTP / SSE MCP `axum::Router`.
pub fn create_mcp_http_router(engine: Arc<GateEngine>, bearer_token: Option<String>) -> Router {
    let state = McpHttpState {
        engine,
        bearer_token,
    };
    Router::new()
        .route("/mcp", post(mcp_http_post))
        .route("/mcp/health", get(mcp_http_health))
        .route("/mcp/sse", get(mcp_http_sse))
        .with_state(state)
}

/// Serves MCP over Streamable HTTP bound to `addr`.
pub async fn serve_mcp_http(
    engine: Arc<GateEngine>,
    addr: SocketAddr,
    bearer_token: Option<String>,
) -> Result<(), GateError> {
    let listener = TcpListener::bind(addr).await.map_err(|e| {
        GateError::IoError(format!("Failed binding MCP HTTP server to {addr}: {e}"))
    })?;
    serve_mcp_http_with_listener(engine, listener, bearer_token).await
}

/// Serves MCP over Streamable HTTP using a pre-bound `TcpListener` (eliminates ephemeral-port TOCTOU).
pub async fn serve_mcp_http_with_listener(
    engine: Arc<GateEngine>,
    listener: TcpListener,
    bearer_token: Option<String>,
) -> Result<(), GateError> {
    let app = create_mcp_http_router(engine, bearer_token);
    axum::serve(listener, app)
        .await
        .map_err(|e| GateError::IoError(format!("MCP HTTP server error: {e}")))
}

/// Emits ready-to-paste client MCP configuration JSON for `claude`, `cursor`, `vscode`, or `antigravity`.
pub fn generate_mcp_client_config(
    client: &str,
    axiom_bin: &Path,
    policy_dir: &Path,
    ledger_path: Option<&Path>,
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
    let mut args = Vec::with_capacity(8);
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_generate_mcp_client_config_matches_binary_stem() {
        let pol = Path::new("./policies");
        let standalone = generate_mcp_client_config(
            "claude",
            Path::new("/usr/local/bin/axiom-gate"),
            pol,
            None,
        )
        .expect("standalone config");
        let standalone_args = standalone["config"]["mcpServers"]["axiom-gate"]["args"]
            .as_array()
            .expect("args array");
        assert_eq!(standalone_args[0], "mcp-serve");
        assert_eq!(standalone_args[1], "--transport");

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
}
