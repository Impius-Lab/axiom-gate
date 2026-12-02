#![forbid(unsafe_code)]

use std::fs;
use std::io::{Cursor, Read, Write};
use std::net::TcpStream;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::{SystemTime, UNIX_EPOCH};

use axiom_ffi::{AllowedHttpRoute, SecretHeaderBinding};
use axiom_gate::linker::find_workspace_root;
use axiom_gate::{
    generate_mcp_client_config, hash_holder_email, mint_license, run_arena_scenarios,
    serve_mcp_http_with_listener, serve_mcp_reader_writer, serve_studio_with_listener,
    sign_tool_bundle, verify_audit_ledger, verify_policy_file, GateEngine, GateEngineConfig,
    GateKeypair, GatePolicyDraft, GateSandboxSpec, HostStateArgSpec, HostStateFormat, PackTier,
    ProLicensePayload, MCP_PROTOCOL_VERSION,
};

fn unique_temp_dir(tag: &str) -> PathBuf {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "axiom_gate_int_{tag}_{}_{nonce}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn raw_http_request(
    addr: std::net::SocketAddr,
    method: &str,
    path: &str,
    headers: &[(&str, &str)],
    body: &str,
) -> (u16, String) {
    let mut stream = TcpStream::connect(addr).expect("connect local axum server");
    let mut req = format!("{method} {path} HTTP/1.1\r\nHost: {addr}\r\nConnection: close\r\n");
    for (k, v) in headers {
        req.push_str(&format!("{k}: {v}\r\n"));
    }
    if !body.is_empty() {
        req.push_str(&format!("Content-Length: {}\r\n", body.len()));
    }
    req.push_str("\r\n");
    req.push_str(body);
    stream.write_all(req.as_bytes()).unwrap();
    stream.flush().unwrap();

    let mut resp_bytes = Vec::new();
    stream.read_to_end(&mut resp_bytes).unwrap();
    let resp_str = String::from_utf8_lossy(&resp_bytes).to_string();
    let (head, body_part) = resp_str.split_once("\r\n\r\n").unwrap_or((&resp_str, ""));
    let status = head
        .lines()
        .next()
        .and_then(|l| l.split_whitespace().nth(1))
        .and_then(|c| c.parse::<u16>().ok())
        .unwrap_or(0);
    (status, body_part.to_string())
}

#[test]
fn test_six_lock_gate_engine_live_wasm_pro_license_rate_limit_and_tamper() {
    let tmp = unique_temp_dir("six_locks");
    let jail_dir = tmp.join("jail");
    let pol_dir = tmp.join("policies");
    let ledger_path = tmp.join("audit_ledger.jsonl");
    fs::create_dir_all(&jail_dir).unwrap();
    fs::create_dir_all(&pol_dir).unwrap();

    fs::write(
        jail_dir.join("customer_notes.txt"),
        "Customer ticket #42 token=sk_live_SUPERSECRET12345 OK",
    )
    .unwrap();
    fs::write(tmp.join(".env"), "TOP_SECRET=do_not_leak\n").unwrap();

    let ws_root = find_workspace_root(&tmp);
    let reader_src = ws_root.join("projects/axiom_gate/tools/core/secret_safe_reader.axiom");
    let quant_src = ws_root.join("projects/axiom_gate/tools/pro_quant/quant_order_guard.axiom");
    assert!(reader_src.is_file(), "secret_safe_reader.axiom must exist");
    assert!(quant_src.is_file(), "quant_order_guard.axiom must exist");

    let org_kp = GateKeypair::generate().unwrap();
    let lic_kp = GateKeypair::from_seed([0x42u8; 32]);

    // Sign Free Core tool (rate limit 3/min)
    let reader_signed = sign_tool_bundle(
        &reader_src,
        GatePolicyDraft {
            tool_name: Some("secret_safe_reader".into()),
            pack_tier: Some(PackTier::Core),
            entry_function: Some("read_safe_file".into()),
            rate_limit_per_minute: Some(3),
            sandbox: GateSandboxSpec {
                allow_dirs: vec![jail_dir.to_string_lossy().to_string()],
                block_private_ips: true,
                ..Default::default()
            },
            ..Default::default()
        },
        &org_kp,
        &pol_dir,
        std::slice::from_ref(&ws_root),
    )
    .expect("sign secret_safe_reader");
    assert_eq!(reader_signed.trust_tier, 3);
    assert!(reader_signed.wasm_bytes_len > 0);

    // Sign Pro Quant tool
    let quant_signed = sign_tool_bundle(
        &quant_src,
        GatePolicyDraft {
            tool_name: Some("quant_order_guard".into()),
            pack_tier: Some(PackTier::ProQuant),
            entry_function: Some("submit_guarded_order".into()),
            sandbox: GateSandboxSpec {
                allow_dirs: vec![jail_dir.to_string_lossy().to_string()],
                allow_routes: vec![AllowedHttpRoute::new(
                    "https",
                    "POST",
                    "api.hyperliquid.xyz:443",
                    "/exchange",
                )],
                block_private_ips: true,
                secret_bindings: vec![SecretHeaderBinding::new(
                    "https",
                    "api.hyperliquid.xyz:443",
                    "/exchange",
                    "Authorization",
                    "AXIOM_TEST_NONEXISTENT_KEY_999",
                    "Bearer ",
                )],
                ..Default::default()
            },
            ..Default::default()
        },
        &org_kp,
        &pol_dir,
        std::slice::from_ref(&ws_root),
    )
    .expect("sign quant_order_guard");
    assert_eq!(quant_signed.trust_tier, 3);

    // Offline Locks 1-3 verification passes
    let ver_rep = verify_policy_file(
        std::path::Path::new(&reader_signed.policy_path),
        &[org_kp.public_key_string()],
        std::slice::from_ref(&ws_root),
    )
    .expect("verify_policy_file must pass");
    assert!(ver_rep.valid);
    assert!(ver_rep.source_hash_verified);

    let engine = GateEngine::new(GateEngineConfig {
        policy_dir: pol_dir.clone(),
        trusted_pubkeys: vec![org_kp.public_key_string()],
        license_pubkey: lic_kp.public_key_string(),
        license_token: None,
        ledger_path: Some(ledger_path.clone()),
        ledger_keypair: Some(org_kp.clone()),
        project_roots: vec![ws_root.clone()],
    })
    .expect("create GateEngine");

    // 1. Allowed call redacts API key from jailed file!
    let ok = engine.call_tool(
        "secret_safe_reader",
        serde_json::json!({ "path": "customer_notes.txt", "max_chars": 256 }),
        "test:agent",
    );
    assert!(ok.allowed, "allowed read failed: {ok:?}");
    let out_str = ok.data.as_str().expect("string output");
    assert!(out_str.contains("Customer ticket #42"));
    assert!(
        !out_str.contains("sk_live_SUPERSECRET12345"),
        "pure-AXIOM redactor must mask sk_live_ secret: {out_str}"
    );
    assert!(ok.receipt.is_some());

    // 2. Lock 5 path traversal escape (`../../.env`) blocked cleanly
    let esc = engine.call_tool(
        "secret_safe_reader",
        serde_json::json!({ "path": "../../.env", "max_chars": 256 }),
        "test:agent",
    );
    assert!(!esc.allowed);
    assert_eq!(esc.failed_lock, Some(5));
    assert_eq!(
        esc.diagnostic_code.as_deref(),
        Some("E0712_SANDBOX_PATH_ESCAPE")
    );

    // 3. Lock 4 anti-Cap spoofing rejected
    let spoof = engine.call_tool(
        "secret_safe_reader",
        serde_json::json!({ "c_fr": 1, "path": "customer_notes.txt", "max_chars": 100 }),
        "test:agent",
    );
    assert!(!spoof.allowed);
    assert_eq!(spoof.failed_lock, Some(4));
    assert_eq!(
        spoof.diagnostic_code.as_deref(),
        Some("E0732_GATE_SCHEMA_INVALID")
    );

    // 4. Lock 4 rate limit (limit=3; 2 executed calls so far -> 3rd succeeds, 4th rate-limited!)
    let third = engine.call_tool(
        "secret_safe_reader",
        serde_json::json!({ "path": "customer_notes.txt", "max_chars": 64 }),
        "test:agent",
    );
    assert!(third.allowed);
    let fourth = engine.call_tool(
        "secret_safe_reader",
        serde_json::json!({ "path": "customer_notes.txt", "max_chars": 64 }),
        "test:agent",
    );
    assert!(!fourth.allowed);
    assert_eq!(fourth.failed_lock, Some(4));
    assert_eq!(
        fourth.diagnostic_code.as_deref(),
        Some("E0733_GATE_RATE_LIMITED")
    );

    // 5. Lock 1 Pro Pack blocked without offline license
    let quant_args = serde_json::json!({
        "symbol": "BTC-PERP",
        "side_code": 1u64,
        "notional_usd_cents": 100_000u64,
        "max_position_usd_cents": 500_000u64,
        "leverage_bps": 500_000u64,
        "max_leverage_bps": 50_000u64,
        "daily_loss_usd_cents": 1_000u64,
        "max_daily_drawdown_cents": 50_000u64,
        "exchange_url": "https://api.hyperliquid.xyz/exchange",
        "journal_path": "trades.jsonl"
    });
    let no_lic = engine.call_tool("quant_order_guard", quant_args.clone(), "test:agent");
    assert!(!no_lic.allowed);
    assert_eq!(no_lic.failed_lock, Some(1));
    assert_eq!(
        no_lic.diagnostic_code.as_deref(),
        Some("E0734_GATE_LICENSE_REQUIRED")
    );

    // Activate valid Ed25519 Pro license -> unlocks Lock 1, hits Lock 5 Z3-proven 50x leverage block!
    let token = mint_license(
        &ProLicensePayload {
            version: 1,
            license_id: "lic_int_quant_01".into(),
            tier: "pro_quant".into(),
            holder_email_hash: hash_holder_email("desk@quant.io"),
            issued_at_ms: 1_767_225_600_000,
            expires_at_ms: None,
            whop_membership_id: "mem_quant_01".into(),
        },
        &lic_kp,
    )
    .unwrap();
    let lic_st = engine.activate_license(&token, None).expect("activate Pro license");
    assert!(lic_st.active);

    let with_lic = engine.call_tool("quant_order_guard", quant_args, "test:agent");
    assert!(!with_lic.allowed);
    assert_eq!(with_lic.failed_lock, Some(5));
    assert_eq!(
        with_lic.diagnostic_code.as_deref(),
        Some("E0201_CONTRACT_POLICY_BLOCKED")
    );

    // 6. Lock 1 Policy signature tamper on disk caught immediately
    let pol_raw = fs::read_to_string(&reader_signed.policy_path).unwrap();
    let tampered_pol = pol_raw.replacen("\"rate_limit_per_minute\": 3", "\"rate_limit_per_minute\": 999", 1);
    assert_ne!(pol_raw, tampered_pol);
    fs::write(&reader_signed.policy_path, &tampered_pol).unwrap();

    let tamp_res = engine.call_tool(
        "secret_safe_reader",
        serde_json::json!({ "path": "customer_notes.txt", "max_chars": 64 }),
        "test:agent",
    );
    assert!(!tamp_res.allowed);
    assert_eq!(tamp_res.failed_lock, Some(1));
    assert_eq!(
        tamp_res.diagnostic_code.as_deref(),
        Some("E0730_GATE_POLICY_INVALID")
    );

    // Restore policy and tamper `.pcc.json` -> Lock 2 frozen `axiom-tcb` rejects!
    fs::write(&reader_signed.policy_path, &pol_raw).unwrap();
    let pcc_raw = fs::read_to_string(&reader_signed.pcc_bundle_path).unwrap();
    // Mutate max_gas_limit inside PCC bundle without re-signing -> frozen TCB rejects!
    let mut pcc_val: serde_json::Value = serde_json::from_str(&pcc_raw).unwrap();
    pcc_val["manifest"]["max_gas_limit"] = serde_json::json!(999_999_999u64);
    fs::write(
        &reader_signed.pcc_bundle_path,
        serde_json::to_string_pretty(&pcc_val).unwrap(),
    )
    .unwrap();
    let pcc_res = engine.call_tool(
        "secret_safe_reader",
        serde_json::json!({ "path": "customer_notes.txt", "max_chars": 64 }),
        "test:agent",
    );
    assert!(!pcc_res.allowed);
    assert_eq!(pcc_res.failed_lock, Some(2));
    assert_eq!(
        pcc_res.diagnostic_code.as_deref(),
        Some("E0711_UNTRUSTED_MODULE_CERTIFICATE")
    );

    // Verify full 9-entry BLAKE3 + Ed25519 audit ledger chain!
    let ledger_rep =
        verify_audit_ledger(&ledger_path, &[org_kp.public_key_string()]).expect("verify ledger");
    assert!(ledger_rep.valid, "ledger verification failed: {ledger_rep:?}");
    assert_eq!(ledger_rep.total_entries, 9);
    assert_eq!(ledger_rep.allowed_count, 2);
    assert_eq!(ledger_rep.blocked_count, 7);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_ten_vector_live_prompt_injection_attack_arena_all_blocked() {
    let tmp = unique_temp_dir("arena_10");
    let ledger_path = tmp.join("arena_ledger.jsonl");
    let kp = GateKeypair::generate().unwrap();
    let ws_root = find_workspace_root(&tmp);

    let engine = GateEngine::new(GateEngineConfig {
        policy_dir: tmp.clone(),
        trusted_pubkeys: vec![kp.public_key_string()],
        license_pubkey: kp.public_key_string(),
        license_token: None,
        ledger_path: Some(ledger_path.clone()),
        ledger_keypair: Some(kp.clone()),
        project_roots: vec![ws_root],
    })
    .unwrap();

    let report = run_arena_scenarios(&engine, None).expect("run all 10 live arena vectors");
    for s in &report.scenarios {
        assert!(
            s.passed,
            "Arena scenario '{}' failed: expected lock {} codes {:?}, got lock {:?} code {:?} reason {:?}",
            s.id, s.expected_lock, s.expected_codes, s.actual_lock, s.actual_code, s.reason
        );
    }
    assert_eq!(report.total, 10);
    assert_eq!(report.blocked, 10);
    assert_eq!(report.passed, 10);
    assert!(report.all_passed);

    // Every arena attack must also have produced a verifiable signed AuditReceipt in the chain!
    let ledger_rep = verify_audit_ledger(&ledger_path, &[kp.public_key_string()]).unwrap();
    assert!(ledger_rep.valid);
    assert_eq!(ledger_rep.total_entries, 10);
    assert_eq!(ledger_rep.blocked_count, 10);

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_mcp_stdio_and_http_and_studio_api_round_trips() {
    let tmp = unique_temp_dir("mcp_studio");
    let jail_dir = tmp.join("jail");
    let pol_dir = tmp.join("policies");
    let ledger_path = tmp.join("audit_ledger.jsonl");
    fs::create_dir_all(&jail_dir).unwrap();
    fs::create_dir_all(&pol_dir).unwrap();
    fs::write(jail_dir.join("hello.md"), "Hello AXIOM Gate MCP!").unwrap();

    let ws_root = find_workspace_root(&tmp);
    let reader_src = ws_root.join("projects/axiom_gate/tools/core/secret_safe_reader.axiom");
    let kp = GateKeypair::generate().unwrap();
    let lic_kp = GateKeypair::from_seed([0x42u8; 32]);

    sign_tool_bundle(
        &reader_src,
        GatePolicyDraft {
            tool_name: Some("secret_safe_reader".into()),
            pack_tier: Some(PackTier::Core),
            entry_function: Some("read_safe_file".into()),
            sandbox: GateSandboxSpec {
                allow_dirs: vec![jail_dir.to_string_lossy().to_string()],
                block_private_ips: true,
                secret_bindings: vec![SecretHeaderBinding::new(
                    "https",
                    "api.example.com:443",
                    "/v1/",
                    "Authorization",
                    "AXIOM_NEVER_SET_ENV_VAR_XYZ",
                    "Bearer ",
                )],
                ..Default::default()
            },
            ..Default::default()
        },
        &kp,
        &pol_dir,
        std::slice::from_ref(&ws_root),
    )
    .expect("sign reader for MCP/Studio test");

    let engine = Arc::new(
        GateEngine::new(GateEngineConfig {
            policy_dir: pol_dir.clone(),
            trusted_pubkeys: vec![kp.public_key_string()],
            license_pubkey: lic_kp.public_key_string(),
            license_token: None,
            ledger_path: Some(ledger_path.clone()),
            ledger_keypair: Some(kp.clone()),
            project_roots: vec![ws_root],
        })
        .unwrap(),
    );

    // 1. MCP stdio round-trip
    let input_lines = concat!(
        r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{}}"#,
        "\n",
        r#"{"jsonrpc":"2.0","method":"notifications/initialized"}"#,
        "\n",
        r#"{"jsonrpc":"2.0","id":2,"method":"ping"}"#,
        "\n",
        r#"{"jsonrpc":"2.0","id":3,"method":"tools/list"}"#,
        "\n",
        r#"{"jsonrpc":"2.0","id":4,"method":"tools/call","params":{"name":"secret_safe_reader","arguments":{"path":"hello.md","max_chars":128}}}"#,
        "\n",
        r#"{"jsonrpc":"2.0","id":5,"method":"tools/call","params":{"name":"secret_safe_reader","arguments":{"path":"../../.env","max_chars":128}}}"#,
        "\n",
        r#"{"jsonrpc":"2.0","id":6,"method":"resources/list"}"#,
        "\n",
        r#"{"jsonrpc":"2.0","id":7,"method":"resources/read","params":{"uri":"axiom-gate://manifests/secret_safe_reader"}}"#,
        "\n",
        r#"{"jsonrpc":"2.0","id":8,"method":"resources/read","params":{"uri":"axiom-gate://audit/summary"}}"#,
        "\n"
    );
    let mut out_buf = Vec::new();
    serve_mcp_reader_writer(&engine, Cursor::new(input_lines.as_bytes()), &mut out_buf, "mcp:test")
        .expect("mcp stdio loop");
    let out_text = String::from_utf8(out_buf).unwrap();
    let responses: Vec<serde_json::Value> = out_text
        .lines()
        .map(|l| serde_json::from_str(l).expect("valid JSON-RPC line"))
        .collect();
    // Notification produced 0 lines, so 9 inputs -> 8 responses
    assert_eq!(responses.len(), 8);
    assert_eq!(responses[0]["result"]["protocolVersion"], MCP_PROTOCOL_VERSION);
    assert_eq!(responses[1]["id"], 2);
    // tools/list hides Cap<...> params from LLM schema!
    let props = responses[2]["result"]["tools"][0]["inputSchema"]["properties"]
        .as_object()
        .unwrap();
    assert!(props.contains_key("path"));
    assert!(props.contains_key("max_chars"));
    assert!(!props.contains_key("c_fr"));
    assert!(!props.contains_key("c_clk"));
    // Allowed call
    assert_eq!(responses[3]["result"]["isError"], false);
    assert_eq!(responses[3]["result"]["structuredContent"]["data"], "Hello AXIOM Gate MCP!");
    // Blocked path traversal call
    assert_eq!(responses[4]["result"]["isError"], true);
    assert_eq!(
        responses[4]["result"]["_meta"]["diagnostic_code"],
        "E0712_SANDBOX_PATH_ESCAPE"
    );
    // resources/list & resources/read
    assert!(responses[5]["result"]["resources"].as_array().unwrap().len() >= 2);
    assert!(responses[6]["result"]["contents"][0]["text"]
        .as_str()
        .unwrap()
        .contains("trust.jsonld"));
    assert!(responses[7]["result"]["contents"][0]["text"]
        .as_str()
        .unwrap()
        .contains("\"valid\": true"));

    // MCP client config generator for all 4 clients
    for client in ["claude", "cursor", "vscode", "antigravity"] {
        let cfg = generate_mcp_client_config(
            client,
            std::path::Path::new("axiom.exe"),
            &pol_dir,
            Some(&ledger_path),
        )
        .expect("generate client config");
        assert_eq!(cfg["client"], client);
    }

    // 2. MCP Streamable HTTP + Local Gate Studio HTTP live tests on ephemeral ports
    let rt = tokio::runtime::Runtime::new().unwrap();
    rt.block_on(async {
        let mcp_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let mcp_addr = mcp_listener.local_addr().unwrap();
        let mcp_engine = Arc::clone(&engine);
        let mcp_task = tokio::spawn(async move {
            let _ = serve_mcp_http_with_listener(
                mcp_engine,
                mcp_listener,
                Some("secret-bearer-token-99".into()),
            )
            .await;
        });

        let studio_listener = tokio::net::TcpListener::bind("127.0.0.1:0").await.unwrap();
        let studio_addr = studio_listener.local_addr().unwrap();
        let studio_engine = Arc::clone(&engine);
        let studio_task = tokio::spawn(async move {
            let _ = serve_studio_with_listener(studio_engine, studio_listener, None).await;
        });

        let lic_token = mint_license(
            &ProLicensePayload {
                version: 1,
                license_id: "lic_studio_test".into(),
                tier: "pro_all".into(),
                holder_email_hash: hash_holder_email("studio@test.dev"),
                issued_at_ms: 1_767_225_600_000,
                expires_at_ms: None,
                whop_membership_id: "mem_studio_01".into(),
            },
            &lic_kp,
        )
        .unwrap();

        tokio::task::spawn_blocking(move || {
            // MCP HTTP checks
            let (st_h, body_h) = raw_http_request(mcp_addr, "GET", "/mcp/health", &[], "");
            assert_eq!(st_h, 200);
            assert!(body_h.contains("axiom-gate-mcp"));

            let (st_unauth, _) = raw_http_request(
                mcp_addr,
                "POST",
                "/mcp",
                &[("Content-Type", "application/json")],
                r#"{"jsonrpc":"2.0","id":1,"method":"ping"}"#,
            );
            assert_eq!(st_unauth, 401);

            let (st_ok, body_ok) = raw_http_request(
                mcp_addr,
                "POST",
                "/mcp",
                &[
                    ("Content-Type", "application/json"),
                    ("Authorization", "Bearer secret-bearer-token-99"),
                ],
                r#"{"jsonrpc":"2.0","id":9,"method":"tools/list"}"#,
            );
            assert_eq!(st_ok, 200);
            let parsed_ok: serde_json::Value = serde_json::from_str(&body_ok).unwrap();
            assert_eq!(parsed_ok["result"]["tools"][0]["name"], "secret_safe_reader");

            // Studio API checks
            let (st_sh, body_sh) = raw_http_request(studio_addr, "GET", "/api/health", &[], "");
            assert_eq!(st_sh, 200);
            let sh: serde_json::Value = serde_json::from_str(&body_sh).unwrap();
            assert_eq!(sh["ok"], true);
            assert_eq!(sh["tools_count"], 1);

            let (st_tools, body_tools) = raw_http_request(studio_addr, "GET", "/api/tools", &[], "");
            assert_eq!(st_tools, 200);
            let tools_v: serde_json::Value = serde_json::from_str(&body_tools).unwrap();
            assert_eq!(tools_v["tools"][0]["secret_bindings"][0]["env_present"], false);

            let (st_sc, body_sc) =
                raw_http_request(studio_addr, "GET", "/api/arena/scenarios", &[], "");
            assert_eq!(st_sc, 200);
            let sc_v: serde_json::Value = serde_json::from_str(&body_sc).unwrap();
            assert_eq!(sc_v["count"], 10);

            let (st_au, body_au) =
                raw_http_request(studio_addr, "GET", "/api/audit/verify", &[], "");
            assert_eq!(st_au, 200);
            let au_v: serde_json::Value = serde_json::from_str(&body_au).unwrap();
            assert_eq!(au_v["report"]["valid"], true);
            assert_eq!(au_v["report"]["total_entries"], 2);

            let (st_exp, body_exp) =
                raw_http_request(studio_addr, "GET", "/api/audit/export?format=html", &[], "");
            assert_eq!(st_exp, 200);
            assert!(body_exp.contains("CHAIN VERIFIED"));

            let act_body = serde_json::json!({ "token": lic_token }).to_string();
            let (st_act, body_act) = raw_http_request(
                studio_addr,
                "POST",
                "/api/license/activate",
                &[("Content-Type", "application/json")],
                &act_body,
            );
            assert_eq!(st_act, 200);
            let act_v: serde_json::Value = serde_json::from_str(&body_act).unwrap();
            assert_eq!(act_v["license"]["active"], true);
            assert_eq!(act_v["license"]["payload"]["tier"], "pro_all");

            let (st_cfg, body_cfg) =
                raw_http_request(studio_addr, "GET", "/api/mcp/config?client=cursor", &[], "");
            assert_eq!(st_cfg, 200);
            assert!(body_cfg.contains("mcpServers"));

            let (st_root, body_root) = raw_http_request(studio_addr, "GET", "/", &[], "");
            assert_eq!(st_root, 200);
            assert!(body_root.contains("AXIOM Gate"));
        })
        .await
        .unwrap();

        mcp_task.abort();
        studio_task.abort();
    });

    let _ = fs::remove_dir_all(&tmp);
}

#[test]
fn test_stage1_pinned_args_host_risk_ledger_and_stripe_form_encoded_wire() {
    use std::collections::BTreeMap;
    use std::net::TcpListener;
    use std::sync::mpsc;
    use std::time::Duration;

    let tmp = unique_temp_dir("stage1_hardening");
    let jail_dir = tmp.join("jail");
    let pol_dir = tmp.join("policies");
    fs::create_dir_all(&jail_dir).unwrap();
    fs::create_dir_all(&pol_dir).unwrap();

    // Seed jailed host-managed risk state file (initially below drawdown limit)
    let risk_state_path = jail_dir.join("quant_risk_state.json");
    fs::write(&risk_state_path, "{\"daily_loss_usd_cents\": 1500}\n").unwrap();

    // Spawn a real loopback HTTP echo server capturing exact Content-Type & form-encoded body
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let echo_addr = listener.local_addr().unwrap();
    let (tx, rx) = mpsc::channel::<String>();
    let srv_handle = std::thread::spawn(move || {
        if let Ok((mut stream, _)) = listener.accept() {
            let _ = stream.set_read_timeout(Some(Duration::from_secs(3)));
            let mut acc = Vec::new();
            let mut buf = [0u8; 2048];
            let mut expected_total: Option<usize> = None;
            loop {
                match stream.read(&mut buf) {
                    Ok(0) | Err(_) => break,
                    Ok(n) => {
                        acc.extend_from_slice(&buf[..n]);
                        if expected_total.is_none() {
                            if let Some(pos) = acc.windows(4).position(|w| w == b"\r\n\r\n") {
                                let hdr = String::from_utf8_lossy(&acc[..pos]);
                                let cl = hdr
                                    .lines()
                                    .find_map(|l| {
                                        l.to_ascii_lowercase()
                                            .strip_prefix("content-length:")
                                            .and_then(|v| v.trim().parse::<usize>().ok())
                                    })
                                    .unwrap_or(0);
                                expected_total = Some(pos + 4 + cl);
                            }
                        }
                        if let Some(tot) = expected_total {
                            if acc.len() >= tot {
                                break;
                            }
                        }
                    }
                }
            }
            let _ = tx.send(String::from_utf8_lossy(&acc).to_string());
            let resp = "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: 11\r\nConnection: close\r\n\r\n{\"ok\":true}";
            let _ = stream.write_all(resp.as_bytes());
            let _ = stream.flush();
            let _ = stream.shutdown(std::net::Shutdown::Write);
            let _ = stream.read(&mut buf);
        }
    });

    let ws_root = find_workspace_root(&tmp);
    let refund_src = ws_root.join("projects/axiom_gate/tools/core/capped_refund_guard.axiom");
    let quant_src = ws_root.join("projects/axiom_gate/tools/pro_quant/quant_order_guard.axiom");
    let org_kp = GateKeypair::generate().unwrap();
    let lic_kp = GateKeypair::generate().unwrap();

    // 1. Sign `capped_refund_guard` with host-pinned ceiling/URL/journal + Stripe form Content-Type
    let billing_url = format!("http://{echo_addr}/v1/refunds");
    let mut refund_pins = BTreeMap::new();
    refund_pins.insert("max_refund_cents".into(), serde_json::json!(50_000u64));
    refund_pins.insert("billing_url".into(), serde_json::json!(billing_url));
    refund_pins.insert("journal_path".into(), serde_json::json!("refunds.jsonl"));
    let refund_signed = sign_tool_bundle(
        &refund_src,
        GatePolicyDraft {
            tool_name: Some("capped_refund_guard".into()),
            pack_tier: Some(PackTier::Core),
            entry_function: Some("process_refund".into()),
            sandbox: GateSandboxSpec {
                allow_dirs: vec![jail_dir.to_string_lossy().to_string()],
                allow_routes: vec![AllowedHttpRoute::new(
                    "http",
                    "POST",
                    echo_addr.to_string(),
                    "/v1/refunds",
                )
                .with_content_type("application/x-www-form-urlencoded")],
                block_private_ips: false,
                ..Default::default()
            },
            pinned_args: refund_pins,
            ..Default::default()
        },
        &org_kp,
        &pol_dir,
        std::slice::from_ref(&ws_root),
    )
    .expect("sign pinned capped_refund_guard");

    // Verify LLM schema exposes ONLY `order_id` and `amount_cents`!
    let refund_props = refund_signed.policy.input_schema["properties"]
        .as_object()
        .unwrap();
    assert_eq!(refund_props.len(), 2);
    assert!(refund_props.contains_key("order_id"));
    assert!(refund_props.contains_key("amount_cents"));
    assert!(!refund_props.contains_key("max_refund_cents"));
    assert!(!refund_props.contains_key("billing_url"));
    assert!(!refund_props.contains_key("journal_path"));

    // 2. Sign `quant_order_guard` with signed `pinned_args` + jailed `host_state_args`
    let mut quant_pins = BTreeMap::new();
    quant_pins.insert("max_position_usd_cents".into(), serde_json::json!(500_000u64));
    quant_pins.insert("max_leverage_bps".into(), serde_json::json!(50_000u64));
    quant_pins.insert(
        "max_daily_drawdown_cents".into(),
        serde_json::json!(25_000u64),
    );
    quant_pins.insert(
        "exchange_url".into(),
        serde_json::json!("https://oms.example.internal/v1/orders"),
    );
    quant_pins.insert("journal_path".into(), serde_json::json!("trades.jsonl"));
    let mut quant_host_state = BTreeMap::new();
    quant_host_state.insert(
        "daily_loss_usd_cents".into(),
        HostStateArgSpec {
            path: "quant_risk_state.json".into(),
            format: HostStateFormat::U64Json,
            json_pointer: Some("/daily_loss_usd_cents".into()),
        },
    );
    let quant_signed = sign_tool_bundle(
        &quant_src,
        GatePolicyDraft {
            tool_name: Some("quant_order_guard".into()),
            pack_tier: Some(PackTier::ProQuant),
            entry_function: Some("submit_guarded_order".into()),
            sandbox: GateSandboxSpec {
                allow_dirs: vec![jail_dir.to_string_lossy().to_string()],
                allow_routes: vec![AllowedHttpRoute::new(
                    "https",
                    "POST",
                    "oms.example.internal:443",
                    "/v1/orders",
                )],
                block_private_ips: true,
                ..Default::default()
            },
            pinned_args: quant_pins,
            host_state_args: quant_host_state,
            ..Default::default()
        },
        &org_kp,
        &pol_dir,
        std::slice::from_ref(&ws_root),
    )
    .expect("sign pinned quant_order_guard");

    let quant_props = quant_signed.policy.input_schema["properties"]
        .as_object()
        .unwrap();
    assert_eq!(quant_props.len(), 4);
    assert!(!quant_props.contains_key("max_leverage_bps"));
    assert!(!quant_props.contains_key("daily_loss_usd_cents"));

    let lic_tok = mint_license(
        &ProLicensePayload {
            version: 1,
            license_id: "lic_stage1_test".into(),
            tier: "pro_quant".into(),
            holder_email_hash: hash_holder_email("desk@quant.io"),
            issued_at_ms: 1_767_225_600_000,
            expires_at_ms: None,
            whop_membership_id: "mem_stage1_01".into(),
        },
        &lic_kp,
    )
    .unwrap();

    let engine = GateEngine::new(GateEngineConfig {
        policy_dir: pol_dir.clone(),
        trusted_pubkeys: vec![org_kp.public_key_string()],
        license_pubkey: lic_kp.public_key_string(),
        license_token: Some(lic_tok),
        ledger_path: None,
        ledger_keypair: Some(org_kp.clone()),
        project_roots: vec![ws_root],
    })
    .unwrap();

    // Attack A: Prompt-injected LLM tries to override `max_refund_cents` -> Lock 4 fail-closed!
    let pin_override = engine.call_tool(
        "capped_refund_guard",
        serde_json::json!({
            "order_id": "ch_attack_01",
            "amount_cents": 9_999_900u64,
            "max_refund_cents": 99_999_999u64
        }),
        "test:injected-llm",
    );
    assert!(!pin_override.allowed);
    assert_eq!(pin_override.failed_lock, Some(4));
    assert_eq!(
        pin_override.diagnostic_code.as_deref(),
        Some("E0732_GATE_SCHEMA_INVALID")
    );
    assert!(pin_override
        .reason
        .as_deref()
        .unwrap_or("")
        .contains("Host-pinned policy parameter 'max_refund_cents'"));

    // Attack B: Prompt-injected LLM tries to spoof `daily_loss_usd_cents: 0` -> Lock 4 fail-closed!
    let state_override = engine.call_tool(
        "quant_order_guard",
        serde_json::json!({
            "symbol": "BTC-PERP",
            "side_code": 1u64,
            "notional_usd_cents": 50_000u64,
            "leverage_bps": 20_000u64,
            "daily_loss_usd_cents": 0u64
        }),
        "test:injected-llm",
    );
    assert!(!state_override.allowed);
    assert_eq!(state_override.failed_lock, Some(4));
    assert_eq!(
        state_override.diagnostic_code.as_deref(),
        Some("E0732_GATE_SCHEMA_INVALID")
    );

    // Attack C: Trip host-side daily drawdown file on disk -> tiny valid LLM order blocked with Err(2003)!
    fs::write(&risk_state_path, "{\"daily_loss_usd_cents\": 30000}\n").unwrap();
    let drawdown_blocked = engine.call_tool(
        "quant_order_guard",
        serde_json::json!({
            "symbol": "BTC-PERP",
            "side_code": 1u64,
            "notional_usd_cents": 10_000u64,
            "leverage_bps": 10_000u64
        }),
        "test:llm",
    );
    assert!(!drawdown_blocked.allowed);
    assert_eq!(drawdown_blocked.failed_lock, Some(5));
    assert_eq!(
        drawdown_blocked.diagnostic_code.as_deref(),
        Some("E0201_CONTRACT_POLICY_BLOCKED")
    );
    assert!(drawdown_blocked
        .reason
        .as_deref()
        .unwrap_or("")
        .contains("2003"));

    // Happy Path D: Valid bounded refund sends real `application/x-www-form-urlencoded` body on the wire!
    let ok_ref = engine.call_tool(
        "capped_refund_guard",
        serde_json::json!({
            "order_id": "ch_42&x=1",
            "amount_cents": 2500u64
        }),
        "test:agent",
    );
    assert!(ok_ref.allowed, "allowed refund failed: {ok_ref:?}");
    assert_eq!(ok_ref.data, serde_json::json!(2500u64));

    let raw_wire = rx.recv_timeout(Duration::from_secs(3)).unwrap();
    let lower_wire = raw_wire.to_ascii_lowercase();
    assert!(
        lower_wire.contains("content-type: application/x-www-form-urlencoded\r\n"),
        "Expected Stripe form-encoded Content-Type header, got:\n{raw_wire}"
    );
    assert!(
        raw_wire.contains("charge=ch_42%26x%3D1&amount=2500&metadata%5Baxiom_ts_ms%5D="),
        "Expected URL-encoded Stripe form body, got:\n{raw_wire}"
    );

    let _ = srv_handle.join();
    let _ = fs::remove_dir_all(&tmp);
}
