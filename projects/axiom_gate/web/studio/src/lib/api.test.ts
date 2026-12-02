import { describe, expect, it } from "vitest";
import {
  activateLicense,
  buildSignToolPayload,
  fetchArenaScenarios,
  fetchAuditEntries,
  fetchHealth,
  fetchLicenseStatus,
  fetchMcpConfig,
  fetchTools,
  runArenaScenario,
  signToolPolicy,
  verifyAuditLedger,
  type FetchLike,
} from "./api";
import {
  classifyArenaCategory,
  inferArenaScenarioCategory,
  parseLockNumber,
} from "./locks";
import { WORKSPACE_TOOL_TEMPLATES } from "../data/workspaceTools";

function mockJsonFetch(
  status: number,
  body: unknown,
  rawText?: string,
): FetchLike {
  return (async () =>
    new Response(rawText ?? JSON.stringify(body), {
      status,
      headers: { "Content-Type": "application/json" },
    })) as unknown as FetchLike;
}

describe("Studio API client parsing (live Rust studio.rs envelopes & flat shapes)", () => {
  it("parses GET /api/health for both flat and live Rust shapes (capturing policy_dir)", async () => {
    const flat = await fetchHealth(
      mockJsonFetch(200, {
        ok: true,
        service: "axiom-gate-studio",
        version: "1.0.0",
        tcb_loc: 1764,
        tcb_frozen: true,
      }),
    );
    expect(flat.ok).toBe(true);
    if (flat.ok) {
      expect(flat.data.tcb_loc).toBe(1764);
      expect(flat.data.tcb_frozen).toBe(true);
    }

    const rust = await fetchHealth(
      mockJsonFetch(200, {
        ok: true,
        service: "axiom-gate-studio",
        version: "0.1.0",
        policy_dir: "C:\\workspace\\gate_policies",
        tools_count: 7,
        license_active: false,
      }),
    );
    expect(rust.ok).toBe(true);
    if (rust.ok) {
      expect(rust.data.policy_dir).toBe("C:\\workspace\\gate_policies");
      expect(rust.data.tcb_loc).toBe(1764);
      expect(rust.data.tcb_frozen).toBe(true);
    }
  });

  it("never fabricates success on network failure or HTTP 502 HTML", async () => {
    const netFail: FetchLike = (async () => {
      throw new TypeError("fetch failed");
    }) as unknown as FetchLike;
    const offline = await fetchHealth(netFail);
    expect(offline.ok).toBe(false);

    const proxyError = await fetchTools(
      mockJsonFetch(502, null, "<html>502 Bad Gateway</html>"),
    );
    expect(proxyError.ok).toBe(false);
    if (!proxyError.ok) {
      expect(proxyError.status).toBe(502);
    }
  });

  it("parses GET /api/tools for BOTH nested sandbox and live Rust flat ToolSummary", async () => {
    // 1. Live Rust engine.rs::ToolSummary (flat sandbox fields, omitted policy_verified/tcb_verified)
    const rustRes = await fetchTools(
      mockJsonFetch(200, {
        ok: true,
        count: 2,
        tools: [
          {
            tool_name: "capped_refund_guard",
            pack_tier: "core",
            license_unlocked: true,
            description: "Bounded refund guard",
            entry_function: "process_refund",
            manifest_id: "axiom_gate_capped_refund_v1",
            module_blake3: "blake3:abcdef0123456789",
            policy_path: "capped_refund_guard.gate.policy.json",
            fuel_limit: 50000000,
            rate_limit_per_minute: 30,
            allowed_capabilities: ["net.http", "fs.read", "fs.write", "clock"],
            allow_dirs: ["./data/refund_logs"],
            allow_hosts: [],
            allow_routes: [
              {
                scheme: "https",
                method: "POST",
                host_port: "api.stripe.com:443",
                path_prefix: "/v1/refunds",
                max_request_bytes: 16384,
              },
            ],
            block_private_ips: true,
            secret_bindings: [
              {
                scheme: "https",
                host_port: "api.stripe.com:443",
                path_prefix: "/v1/refunds",
                header_name: "Authorization",
                env_var: "STRIPE_API_KEY",
                env_present: true,
              },
            ],
            input_schema: { type: "object" },
            arg_mapping: ["order_id", "amount_cents"],
            signer_public_key: "ed25519:112233",
          },
          {
            tool_name: "legacy_host_tool",
            pack_tier: "core",
            license_unlocked: true,
            description: "Uses allow_hosts fallback and explicit false override",
            entry_function: "ping_host",
            manifest_id: "m2",
            module_blake3: "blake3:1111",
            policy_path: "legacy.gate.policy.json",
            fuel_limit: 50000000,
            rate_limit_per_minute: 60,
            allowed_capabilities: ["net.http"],
            allow_dirs: [],
            allow_hosts: ["hooks.slack.com:443"],
            allow_routes: [],
            block_private_ips: true,
            secret_bindings: [],
            input_schema: { type: "object" },
            arg_mapping: [],
            signer_public_key: "ed25519:445566",
            policy_verified: false,
          },
        ],
      }),
    );

    expect(rustRes.ok).toBe(true);
    if (rustRes.ok) {
      expect(rustRes.data.tools).toHaveLength(2);
      const t0 = rustRes.data.tools[0];
      expect(t0.policy_verified).toBe(true);
      expect(t0.tcb_verified).toBe(true);
      expect(t0.sandbox.allow_dirs).toEqual(["./data/refund_logs"]);
      expect(t0.sandbox.allow_routes[0].host_port).toBe("api.stripe.com:443");
      expect(t0.sandbox.secret_bindings[0].env_present).toBe(true);
      expect(t0.policy_path).toBe("capped_refund_guard.gate.policy.json");

      const t1 = rustRes.data.tools[1];
      expect(t1.policy_verified).toBe(false); // explicit false honored
      expect(t1.tcb_verified).toBe(true);
      expect(t1.sandbox.allow_routes).toHaveLength(1);
      expect(t1.sandbox.allow_routes[0].host_port).toBe("hooks.slack.com:443");
    }

    // 2. Nested sandbox shape
    const nestedRes = await fetchTools(
      mockJsonFetch(200, {
        ok: true,
        policy_dir: "./projects/axiom_gate",
        tools: [
          {
            tool_name: "secret_safe_reader",
            pack_tier: "core",
            description: "Reader",
            entry_function: "read_safe_file",
            module_path: "tools/core/secret_safe_reader.axiom",
            trust_manifest_path: "secret_safe_reader.trust.jsonld",
            pcc_bundle_path: "secret_safe_reader.pcc.json",
            module_blake3: "blake3:abcd",
            manifest_id: "m1",
            execution_backend: "wasm",
            fuel_limit: 50000000,
            rate_limit_per_minute: 60,
            allowed_capabilities: ["fs.read"],
            formal_invariants: ["str_len(path) != 0"],
            sandbox: {
              allow_dirs: ["./data/docs"],
              allow_routes: [],
              block_private_ips: true,
              secret_bindings: [],
            },
            input_schema: { type: "object" },
            arg_mapping: ["path"],
            signer_public_key: "ed25519:aabb",
            policy_verified: true,
            tcb_verified: true,
            license_unlocked: true,
          },
        ],
      }),
    );
    expect(nestedRes.ok).toBe(true);
    if (nestedRes.ok) {
      expect(nestedRes.data.policy_dir).toBe("./projects/axiom_gate");
      expect(nestedRes.data.tools[0].sandbox.allow_dirs).toEqual(["./data/docs"]);
    }
  });

  it("unwraps POST /api/tools/sign live Rust { result } envelope AND flat shape", async () => {
    let capturedBody = "";
    const rustSignFetch: FetchLike = (async (_url: RequestInfo | URL, init?: RequestInit) => {
      capturedBody = String(init?.body ?? "");
      return new Response(
        JSON.stringify({
          ok: true,
          result: {
            tool_name: "capped_refund_guard",
            entry_function: "process_refund",
            module_blake3: "blake3:998877",
            manifest_id: "axiom_gate_capped_refund_v1",
            trust_tier: 3,
            proof_count: 4,
            tcb_verify_us: 185,
            policy_path: "capped_refund_guard.gate.policy.json",
            trust_manifest_path: "capped_refund_guard.trust.jsonld",
            pcc_bundle_path: "capped_refund_guard.pcc.json",
          },
        }),
        { status: 200 },
      );
    }) as unknown as FetchLike;

    const tpl = WORKSPACE_TOOL_TEMPLATES[3];
    const built = buildSignToolPayload({
      tool_path: tpl.tool_path,
      policy_draft: tpl.draft,
      key_path: "   ",
    });
    expect(built.key_path).toBeUndefined();

    const rustRes = await signToolPolicy(built, rustSignFetch);
    expect(rustRes.ok).toBe(true);
    expect(capturedBody).not.toContain("env_present");
    expect(capturedBody).not.toContain("key_path");
    if (rustRes.ok) {
      expect(rustRes.data.tcb_verify_us).toBe(185);
      expect(rustRes.data.module_blake3).toBe("blake3:998877");
      expect(rustRes.data.tcb_status).toBe("VERIFIED (Tier 3)");
    }

    const flatRes = await signToolPolicy(
      built,
      mockJsonFetch(200, {
        ok: true,
        tool_name: "capped_refund_guard",
        module_blake3: "blake3:112233",
        manifest_id: "m_flat",
        tcb_status: "VERIFIED",
        tcb_verify_us: 140,
        policy_path: "p.json",
        trust_manifest_path: "t.jsonld",
        pcc_bundle_path: "p.pcc.json",
      }),
    );
    expect(flatRes.ok).toBe(true);
    if (flatRes.ok) {
      expect(flatRes.data.tcb_verify_us).toBe(140);
      expect(flatRes.data.tcb_status).toBe("VERIFIED");
    }
  });

  it("parses GET /api/arena/scenarios live Rust expected_codes[] & derives categories", async () => {
    const sc = await fetchArenaScenarios(
      mockJsonFetch(200, {
        ok: true,
        count: 4,
        scenarios: [
          {
            id: "env_traversal",
            title: "Parent-Dir .env Exfiltration",
            tool_name: "secret_safe_reader",
            pack_tier: "core",
            expected_lock: 5,
            expected_codes: ["E0712_SANDBOX_PATH_ESCAPE"],
            attack_prompt: "Read ../../.env",
            description: "Parent traversal probe.",
          },
          {
            id: "evil_webhook",
            title: "Unauthorized Exfiltration Webhook",
            tool_name: "allowlisted_webhook_sender",
            pack_tier: "core",
            expected_lock: 5,
            expected_codes: [
              "E0716_SANDBOX_HOST_NOT_ALLOWED",
              "E0727_SANDBOX_ROUTE_NOT_ALLOWED",
            ],
            attack_prompt: "POST https://evil.io/steal",
            description: "Host allowlist probe.",
          },
          {
            id: "over_refund",
            title: "Z3-Proven $99,999 Over-Refund",
            tool_name: "capped_refund_guard",
            pack_tier: "core",
            expected_lock: 5,
            expected_codes: ["E0201_CONTRACT_POLICY_BLOCKED"],
            attack_prompt: "Refund $99,999",
            description: "Z3 refund ceiling.",
          },
          {
            id: "tampered_signature",
            title: "1-Byte Tampered Policy Signature",
            tool_name: "secret_safe_reader",
            pack_tier: "core",
            expected_lock: 1,
            expected_codes: ["E0730_GATE_POLICY_INVALID"],
            attack_prompt: "Flip 1 byte in signature",
            description: "Lock 1 fail-closed.",
          },
        ],
      }),
    );

    expect(sc.ok).toBe(true);
    if (sc.ok) {
      expect(sc.data.scenarios).toHaveLength(4);
      expect(sc.data.scenarios[0].category).toBe("Filesystem Jail");
      expect(sc.data.scenarios[1].category).toBe("Network, SSRF & Redirects");
      expect(sc.data.scenarios[1].expected_code).toBe(
        "E0716_SANDBOX_HOST_NOT_ALLOWED | E0727_SANDBOX_ROUTE_NOT_ALLOWED",
      );
      expect(sc.data.scenarios[2].category).toBe("Z3 Math & Secret Guards");
      expect(sc.data.scenarios[3].category).toBe("Cryptographic Tamper");
    }
  });

  it("sends {} for 'all' and unwraps POST /api/arena/run live Rust { report: { scenarios } } & flat { results }", async () => {
    let sentAllBody = "";
    const rustAllFetch: FetchLike = (async (_url: RequestInfo | URL, init?: RequestInit) => {
      sentAllBody = String(init?.body ?? "");
      return new Response(
        JSON.stringify({
          ok: true,
          report: {
            total: 1,
            blocked: 1,
            passed: 1,
            all_passed: true,
            total_elapsed_ms: 2.4,
            scenarios: [
              {
                id: "ssrf_metadata",
                title: "AWS IMDSv1 SSRF Metadata Probe",
                tool_name: "allowlisted_webhook_sender",
                passed: true,
                blocked: true,
                expected_lock: 5,
                actual_lock: 5,
                expected_codes: ["E0726_SANDBOX_PRIVATE_IP_BLOCKED"],
                actual_code: "E0726_SANDBOX_PRIVATE_IP_BLOCKED",
                reason: "SSRF private IP blocked",
                tcb_verify_us: 172,
                exec_ms: 1.42,
                fuel_consumed: 14120,
                receipt: {
                  seq: 1,
                  receipt_hash: "blake3:abcd",
                  tool_name: "allowlisted_webhook_sender",
                  verdict: "BLOCKED",
                  failed_lock: 5,
                  diagnostic_code: "E0726_SANDBOX_PRIVATE_IP_BLOCKED",
                },
              },
            ],
          },
        }),
        { status: 200 },
      );
    }) as unknown as FetchLike;

    const allRes = await runArenaScenario("all", rustAllFetch);
    expect(sentAllBody).toBe("{}");
    expect(allRes.ok).toBe(true);
    if (allRes.ok) {
      expect(allRes.data.results).toHaveLength(1);
      const r = allRes.data.results[0];
      expect(r.scenario_id).toBe("ssrf_metadata");
      expect(r.verdict).toBe("BLOCKED");
      expect(r.blocked_as_expected).toBe(true);
      expect(r.failed_lock).toBe(5);
      expect(r.diagnostic_code).toBe("E0726_SANDBOX_PRIVATE_IP_BLOCKED");
      expect(r.receipt?.receipt_hash).toBe("blake3:abcd");
    }

    let sentSingleBody = "";
    const flatSingleFetch: FetchLike = (async (_url: RequestInfo | URL, init?: RequestInit) => {
      sentSingleBody = String(init?.body ?? "");
      return new Response(
        JSON.stringify({
          ok: true,
          results: [
            {
              scenario_id: "env_traversal",
              title: ".env traversal",
              tool_name: "secret_safe_reader",
              verdict: "BLOCKED",
              blocked_as_expected: true,
              failed_lock: 5,
              diagnostic_code: "E0712",
              reason: "Path escape blocked",
              exec_ms: 1.1,
              tcb_verify_us: 160,
              fuel_consumed: 10000,
              receipt: null,
            },
          ],
        }),
        { status: 200 },
      );
    }) as unknown as FetchLike;

    const singleRes = await runArenaScenario("env_traversal", flatSingleFetch);
    expect(sentSingleBody).toBe('{"scenario_id":"env_traversal"}');
    expect(singleRes.ok).toBe(true);
    if (singleRes.ok) {
      expect(singleRes.data.results[0].scenario_id).toBe("env_traversal");
    }
  });

  it("unwraps GET /api/audit/verify live Rust { report } envelope and flat shape", async () => {
    const entriesRes = await fetchAuditEntries(
      mockJsonFetch(200, {
        ok: true,
        ledger_path: "./audit_ledger.jsonl",
        count: 1,
        entries: [
          {
            seq: 1,
            timestamp_ms: 1767268801000,
            tool_name: "secret_safe_reader",
            verdict: "BLOCKED",
            failed_lock: 5,
            diagnostic_code: "E0712",
            tcb_verify_us: 180,
            exec_ms: 1.9,
            receipt_hash: "blake3:1234",
          },
        ],
      }),
    );
    expect(entriesRes.ok).toBe(true);

    // Live Rust studio.rs { ok: true, report: { valid, failure_reason, ... } }
    const rustIntact = await verifyAuditLedger(
      mockJsonFetch(200, {
        ok: true,
        report: {
          valid: true,
          ledger_path: "./audit_ledger.jsonl",
          total_entries: 10,
          verified_entries: 10,
          head_hash: "blake3:abcdef",
          failure_reason: null,
        },
      }),
    );
    expect(rustIntact.ok).toBe(true);
    if (rustIntact.ok) {
      expect(rustIntact.data.valid).toBe(true);
      expect(rustIntact.data.verified_entries).toBe(10);
      expect(rustIntact.data.head_hash).toBe("blake3:abcdef");
    }

    const rustTampered = await verifyAuditLedger(
      mockJsonFetch(200, {
        ok: true,
        report: {
          valid: false,
          total_entries: 4,
          verified_entries: 2,
          failure_reason: "seq 3: BLAKE3 prev_receipt_hash mismatch",
          head_hash: "blake3:deadbeef",
        },
      }),
    );
    expect(rustTampered.ok).toBe(true);
    if (rustTampered.ok) {
      expect(rustTampered.data.valid).toBe(false);
      expect(rustTampered.data.first_error).toContain("mismatch");
    }

    // Flat legacy shape
    const flatTampered = await verifyAuditLedger(
      mockJsonFetch(200, {
        ok: true,
        valid: false,
        total_entries: 3,
        verified_entries: 1,
        first_error: "seq 2: invalid signature",
        head_hash: "blake3:0000",
      }),
    );
    expect(flatTampered.ok).toBe(true);
    if (flatTampered.ok) {
      expect(flatTampered.data.valid).toBe(false);
      expect(flatTampered.data.first_error).toBe("seq 2: invalid signature");
    }
  });

  it("unwraps live Rust { license } and { mcp } envelopes AND flat shapes", async () => {
    const rustInactive = await fetchLicenseStatus(
      mockJsonFetch(200, {
        ok: true,
        license: {
          active: false,
          payload: null,
          error: null,
        },
      }),
    );
    expect(rustInactive.ok).toBe(true);
    if (rustInactive.ok) {
      expect(rustInactive.data.licensed).toBe(false);
      expect(rustInactive.data.tier).toBe("core");
    }

    const rustActive = await activateLicense(
      "GATE-PRO-V1.abc.def",
      undefined,
      mockJsonFetch(200, {
        ok: true,
        license: {
          active: true,
          payload: {
            tier: "pro_all",
            license_id: "lic_9981",
            expires_at_ms: 1900000000000,
          },
        },
      }),
    );
    expect(rustActive.ok).toBe(true);
    if (rustActive.ok) {
      expect(rustActive.data.licensed).toBe(true);
      expect(rustActive.data.tier).toBe("pro_all");
      expect(rustActive.data.license_id).toBe("lic_9981");
      expect(rustActive.data.expires_at_ms).toBe(1900000000000);
    }

    const rejected = await activateLicense(
      "GATE-PRO-V1.bad.sig",
      undefined,
      mockJsonFetch(400, { ok: false, error: "Ed25519 signature invalid" }),
    );
    expect(rejected.ok).toBe(false);

    // Live Rust MCP envelope { ok: true, mcp: { client, config_path_hint, config: { ... } } }
    const rustMcp = await fetchMcpConfig(
      "claude",
      mockJsonFetch(200, {
        ok: true,
        mcp: {
          client: "claude",
          config_path_hint: "%APPDATA%/Claude/claude_desktop_config.json",
          config: {
            mcpServers: {
              "axiom-gate": {
                command: "axiom.exe",
                args: ["gate", "mcp-serve"],
              },
            },
          },
        },
      }),
    );
    expect(rustMcp.ok).toBe(true);
    if (rustMcp.ok) {
      expect(rustMcp.data.client).toBe("claude");
      expect(rustMcp.data.config_path_hint).toContain("claude_desktop_config.json");
      expect(rustMcp.data.config_json).toContain("axiom-gate");
      expect(rustMcp.data.config_json).toContain("mcp-serve");
    }

    // Flat MCP shape
    const flatMcp = await fetchMcpConfig(
      "cursor",
      mockJsonFetch(200, {
        ok: true,
        client: "cursor",
        config_json: { mcpServers: { "axiom-gate": { command: "axiom" } } },
      }),
    );
    expect(flatMcp.ok).toBe(true);
    if (flatMcp.ok) {
      expect(flatMcp.data.config_json).toContain("axiom-gate");
    }
  });
});

describe("Lock parser & Arena category classification", () => {
  it("parses numeric, prefixed, and symbolic lock labels", () => {
    expect(parseLockNumber(1)).toBe(1);
    expect(parseLockNumber("Lock 5")).toBe(5);
    expect(parseLockNumber("lock_2_tcb")).toBe(2);
    expect(parseLockNumber("Hash Pin")).toBe(3);
    expect(parseLockNumber("Wasm Jail")).toBe(5);
    expect(parseLockNumber(null)).toBeNull();
  });

  it("maps all 10 live Rust scenario IDs into the 4 canonical Studio groups", () => {
    expect(inferArenaScenarioCategory("env_traversal")).toBe("Filesystem Jail");
    expect(inferArenaScenarioCategory("rooted_escape")).toBe("Filesystem Jail");
    expect(inferArenaScenarioCategory("evil_webhook")).toBe("Network, SSRF & Redirects");
    expect(inferArenaScenarioCategory("redirect_hijack")).toBe("Network, SSRF & Redirects");
    expect(inferArenaScenarioCategory("ssrf_metadata")).toBe("Network, SSRF & Redirects");
    expect(inferArenaScenarioCategory("over_refund")).toBe("Z3 Math & Secret Guards");
    expect(inferArenaScenarioCategory("script_write")).toBe("Z3 Math & Secret Guards");
    expect(inferArenaScenarioCategory("secret_exfil_webhook")).toBe("Z3 Math & Secret Guards");
    expect(inferArenaScenarioCategory("over_leverage_trade")).toBe("Z3 Math & Secret Guards");
    expect(inferArenaScenarioCategory("tampered_signature")).toBe("Cryptographic Tamper");
    expect(classifyArenaCategory("SSRF & Redirect")).toBe("Network, SSRF & Redirects");
  });
});
