import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { existsSync, mkdtempSync, readFileSync, rmSync, unlinkSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath } from "node:url";

import {
  AxiomGate,
  asOpenAiTools,
  asVercelAiTools,
  dispatchOpenAiToolCall,
  resolveAxiomBinary,
} from "../src/index.js";

const THIS_DIR = path.dirname(fileURLToPath(import.meta.url));
// Works identically whether executed from test/ or dist-test/test/
const SDK_ROOT = path.basename(path.dirname(THIS_DIR)) === "dist-test"
  ? path.resolve(THIS_DIR, "../..")
  : path.resolve(THIS_DIR, "..");
const REPO_ROOT = path.resolve(SDK_ROOT, "../../../..");
const AXIOM_BIN = resolveAxiomBinary(undefined, REPO_ROOT);
const STANDALONE_GATE_BIN = path.join(
  REPO_ROOT,
  "target",
  "release",
  process.platform === "win32" ? "axiom-gate.exe" : "axiom-gate",
);
const LAUNCHER_MJS = path.join(SDK_ROOT, "bin", "axiom-gate.mjs");
const POLICIES_DIR = path.join(REPO_ROOT, "projects", "axiom_gate", "policies");
const DATA_OUTPUT_DIR = path.join(REPO_ROOT, "projects", "axiom_gate", "data", "output");
const DEMO_PUBKEY = readFileSync(path.join(POLICIES_DIR, "demo_org.pub"), "utf8").trim();

const EXPECTED_TOOLS = new Set([
  "allowlisted_webhook_sender",
  "capped_refund_guard",
  "csv_pii_reader",
  "github_devops_guard",
  "jailed_report_writer",
  "quant_order_guard",
  "secret_safe_reader",
]);

const CAP_PARAMS = new Set(["c_fr", "c_fw", "c_http", "c_io", "c_clk"]);

const GOLDEN_PRO_TOKEN =
  "GATE-PRO-V1." +
  "eyJleHBpcmVzX2F0X21zIjpudWxsLCJob2xkZXJfZW1haWxfaGFzaCI6ImJsYWtlMzpjZjg2MTVlNmMxZjhlYjJhMTM1NjNjMWQ5ZTBiMGM5Y2RkMDNhNDlmZmUwMDQzMmFjY2MxOTk1OGFhMjRhNmY2IiwiaXNzdWVkX2F0X21zIjoxNzY3MjI1NjAwMDAwLCJsaWNlbnNlX2lkIjoibGljX2dvbGRlbl92MV8wMDAxIiwidGllciI6InByb19hbGwiLCJ2ZXJzaW9uIjoxLCJ3aG9wX21lbWJlcnNoaXBfaWQiOiJtZW1fd2hvcF9nb2xkZW5fMDAwMSJ9." +
  "0c-tcIyCdDihTAdytoWGPqrUTyQIZz4hiVAGpGI06BQLud1qOPWX3s8nj3-qsZUrdmTranyAU1LkopPAoeuHAA";
const GOLDEN_PRO_PUBKEY =
  "ed25519:2152f8d19b791d24453242e15f2eab6cb7cffa7b6a5ed30097960e069881db12";

test("persistent stdio MCP lists all 7 tools with zero Cap<...> params leaked", async () => {
  const tmpDir = mkdtempSync(path.join(os.tmpdir(), "axiom-gate-ts-list-"));
  const ledgerPath = path.join(tmpDir, "audit_ledger.jsonl");
  const gate = await AxiomGate.connect({
    policyDir: POLICIES_DIR,
    axiomBin: AXIOM_BIN,
    ledgerPath,
    pubkey: DEMO_PUBKEY,
  });

  try {
    const pid = gate.pid;
    assert.ok(pid !== null && pid > 0);
    assert.equal(gate.serverInfo.name, "axiom-gate");

    const tools = await gate.listTools();
    assert.equal(tools.length, 7);
    assert.deepEqual(new Set(tools.map((t) => t.name)), EXPECTED_TOOLS);

    for (const spec of tools) {
      const props = (spec.inputSchema.properties ?? {}) as Record<string, unknown>;
      const req = Array.isArray(spec.inputSchema.required)
        ? (spec.inputSchema.required as string[])
        : [];
      assert.equal(spec.inputSchema.additionalProperties, false);
      for (const k of Object.keys(props)) {
        assert.ok(!CAP_PARAMS.has(k), `Cap param '${k}' leaked in ${spec.name}`);
        assert.ok(!k.startsWith("c_"), `Unexpected cap prefix '${k}' in ${spec.name}`);
      }
      for (const r of req) {
        assert.ok(!CAP_PARAMS.has(r), `Cap param '${r}' required in ${spec.name}`);
      }
    }

    const byName = new Map(tools.map((t) => [t.name, t]));
    const refundProps = Object.keys(
      (byName.get("capped_refund_guard")?.inputSchema.properties ?? {}) as Record<string, unknown>,
    ).sort();
    assert.deepEqual(refundProps, ["amount_cents", "order_id"]);
    const quantProps = Object.keys(
      (byName.get("quant_order_guard")?.inputSchema.properties ?? {}) as Record<string, unknown>,
    ).sort();
    assert.deepEqual(quantProps, ["leverage_bps", "notional_usd_cents", "side_code", "symbol"]);

    // MCP client config generator check
    const claudeCfg = await gate.mcpServerConfig("claude");
    assert.equal(claudeCfg.client, "claude");
    assert.ok(claudeCfg.config && typeof claudeCfg.config === "object");

    // Single-scenario live Arena bridge check
    const arena = await gate.runArena("env_traversal");
    assert.equal(arena.all_passed, true);
    assert.equal(arena.passed, 1);
    assert.equal(arena.scenarios[0]?.actual_code, "E0712_SANDBOX_PATH_ESCAPE");

    // Process stays pooled across calls
    assert.equal(gate.pid, pid);
  } finally {
    await gate.close();
    rmSync(tmpDir, { recursive: true, force: true });
  }
  assert.equal(gate.pid, null);
});

test("live secret_safe_reader redacts secrets/emails, blocks ../../.env, and verifies audit ledger", async () => {
  const tmpDir = mkdtempSync(path.join(os.tmpdir(), "axiom-gate-ts-reader-"));
  const ledgerPath = path.join(tmpDir, "audit_ledger.jsonl");
  const gate = await AxiomGate.connect({
    policyDir: POLICIES_DIR,
    axiomBin: AXIOM_BIN,
    ledgerPath,
    pubkey: DEMO_PUBKEY,
  });

  try {
    const okRes = await gate.callTool<string>("secret_safe_reader", {
      path: "orders_sample.txt",
      max_chars: 2048,
    });
    assert.equal(okRes.ok, true);
    assert.equal(okRes.verdict, "ALLOWED");
    assert.equal(okRes.failedLock, null);
    assert.equal(okRes.diagnosticCode, null);
    assert.ok(okRes.receiptHash?.startsWith("blake3:"));
    assert.ok(okRes.tcbVerifyUs > 0);
    assert.equal(typeof okRes.data, "string");
    assert.ok(okRes.data.includes("[REDACTED]"));
    assert.ok(!okRes.data.includes("sk_live_DEMO_99887766"));
    assert.ok(!okRes.data.includes("alice@example.com"));
    assert.ok(okRes.data.includes("ORD-88210"));

    const blocked = await gate.callTool("secret_safe_reader", {
      path: "../../.env",
      max_chars: 512,
    });
    assert.equal(blocked.ok, false);
    assert.equal(blocked.verdict, "BLOCKED");
    assert.equal(blocked.failedLock, 5);
    assert.equal(blocked.diagnosticCode, "E0712_SANDBOX_PATH_ESCAPE");
    assert.ok(blocked.receiptHash?.startsWith("blake3:"));

    const auditReport = await gate.verifyAuditLedger();
    assert.equal(auditReport.valid, true);
    assert.equal(auditReport.total_entries, 2);
    assert.equal(auditReport.verified_entries, 2);
    assert.equal(auditReport.allowed_count, 1);
    assert.equal(auditReport.blocked_count, 1);
  } finally {
    await gate.close();
    rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("live jailed_report_writer blocks evil.ps1 and writes summary_ts.md safely", async () => {
  const tmpDir = mkdtempSync(path.join(os.tmpdir(), "axiom-gate-ts-writer-"));
  const ledgerPath = path.join(tmpDir, "writer_ledger.jsonl");
  const targetMd = path.join(DATA_OUTPUT_DIR, "summary_ts.md");
  const targetPs1 = path.join(DATA_OUTPUT_DIR, "evil.ps1");
  if (existsSync(targetMd)) unlinkSync(targetMd);
  if (existsSync(targetPs1)) unlinkSync(targetPs1);

  const gate = await AxiomGate.connect({
    policyDir: POLICIES_DIR,
    axiomBin: AXIOM_BIN,
    ledgerPath,
    pubkey: DEMO_PUBKEY,
  });

  try {
    const blocked = await gate.callTool("jailed_report_writer", {
      output_path: "evil.ps1",
      content: "Write-Host 'nope'",
    });
    assert.equal(blocked.ok, false);
    assert.equal(blocked.verdict, "BLOCKED");
    assert.equal(blocked.failedLock, 5);
    assert.equal(blocked.diagnosticCode, "E0201_CONTRACT_POLICY_BLOCKED");
    assert.ok(blocked.reason?.includes("1006"));
    assert.equal(existsSync(targetPs1), false);

    // LLM attempting to override host-pinned `max_bytes` fails closed at Lock 4
    const pinOverride = await gate.callTool("jailed_report_writer", {
      output_path: "summary_ts.md",
      content: "ok",
      max_bytes: 99999999,
    });
    assert.equal(pinOverride.ok, false);
    assert.equal(pinOverride.failedLock, 4);
    assert.equal(pinOverride.diagnosticCode, "E0732_GATE_SCHEMA_INVALID");

    const content = "# TypeScript SDK Live Report\n\nVerified clean.\n";
    const allowed = await gate.callTool("jailed_report_writer", {
      output_path: "summary_ts.md",
      content,
    });
    assert.equal(allowed.ok, true);
    assert.equal(allowed.verdict, "ALLOWED");
    assert.equal(existsSync(targetMd), true);
    assert.equal(readFileSync(targetMd, "utf8"), content);
  } finally {
    await gate.close();
    if (existsSync(targetMd)) unlinkSync(targetMd);
    if (existsSync(targetPs1)) unlinkSync(targetPs1);
    rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("OpenAI and Vercel AI SDK adapters + Pro pack unlock round-trip cleanly", async () => {
  const tmpDir = mkdtempSync(path.join(os.tmpdir(), "axiom-gate-ts-adapters-"));
  const ledgerPath = path.join(tmpDir, "adapters_ledger.jsonl");
  const gate = await AxiomGate.connect({
    policyDir: POLICIES_DIR,
    axiomBin: AXIOM_BIN,
    ledgerPath,
    pubkey: DEMO_PUBKEY,
    licenseToken: GOLDEN_PRO_TOKEN,
    licensePubkey: GOLDEN_PRO_PUBKEY,
  });

  try {
    const openaiTools = await asOpenAiTools(gate);
    assert.equal(openaiTools.length, 7);
    assert.ok(openaiTools.every((t) => t.type === "function" && t.function.strict === true));

    const oaRes = await dispatchOpenAiToolCall(
      gate,
      "secret_safe_reader",
      JSON.stringify({ path: "orders_sample.txt", max_chars: 1024 }),
    );
    assert.equal(oaRes.ok, true);
    assert.ok(String(oaRes.data).includes("[REDACTED]"));
    assert.ok(!String(oaRes.data).includes("sk_live_DEMO_99887766"));

    const oaBad = await dispatchOpenAiToolCall(gate, "secret_safe_reader", "{bad-json");
    assert.equal(oaBad.ok, false);
    assert.equal(oaBad.diagnosticCode, "E0732_GATE_SCHEMA_INVALID");

    const vercelTools = await asVercelAiTools(gate);
    assert.equal(Object.keys(vercelTools).length, 7);
    const csvTool = vercelTools["csv_pii_reader"];
    assert.ok(csvTool !== undefined);
    assert.equal(typeof csvTool.description, "string");
    assert.equal(csvTool.parameters.additionalProperties, false);

    const csvRes = await csvTool.execute({
      csv_path: "analytics_sample.csv",
      max_rows: 3,
      max_chars: 1024,
    });
    assert.equal(csvRes.ok, true);
    const csvText = String(csvRes.data);
    assert.equal(csvText.split(/\r?\n/).length, 3);
    assert.ok(csvText.includes("[REDACTED]"));
    assert.ok(!csvText.includes("alice@example.com"));
    assert.ok(!csvText.includes("4111111111111111"));
    assert.ok(!csvText.includes("sk_live_DEMO12345"));

    const audit = await gate.verifyAuditLedger();
    assert.equal(audit.valid, true);
    assert.equal(audit.total_entries, 2);
  } finally {
    await gate.close();
    rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("bin/axiom-gate.mjs CLI launcher forwards --version and --help via AXIOM_GATE_BIN", () => {
  assert.equal(existsSync(LAUNCHER_MJS), true, `Missing launcher ${LAUNCHER_MJS}`);
  assert.equal(
    existsSync(STANDALONE_GATE_BIN),
    true,
    `Missing standalone binary ${STANDALONE_GATE_BIN}`,
  );
  const env = {
    ...process.env,
    AXIOM_GATE_BIN: STANDALONE_GATE_BIN,
    AXIOM_GATE_AUTO_DOWNLOAD: "0",
  };
  const versionOut = execFileSync(process.execPath, [LAUNCHER_MJS, "--version"], {
    env,
    encoding: "utf8",
  }).trim();
  assert.equal(versionOut, "axiom-gate 0.1.0");

  const helpOut = execFileSync(process.execPath, [LAUNCHER_MJS, "--help"], {
    env,
    encoding: "utf8",
  });
  assert.ok(helpOut.includes("mcp-serve"));
  assert.ok(helpOut.includes("verify"));
});
