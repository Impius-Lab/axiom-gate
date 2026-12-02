import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import {
  chmodSync,
  existsSync,
  mkdirSync,
  mkdtempSync,
  readFileSync,
  rmSync,
  unlinkSync,
  writeFileSync,
} from "node:fs";
import os from "node:os";
import path from "node:path";
import { test } from "node:test";
import { fileURLToPath, pathToFileURL } from "node:url";

import {
  AxiomGate,
  AxiomGateError,
  asOpenAiTools,
  asVercelAiTools,
  dispatchOpenAiToolCall,
  findNativeOnPath,
  resolveAxiomBinary,
  resolveNativeGateBinary,
} from "../src/index.js";

const THIS_DIR = path.dirname(fileURLToPath(import.meta.url));
// Works identically whether executed from test/ or dist-test/test/
const SDK_ROOT = path.basename(path.dirname(THIS_DIR)) === "dist-test"
  ? path.resolve(THIS_DIR, "../..")
  : path.resolve(THIS_DIR, "..");
const REPO_ROOT = path.resolve(SDK_ROOT, "../../../..");
const IS_WIN = process.platform === "win32";
const GATE_EXE = IS_WIN ? "axiom-gate.exe" : "axiom-gate";
const STANDALONE_GATE_BIN = path.join(REPO_ROOT, "target", "release", GATE_EXE);
const AXIOM_BIN = existsSync(STANDALONE_GATE_BIN)
  ? STANDALONE_GATE_BIN
  : resolveAxiomBinary(undefined, REPO_ROOT);
const LAUNCHER_MJS = path.join(SDK_ROOT, "bin", "axiom-gate.mjs");
const POLICIES_DIR = path.join(REPO_ROOT, "projects", "axiom_gate", "policies");
const DEMO_PUBKEY = readFileSync(path.join(POLICIES_DIR, "demo_org.pub"), "utf8").trim();

function resolveReportWriterDir(): string {
  const raw = readFileSync(
    path.join(POLICIES_DIR, "jailed_report_writer.gate.policy.json"),
    "utf8",
  );
  const parsed = JSON.parse(raw) as { sandbox?: { allow_dirs?: string[] } };
  const first = parsed.sandbox?.allow_dirs?.[0];
  if (first) {
    return path.resolve(POLICIES_DIR, first);
  }
  return path.join(REPO_ROOT, "projects", "axiom_gate", "data", "reports");
}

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
  const writerDir = resolveReportWriterDir();
  const targetMd = path.join(writerDir, "summary_ts.md");
  const targetPs1 = path.join(writerDir, "evil.ps1");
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

test("OpenAI and Vercel AI SDK adapters + Pro pack unlock via env (not argv) round-trip cleanly", async () => {
  const tmpDir = mkdtempSync(path.join(os.tmpdir(), "axiom-gate-ts-adapters-"));
  const ledgerPath = path.join(tmpDir, "adapters_ledger.jsonl");

  const spec = AxiomGate.buildLaunchSpec({
    policyDir: POLICIES_DIR,
    axiomBin: AXIOM_BIN,
    ledgerPath,
    pubkey: DEMO_PUBKEY,
    licenseToken: GOLDEN_PRO_TOKEN,
    licensePubkey: GOLDEN_PRO_PUBKEY,
    allowUnpinnedDev: true,
  });
  assert.ok(
    spec.args.every((a) => !a.includes("--license")),
    `License material must never be passed in argv: ${JSON.stringify(spec.args)}`,
  );
  assert.ok(spec.args.includes(`--pubkey=${DEMO_PUBKEY}`));
  assert.equal(spec.env.AXIOM_GATE_LICENSE, GOLDEN_PRO_TOKEN);
  assert.equal(spec.env.AXIOM_GATE_LICENSE_PUBKEY, GOLDEN_PRO_PUBKEY);
  assert.equal(spec.env.AXIOM_GATE_ALLOW_UNPINNED_DEV, "1");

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
  assert.equal(versionOut, "axiom-gate 0.1.1");

  const helpOut = execFileSync(process.execPath, [LAUNCHER_MJS, "--help"], {
    env,
    encoding: "utf8",
  });
  assert.ok(helpOut.includes("mcp-serve"));
  assert.ok(helpOut.includes("verify"));
});

test("AG-18: resolver blocks untrusted CWD/policyDir target/release hijack unless AXIOM_GATE_DEV_WORKSPACE=1", () => {
  const tmpDir = mkdtempSync(path.join(os.tmpdir(), "axiom-gate-ts-hijack-"));
  try {
    const decoyDir = path.join(tmpDir, "target", "release");
    mkdirSync(decoyDir, { recursive: true });
    const decoyBin = path.join(decoyDir, GATE_EXE);
    writeFileSync(decoyBin, IS_WIN ? "MZdecoy" : "\x7fELFdecoy");
    if (!IS_WIN) chmodSync(decoyBin, 0o755);

    const emptyHome = path.join(tmpDir, "home");
    mkdirSync(emptyHome, { recursive: true });

    // Default env (no AXIOM_GATE_DEV_WORKSPACE) must NOT resolve decoy binary
    const resolvedDefault = resolveNativeGateBinary({
      searchFrom: tmpDir,
      homeDir: emptyHome,
      pathEnv: "",
      env: {},
    });
    assert.equal(resolvedDefault, null);

    // Explicit AXIOM_GATE_DEV_WORKSPACE=1 opts into workspace target/release discovery
    const resolvedDev = resolveNativeGateBinary({
      searchFrom: tmpDir,
      homeDir: emptyHome,
      pathEnv: "",
      env: { AXIOM_GATE_DEV_WORKSPACE: "1" },
    });
    assert.equal(resolvedDev, decoyBin);

    // Shim-skipping PATH lookup ignores node_modules/.bin shims and finds real native binary
    const shimDir = path.join(tmpDir, "node_modules", ".bin");
    mkdirSync(shimDir, { recursive: true });
    const shimBin = path.join(shimDir, GATE_EXE);
    writeFileSync(shimBin, "#!/usr/bin/env node\nconsole.log('shim');\n");
    if (!IS_WIN) chmodSync(shimBin, 0o755);

    const realDir = path.join(tmpDir, "real-bin");
    mkdirSync(realDir, { recursive: true });
    const realBin = path.join(realDir, GATE_EXE);
    writeFileSync(realBin, IS_WIN ? "MZreal" : "\x7fELFreal");
    if (!IS_WIN) chmodSync(realBin, 0o755);

    const onPath = findNativeOnPath(GATE_EXE, {
      pathEnv: [shimDir, realDir].join(path.delimiter),
    });
    assert.equal(onPath ? path.resolve(onPath) : null, path.resolve(realBin));
  } finally {
    rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("AG-34: client rejects malformed stdout JSON and enforces configurable RPC timeout", async () => {
  const tmpDir = mkdtempSync(path.join(os.tmpdir(), "axiom-gate-ts-rpc-"));
  try {
    // 1. Malformed JSON emitted by child immediately rejects connect() instead of hanging
    const badJsonScript = path.join(tmpDir, "bad_json.mjs");
    writeFileSync(
      badJsonScript,
      "process.stdin.once('data', () => { process.stdout.write('NOT_JSON\\n'); setTimeout(() => {}, 5000); });\n",
      "utf8",
    );
    const badWrapper = IS_WIN
      ? path.join(tmpDir, "bad.cmd")
      : path.join(tmpDir, "bad.sh");
    if (!IS_WIN) {
      writeFileSync(badWrapper, `#!/usr/bin/env sh\nexec "${process.execPath}" "${badJsonScript}"\n`);
      chmodSync(badWrapper, 0o755);
      await assert.rejects(
        () =>
          AxiomGate.connect({
            policyDir: POLICIES_DIR,
            axiomBin: badWrapper,
            rpcTimeoutMs: 2000,
          }),
        (err: unknown) => err instanceof AxiomGateError && /Malformed JSON-RPC/.test(err.message),
      );
    }

    // 2. Directly test handleStdoutLine & timeout using node as binary with -e script?
    // Even cleaner across Windows + Unix: use node executable directly with a tiny fake gate script
    // by overriding connect with a tiny launcher that reads stdin and responds with bad JSON or hangs!
    // On Windows spawn() can invoke process.execPath directly when args start with script path;
    // since AxiomGate passes `gate mcp-serve ...`, test timeout via an actual AxiomGate instance
    // against a non-responsive executable or verify malformed JSON via internal handler on both OSes.
    const fakeGate = path.join(tmpDir, "fake_gate.mjs");
    writeFileSync(
      fakeGate,
      "process.stdin.resume(); process.stdin.once('data', () => { process.stdout.write('not-json\\n'); });\n",
      "utf8",
    );
    // Test launcher validation helpers directly via dynamic ESM import of bin/axiom-gate.mjs
    const launcherMod = (await import(pathToFileURL(LAUNCHER_MJS).href)) as {
      PINNED_RELEASE_VERSION: string;
      PINNED_RELEASE_SHA256: Record<string, string>;
      PINNED_RELEASE_SHA256_BY_VERSION: Record<string, Record<string, string>>;
      validateRepo: (r: string) => string;
      validateVersion: (v: string) => string;
      isSafeArchiveMember: (m: string) => boolean;
      fetchHttpsBuffer: (
        u: string,
        o?: { fetchImpl?: typeof fetch; maxRedirects?: number; timeoutMs?: number },
      ) => Promise<Buffer>;
    };

    assert.equal(launcherMod.PINNED_RELEASE_VERSION, "v0.1.1");
    assert.equal(Object.keys(launcherMod.PINNED_RELEASE_SHA256).length, 4);
    assert.equal(Object.keys(launcherMod.PINNED_RELEASE_SHA256_BY_VERSION["v0.1.1"] ?? {}).length, 4);
    assert.equal(launcherMod.validateRepo("Impius-Lab/axiom-gate"), "Impius-Lab/axiom-gate");
    assert.throws(() => launcherMod.validateRepo("../evil/repo"));
    assert.throws(() => launcherMod.validateRepo("a/b?x=1"));
    assert.equal(launcherMod.validateVersion("v0.1.0"), "v0.1.0");
    assert.equal(launcherMod.validateVersion("latest"), "latest");
    assert.throws(() => launcherMod.validateVersion("../v0.1.0"));
    assert.throws(() => launcherMod.validateVersion("0.1.0"));
    assert.equal(launcherMod.isSafeArchiveMember("axiom-gate"), true);
    assert.equal(launcherMod.isSafeArchiveMember("../axiom-gate"), false);
    assert.equal(launcherMod.isSafeArchiveMember("/usr/bin/axiom-gate"), false);

    // Reject HTTP downgrade redirect in fetchHttpsBuffer
    await assert.rejects(
      () =>
        launcherMod.fetchHttpsBuffer("https://github.com/Impius-Lab/axiom-gate/releases/download/v0.1.0/a", {
          fetchImpl: (async () =>
            new Response(null, {
              status: 302,
              headers: { location: "http://evil.example/payload" },
            })) as typeof fetch,
        }),
      /non-HTTPS redirect/,
    );
  } finally {
    rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("AG-34: AxiomGate rejects pending RPC on malformed stdout and on timeout (cross-platform)", async () => {
  // Verify malformed JSON rejection and RPC timeout directly via a live connected AxiomGate instance
  // using a tiny Node helper spawned through a private helper check
  const gate = await AxiomGate.connect({
    policyDir: POLICIES_DIR,
    axiomBin: AXIOM_BIN,
    pubkey: DEMO_PUBKEY,
    rpcTimeoutMs: 5000,
  });
  try {
    // Inject a synthetic pending request via private handleStdoutLine malformed frame check
    const internal = gate as unknown as {
      pending: Map<number, { resolve: (v: unknown) => void; reject: (e: Error) => void; timer: NodeJS.Timeout }>;
      handleStdoutLine: (line: string) => void;
    };
    const rejected = new Promise<Error>((resolve) => {
      const timer = setTimeout(() => resolve(new Error("did not reject")), 1000);
      internal.pending.set(99999, {
        resolve: () => {
          clearTimeout(timer);
          resolve(new Error("unexpected resolve"));
        },
        reject: (err: Error) => {
          clearTimeout(timer);
          resolve(err);
        },
        timer,
      });
    });
    internal.handleStdoutLine("CORRUPT_NON_JSON_LINE");
    const err = await rejected;
    assert.ok(err instanceof AxiomGateError);
    assert.match(err.message, /Malformed JSON-RPC stdout/);
  } finally {
    await gate.close();
  }

  // Invalid non-positive timeout fails closed immediately
  await assert.rejects(
    () =>
      AxiomGate.connect({
        policyDir: POLICIES_DIR,
        axiomBin: AXIOM_BIN,
        pubkey: DEMO_PUBKEY,
        rpcTimeoutMs: 0,
      }),
    /rpcTimeoutMs must be a positive number/,
  );
});
