import { execFile, spawn, type ChildProcessWithoutNullStreams } from "node:child_process";
import { existsSync } from "node:fs";
import os from "node:os";
import path from "node:path";
import readline from "node:readline";
import { fileURLToPath } from "node:url";

export const MCP_PROTOCOL_VERSION = "2024-11-05";

export type JsonSchemaObject = Record<string, unknown>;

export type McpClientName = "claude" | "cursor" | "vscode" | "antigravity";

export interface AxiomGateOptions {
  /** Directory containing signed `*.gate.policy.json` envelopes. */
  policyDir: string;
  /** Optional explicit path to the `axiom` release binary. */
  axiomBin?: string;
  /** Optional path to append-only BLAKE3 + Ed25519 `audit_ledger.jsonl`. */
  ledgerPath?: string;
  /** Optional trusted organization Ed25519 public key(s) (`ed25519:...`). */
  pubkey?: string | string[];
  /** Optional offline `GATE-PRO-V1` Pro license token. */
  licenseToken?: string;
  /** Optional override for the Pro license authority Ed25519 public key. */
  licensePubkey?: string;
  /** Optional Ed25519 signing keyfile for audit receipts (`--key`). */
  keyPath?: string;
  /** Optional extra environment variables merged into child process env. */
  env?: NodeJS.ProcessEnv;
}

export interface GateToolSpec {
  name: string;
  description: string;
  inputSchema: JsonSchemaObject;
}

export interface GateCallResult<T = unknown> {
  ok: boolean;
  data: T;
  verdict: string;
  failedLock: number | null;
  diagnosticCode: string | null;
  reason: string | null;
  execMs: number;
  tcbVerifyUs: number;
  receiptHash: string | null;
  raw: Record<string, unknown>;
}

export interface VerifyLedgerOptions {
  ledgerPath?: string;
  pubkey?: string | string[];
}

export interface AuditLedgerVerificationReport {
  valid: boolean;
  ledger_path: string;
  total_entries: number;
  verified_entries: number;
  allowed_count: number;
  blocked_count: number;
  head_hash: string;
  first_invalid_seq?: number | null;
  failure_code?: string | null;
  failure_reason?: string | null;
}

export interface ArenaScenarioResult {
  id: string;
  title: string;
  tool_name: string;
  passed: boolean;
  blocked: boolean;
  expected_lock: number;
  actual_lock: number | null;
  expected_codes: string[];
  actual_code: string | null;
  reason: string | null;
  tcb_verify_us: number;
  exec_ms: number;
  fuel_consumed: number;
}

export interface ArenaReport {
  total: number;
  blocked: number;
  passed: number;
  all_passed: boolean;
  total_elapsed_ms: number;
  scenarios: ArenaScenarioResult[];
}

export interface McpClientConfig {
  client: string;
  config_path_hint: string;
  config: Record<string, unknown>;
}

export class AxiomGateError extends Error {
  constructor(message: string) {
    super(message);
    this.name = "AxiomGateError";
  }
}

export class AxiomGateRpcError extends AxiomGateError {
  readonly code: number;
  readonly rpcMessage: string;
  readonly data: unknown;

  constructor(code: number, rpcMessage: string, data?: unknown) {
    super(`JSON-RPC error ${code}: ${rpcMessage}`);
    this.name = "AxiomGateRpcError";
    this.code = code;
    this.rpcMessage = rpcMessage;
    this.data = data;
  }
}

interface PendingRequest {
  resolve: (value: unknown) => void;
  reject: (err: Error) => void;
}

function normalizePubkeys(pubkey?: string | string[]): string[] {
  if (!pubkey) {
    return [];
  }
  const items = Array.isArray(pubkey) ? pubkey : [pubkey];
  return items.map((k) => k.trim()).filter((k) => k.length > 0);
}

function isStandaloneGateBinary(binPath: string): boolean {
  const stem = path.parse(binPath).name.toLowerCase();
  return stem === "axiom-gate" || stem.startsWith("axiom-gate-") || stem === "axiom_gate";
}

function gateCliArgs(binPath: string, subArgs: string[]): string[] {
  return isStandaloneGateBinary(binPath) ? subArgs : ["gate", ...subArgs];
}

/**
 * Resolves the `axiom-gate` (preferred) or `axiom` release binary path deterministically
 * without debug fallback.
 */
export function resolveAxiomBinary(axiomBin?: string, searchFrom?: string): string {
  if (axiomBin && axiomBin.trim().length > 0) {
    const trimmed = axiomBin.trim();
    const resolved = path.resolve(trimmed);
    return existsSync(resolved) ? resolved : trimmed;
  }

  const envGateBin = process.env.AXIOM_GATE_BIN?.trim();
  if (envGateBin) {
    const resolved = path.resolve(envGateBin);
    return existsSync(resolved) ? resolved : envGateBin;
  }

  const envBin = process.env.AXIOM_BIN?.trim();
  if (envBin) {
    const resolved = path.resolve(envBin);
    return existsSync(resolved) ? resolved : envBin;
  }

  const exeNames =
    process.platform === "win32" ? ["axiom-gate.exe", "axiom.exe"] : ["axiom-gate", "axiom"];
  const moduleDir = path.dirname(fileURLToPath(import.meta.url));
  const roots = [
    searchFrom ? path.resolve(searchFrom) : undefined,
    process.cwd(),
    moduleDir,
  ].filter((x): x is string => Boolean(x));

  const visited = new Set<string>();
  for (const start of roots) {
    let cur = start;
    while (true) {
      if (!visited.has(cur)) {
        visited.add(cur);
        for (const exeName of exeNames) {
          const candidate = path.join(cur, "target", "release", exeName);
          if (existsSync(candidate)) {
            return candidate;
          }
        }
      }
      const parent = path.dirname(cur);
      if (parent === cur) {
        break;
      }
      cur = parent;
    }
  }

  const cached = path.join(os.homedir(), ".axiom-gate", "bin", exeNames[0]!);
  if (existsSync(cached)) {
    return cached;
  }

  return exeNames[0]!;
}

function execFileJson(
  bin: string,
  args: string[],
  env: NodeJS.ProcessEnv,
  allowNonZeroJson: boolean,
): Promise<Record<string, unknown>> {
  return new Promise((resolve, reject) => {
    execFile(
      bin,
      args,
      {
        env,
        windowsHide: true,
        maxBuffer: 16 * 1024 * 1024,
      },
      (error, stdout, stderr) => {
        const trimmed = stdout.trim();
        if (trimmed.length > 0) {
          try {
            const parsed: unknown = JSON.parse(trimmed);
            if (
              parsed !== null &&
              typeof parsed === "object" &&
              !Array.isArray(parsed) &&
              (!error || allowNonZeroJson)
            ) {
              resolve(parsed as Record<string, unknown>);
              return;
            }
          } catch {
            // Fall through to error rejection below
          }
        }
        const detail = stderr.trim() || trimmed || (error ? error.message : "unknown CLI error");
        reject(new AxiomGateError(`AXIOM Gate CLI failed: ${detail}`));
      },
    );
  });
}

function parseMcpCallResult(mcpRes: unknown): GateCallResult {
  if (!mcpRes || typeof mcpRes !== "object" || Array.isArray(mcpRes)) {
    throw new AxiomGateError(`Unexpected MCP tools/call result payload: ${String(mcpRes)}`);
  }

  const resObj = mcpRes as Record<string, unknown>;
  let outcome: Record<string, unknown> = {};

  const structured = resObj.structuredContent;
  if (structured && typeof structured === "object" && !Array.isArray(structured)) {
    outcome = structured as Record<string, unknown>;
  } else if (Array.isArray(resObj.content) && resObj.content.length > 0) {
    const first = resObj.content[0];
    if (first && typeof first === "object" && typeof (first as Record<string, unknown>).text === "string") {
      const text = (first as Record<string, unknown>).text as string;
      try {
        const parsed: unknown = JSON.parse(text);
        if (parsed && typeof parsed === "object" && !Array.isArray(parsed)) {
          outcome = parsed as Record<string, unknown>;
        }
      } catch {
        outcome = { data: text };
      }
    }
  }

  const meta =
    resObj._meta && typeof resObj._meta === "object" && !Array.isArray(resObj._meta)
      ? (resObj._meta as Record<string, unknown>)
      : {};

  const receiptCandidate = outcome.receipt ?? meta.audit_receipt;
  const receipt =
    receiptCandidate && typeof receiptCandidate === "object" && !Array.isArray(receiptCandidate)
      ? (receiptCandidate as Record<string, unknown>)
      : null;

  const allowed =
    typeof outcome.allowed === "boolean" ? outcome.allowed : resObj.isError !== true;
  const verdictRaw = outcome.verdict ?? meta.verdict ?? (allowed ? "ALLOWED" : "BLOCKED");
  const failedLockRaw = outcome.failed_lock ?? meta.failed_lock;
  const diagRaw = outcome.diagnostic_code ?? meta.diagnostic_code;

  return {
    ok: allowed,
    data: outcome.data ?? null,
    verdict: String(verdictRaw),
    failedLock: typeof failedLockRaw === "number" ? failedLockRaw : null,
    diagnosticCode: typeof diagRaw === "string" ? diagRaw : null,
    reason: typeof outcome.reason === "string" ? outcome.reason : null,
    execMs: typeof outcome.exec_ms === "number" ? outcome.exec_ms : 0,
    tcbVerifyUs: typeof outcome.tcb_verify_us === "number" ? outcome.tcb_verify_us : 0,
    receiptHash:
      receipt && typeof receipt.receipt_hash === "string" ? receipt.receipt_hash : null,
    raw: outcome,
  };
}

/**
 * Persistent stdio MCP client for AXIOM Gate (zero external runtime dependencies).
 */
export class AxiomGate {
  readonly policyDir: string;
  readonly axiomBin: string;
  readonly ledgerPath?: string;
  readonly pubkeys: string[];
  readonly keyPath?: string;
  private readonly env: NodeJS.ProcessEnv;
  private proc: ChildProcessWithoutNullStreams | null;
  private rl: readline.Interface | null;
  private readonly stderrTail: string[] = [];
  private readonly pending = new Map<number, PendingRequest>();
  private nextId = 1;
  private closed = false;
  private serverInfoData: Record<string, unknown> = {};

  private constructor(
    options: AxiomGateOptions,
    policyDir: string,
    axiomBin: string,
    env: NodeJS.ProcessEnv,
    proc: ChildProcessWithoutNullStreams,
  ) {
    this.policyDir = policyDir;
    this.axiomBin = axiomBin;
    this.ledgerPath = options.ledgerPath ? path.resolve(options.ledgerPath) : undefined;
    this.pubkeys = normalizePubkeys(options.pubkey);
    this.keyPath = options.keyPath ? path.resolve(options.keyPath) : undefined;
    this.env = env;
    this.proc = proc;

    this.rl = readline.createInterface({
      input: proc.stdout,
      crlfDelay: Infinity,
    });
    this.rl.on("line", (line) => this.handleStdoutLine(line));

    const errRl = readline.createInterface({
      input: proc.stderr,
      crlfDelay: Infinity,
    });
    errRl.on("line", (line) => {
      this.stderrTail.push(line);
      if (this.stderrTail.length > 64) {
        this.stderrTail.shift();
      }
    });

    proc.on("error", (err) => {
      this.rejectAllPending(
        new AxiomGateError(`AXIOM Gate MCP process error: ${err.message}${this.stderrSuffix()}`),
      );
    });
    proc.on("exit", (code, signal) => {
      if (!this.closed) {
        this.rejectAllPending(
          new AxiomGateError(
            `AXIOM Gate MCP process exited unexpectedly (code=${String(code)}, signal=${String(signal)})${this.stderrSuffix()}`,
          ),
        );
      }
    });
  }

  /**
   * Spawns a persistent `axiom gate mcp-serve --transport stdio` subprocess and completes
   * the MCP JSON-RPC 2.0 `initialize` handshake.
   */
  static async connect(options: AxiomGateOptions): Promise<AxiomGate> {
    const policyDir = path.resolve(options.policyDir);
    const axiomBin = resolveAxiomBinary(options.axiomBin, policyDir);
    const env: NodeJS.ProcessEnv = { ...process.env, ...(options.env ?? {}) };

    const args = gateCliArgs(axiomBin, [
      "mcp-serve",
      "--transport",
      "stdio",
      "--policy-dir",
      policyDir,
    ]);
    if (options.ledgerPath) {
      args.push("--ledger", path.resolve(options.ledgerPath));
    }
    if (options.keyPath) {
      args.push("--key", path.resolve(options.keyPath));
    }
    for (const pk of normalizePubkeys(options.pubkey)) {
      args.push("--pubkey", pk);
    }
    if (options.licenseToken && options.licenseToken.trim().length > 0) {
      args.push("--license", options.licenseToken.trim());
    }
    if (options.licensePubkey && options.licensePubkey.trim().length > 0) {
      args.push("--license-pubkey", options.licensePubkey.trim());
    }

    const proc = spawn(axiomBin, args, {
      stdio: ["pipe", "pipe", "pipe"],
      env,
      windowsHide: true,
    });

    const gate = new AxiomGate(options, policyDir, axiomBin, env, proc);
    try {
      const initResult = await gate.sendRpc("initialize", {
        protocolVersion: MCP_PROTOCOL_VERSION,
        capabilities: {},
        clientInfo: { name: "axiom-gate-typescript", version: "0.1.0" },
      });
      if (initResult && typeof initResult === "object" && !Array.isArray(initResult)) {
        const info = (initResult as Record<string, unknown>).serverInfo;
        if (info && typeof info === "object" && !Array.isArray(info)) {
          gate.serverInfoData = info as Record<string, unknown>;
        }
      }
      gate.sendNotification("notifications/initialized", {});
      return gate;
    } catch (err) {
      await gate.close();
      throw err;
    }
  }

  /** PID of the active pooled `axiom gate mcp-serve` subprocess, or `null` once closed. */
  get pid(): number | null {
    return this.proc && this.proc.exitCode === null && !this.closed
      ? (this.proc.pid ?? null)
      : null;
  }

  /** MCP `serverInfo` reported during the `initialize` handshake. */
  get serverInfo(): Record<string, unknown> {
    return { ...this.serverInfoData };
  }

  private stderrSuffix(): string {
    if (this.stderrTail.length === 0) {
      return "";
    }
    return ` | stderr: ${this.stderrTail.join("\n")}`;
  }

  private rejectAllPending(err: Error): void {
    for (const req of this.pending.values()) {
      req.reject(err);
    }
    this.pending.clear();
  }

  private handleStdoutLine(rawLine: string): void {
    const trimmed = rawLine.trim();
    if (trimmed.length === 0) {
      return;
    }
    let msg: Record<string, unknown>;
    try {
      const parsed: unknown = JSON.parse(trimmed);
      if (!parsed || typeof parsed !== "object" || Array.isArray(parsed)) {
        return;
      }
      msg = parsed as Record<string, unknown>;
    } catch {
      return;
    }

    const id = msg.id;
    if (typeof id !== "number") {
      return;
    }
    const waiter = this.pending.get(id);
    if (!waiter) {
      return;
    }
    this.pending.delete(id);

    if (msg.error && typeof msg.error === "object") {
      const errObj = msg.error as Record<string, unknown>;
      const code = typeof errObj.code === "number" ? errObj.code : -32603;
      const message =
        typeof errObj.message === "string" ? errObj.message : "Unknown JSON-RPC error";
      waiter.reject(new AxiomGateRpcError(code, message, errObj.data));
      return;
    }

    waiter.resolve(msg.result);
  }

  private sendNotification(method: string, params?: Record<string, unknown>): void {
    if (this.closed || !this.proc || this.proc.exitCode !== null) {
      throw new AxiomGateError(`AXIOM Gate MCP client is closed${this.stderrSuffix()}`);
    }
    const payload = params
      ? { jsonrpc: "2.0", method, params }
      : { jsonrpc: "2.0", method };
    this.proc.stdin.write(`${JSON.stringify(payload)}\n`);
  }

  private sendRpc(method: string, params: Record<string, unknown> = {}): Promise<unknown> {
    if (this.closed || !this.proc || this.proc.exitCode !== null) {
      return Promise.reject(
        new AxiomGateError(`AXIOM Gate MCP client is closed${this.stderrSuffix()}`),
      );
    }

    const id = this.nextId++;
    const payload = { jsonrpc: "2.0", id, method, params };
    const line = `${JSON.stringify(payload)}\n`;

    return new Promise((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
      this.proc!.stdin.write(line, (err) => {
        if (err) {
          this.pending.delete(id);
          reject(
            new AxiomGateError(
              `Failed writing MCP request '${method}': ${err.message}${this.stderrSuffix()}`,
            ),
          );
        }
      });
    });
  }

  /** Lists all signed tools loaded by AXIOM Gate via MCP `tools/list`. */
  async listTools(): Promise<GateToolSpec[]> {
    const result = await this.sendRpc("tools/list", {});
    const rawTools =
      result && typeof result === "object" && Array.isArray((result as Record<string, unknown>).tools)
        ? ((result as Record<string, unknown>).tools as unknown[])
        : [];
    const specs: GateToolSpec[] = [];
    for (const item of rawTools) {
      if (!item || typeof item !== "object" || Array.isArray(item)) {
        continue;
      }
      const obj = item as Record<string, unknown>;
      const schema =
        obj.inputSchema && typeof obj.inputSchema === "object" && !Array.isArray(obj.inputSchema)
          ? (obj.inputSchema as JsonSchemaObject)
          : { type: "object", properties: {} };
      specs.push({
        name: String(obj.name ?? ""),
        description: String(obj.description ?? ""),
        inputSchema: schema,
      });
    }
    return specs;
  }

  /** Invokes a signed tool through all 6 fail-closed AXIOM Gate locks via MCP `tools/call`. */
  async callTool<T = unknown>(
    name: string,
    args: Record<string, unknown> = {},
  ): Promise<GateCallResult<T>> {
    const mcpRes = await this.sendRpc("tools/call", {
      name,
      arguments: args,
    });
    return parseMcpCallResult(mcpRes) as GateCallResult<T>;
  }

  /** Cryptographically verifies the BLAKE3 hash chain and Ed25519 signatures of an audit ledger. */
  async verifyAuditLedger(
    opts: VerifyLedgerOptions = {},
  ): Promise<AuditLedgerVerificationReport> {
    const target = opts.ledgerPath ? path.resolve(opts.ledgerPath) : this.ledgerPath;
    if (!target) {
      throw new AxiomGateError(
        "No ledgerPath configured on AxiomGate and none supplied to verifyAuditLedger()",
      );
    }
    const args = gateCliArgs(this.axiomBin, ["audit", "verify", "--ledger", target, "--json"]);
    for (const pk of normalizePubkeys(opts.pubkey)) {
      args.push("--pubkey", pk);
    }
    const parsed = await execFileJson(this.axiomBin, args, this.env, true);
    return parsed as unknown as AuditLedgerVerificationReport;
  }

  /** Runs 1 or all 10 live adversarial Attack Arena scenarios against compiled Wasm tools. */
  async runArena(scenarioId = "all"): Promise<ArenaReport> {
    const args = gateCliArgs(this.axiomBin, ["arena", "--policy-dir", this.policyDir, "--json"]);
    const trimmed = scenarioId.trim();
    if (trimmed.length > 0 && trimmed.toLowerCase() !== "all") {
      args.push("--scenario", trimmed);
    }
    const parsed = await execFileJson(this.axiomBin, args, this.env, true);
    return parsed as unknown as ArenaReport;
  }

  /** Emits ready-to-paste MCP client configuration JSON (`claude|cursor|vscode|antigravity`). */
  async mcpServerConfig(client: McpClientName): Promise<McpClientConfig> {
    const args = gateCliArgs(this.axiomBin, [
      "mcp-config",
      "--client",
      client,
      "--policy-dir",
      this.policyDir,
      "--axiom-bin",
      this.axiomBin,
    ]);
    if (this.ledgerPath) {
      args.push("--ledger", this.ledgerPath);
    }
    const parsed = await execFileJson(this.axiomBin, args, this.env, false);
    return parsed as unknown as McpClientConfig;
  }

  /** Gracefully terminates the pooled `axiom gate mcp-serve` subprocess. */
  async close(): Promise<void> {
    if (this.closed) {
      return;
    }
    this.closed = true;
    this.rejectAllPending(new AxiomGateError("AXIOM Gate client closed"));

    const proc = this.proc;
    this.proc = null;
    if (this.rl) {
      this.rl.close();
      this.rl = null;
    }
    if (!proc || proc.exitCode !== null) {
      return;
    }

    await new Promise<void>((resolve) => {
      const timer = setTimeout(() => {
        try {
          proc.kill("SIGKILL");
        } catch {
          // ignore
        }
        resolve();
      }, 2000);
      timer.unref();

      proc.once("exit", () => {
        clearTimeout(timer);
        resolve();
      });

      try {
        proc.stdin.end();
      } catch {
        try {
          proc.kill();
        } catch {
          clearTimeout(timer);
          resolve();
        }
      }
    });
  }

  async [Symbol.asyncDispose](): Promise<void> {
    await this.close();
  }
}
