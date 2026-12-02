import { execFile, spawn, type ChildProcessWithoutNullStreams } from "node:child_process";
import path from "node:path";
import readline from "node:readline";

import { resolveAxiomBinary } from "./resolver.js";

export { findNativeOnPath, resolveAxiomBinary, resolveNativeGateBinary } from "./resolver.js";

export const MCP_PROTOCOL_VERSION = "2024-11-05";
export const DEFAULT_RPC_TIMEOUT_MS = 30_000;
const CLIENT_VERSION = "0.1.2";

export type JsonSchemaObject = Record<string, unknown>;

export type McpClientName = "claude" | "cursor" | "vscode" | "antigravity";

export interface AxiomGateOptions {
  /** Directory containing signed `*.gate.policy.json` envelopes. */
  policyDir: string;
  /** Optional explicit path to the native `axiom-gate` (or `axiom`) binary. */
  axiomBin?: string;
  /** Optional path to append-only BLAKE3 + Ed25519 `audit_ledger.jsonl`. */
  ledgerPath?: string;
  /** Trusted organization Ed25519 public key(s) (`ed25519:...` or `.pub` file path). */
  pubkey?: string | string[];
  /** Explicit development opt-in allowing an empty keyring (`AXIOM_GATE_ALLOW_UNPINNED_DEV=1`). */
  allowUnpinnedDev?: boolean;
  /** Optional offline `GATE-PRO-V1` Pro license token (passed strictly via child env). */
  licenseToken?: string;
  /** Optional override for the Pro license authority Ed25519 public key (passed strictly via child env). */
  licensePubkey?: string;
  /** Optional Ed25519 signing keyfile for audit receipts (`--key`). */
  keyPath?: string;
  /** Per-request JSON-RPC / CLI timeout in milliseconds (default: 30000 ms). */
  rpcTimeoutMs?: number;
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
  timer: NodeJS.Timeout;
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

function execFileJson(
  bin: string,
  args: string[],
  env: NodeJS.ProcessEnv,
  allowNonZeroJson: boolean,
  timeoutMs: number,
): Promise<Record<string, unknown>> {
  return new Promise((resolve, reject) => {
    execFile(
      bin,
      args,
      {
        env,
        windowsHide: true,
        maxBuffer: 16 * 1024 * 1024,
        timeout: timeoutMs,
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
    if (
      first &&
      typeof first === "object" &&
      typeof (first as Record<string, unknown>).text === "string"
    ) {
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
  readonly rpcTimeoutMs: number;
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
    rpcTimeoutMs: number,
    proc: ChildProcessWithoutNullStreams,
  ) {
    this.policyDir = policyDir;
    this.axiomBin = axiomBin;
    this.ledgerPath = options.ledgerPath ? path.resolve(options.ledgerPath) : undefined;
    this.pubkeys = normalizePubkeys(options.pubkey);
    this.keyPath = options.keyPath ? path.resolve(options.keyPath) : undefined;
    this.rpcTimeoutMs = rpcTimeoutMs;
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
   * Builds the child process environment & CLI argv for `mcp-serve`, passing license material
   * strictly through environment variables (`AXIOM_GATE_LICENSE` / `AXIOM_GATE_LICENSE_PUBKEY`)
   * and using `--flag=value` syntax to prevent option injection.
   */
  static buildLaunchSpec(options: AxiomGateOptions): {
    policyDir: string;
    axiomBin: string;
    args: string[];
    env: NodeJS.ProcessEnv;
  } {
    const policyDir = path.resolve(options.policyDir);
    const axiomBin = resolveAxiomBinary(options.axiomBin, policyDir);
    const env: NodeJS.ProcessEnv = { ...process.env, ...(options.env ?? {}) };

    if (options.licenseToken && options.licenseToken.trim().length > 0) {
      env.AXIOM_GATE_LICENSE = options.licenseToken.trim();
    }
    if (options.licensePubkey && options.licensePubkey.trim().length > 0) {
      env.AXIOM_GATE_LICENSE_PUBKEY = options.licensePubkey.trim();
    }
    if (options.allowUnpinnedDev) {
      env.AXIOM_GATE_ALLOW_UNPINNED_DEV = "1";
    }

    const subArgs = ["mcp-serve", "--transport=stdio", `--policy-dir=${policyDir}`];
    if (options.ledgerPath) {
      subArgs.push(`--ledger=${path.resolve(options.ledgerPath)}`);
    }
    if (options.keyPath) {
      subArgs.push(`--key=${path.resolve(options.keyPath)}`);
    }
    for (const pk of normalizePubkeys(options.pubkey)) {
      subArgs.push(`--pubkey=${pk}`);
    }
    const args = gateCliArgs(axiomBin, subArgs);
    return { policyDir, axiomBin, args, env };
  }

  /**
   * Spawns a persistent `axiom-gate mcp-serve --transport=stdio` subprocess and completes
   * the MCP JSON-RPC 2.0 `initialize` handshake.
   */
  static async connect(options: AxiomGateOptions): Promise<AxiomGate> {
    const rpcTimeoutMs = options.rpcTimeoutMs ?? DEFAULT_RPC_TIMEOUT_MS;
    if (!Number.isFinite(rpcTimeoutMs) || rpcTimeoutMs <= 0) {
      throw new AxiomGateError(`rpcTimeoutMs must be a positive number, got ${String(rpcTimeoutMs)}`);
    }

    const { policyDir, axiomBin, args, env } = AxiomGate.buildLaunchSpec(options);
    const proc = spawn(axiomBin, args, {
      stdio: ["pipe", "pipe", "pipe"],
      env,
      windowsHide: true,
    });

    const gate = new AxiomGate(options, policyDir, axiomBin, env, rpcTimeoutMs, proc);
    try {
      const initResult = await gate.sendRpc("initialize", {
        protocolVersion: MCP_PROTOCOL_VERSION,
        capabilities: {},
        clientInfo: { name: "axiom-gate-typescript", version: CLIENT_VERSION },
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

  /** PID of the active pooled `axiom-gate mcp-serve` subprocess, or `null` once closed. */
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
      clearTimeout(req.timer);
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
        this.rejectAllPending(
          new AxiomGateError(
            `Malformed non-object JSON-RPC frame from AXIOM Gate: ${trimmed.slice(0, 200)}${this.stderrSuffix()}`,
          ),
        );
        return;
      }
      msg = parsed as Record<string, unknown>;
    } catch (err) {
      const detail = err instanceof Error ? err.message : String(err);
      this.rejectAllPending(
        new AxiomGateError(
          `Malformed JSON-RPC stdout from AXIOM Gate (${detail}): ${trimmed.slice(0, 200)}${this.stderrSuffix()}`,
        ),
      );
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
    clearTimeout(waiter.timer);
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
      const timer = setTimeout(() => {
        if (this.pending.delete(id)) {
          reject(
            new AxiomGateError(
              `AXIOM Gate MCP request '${method}' timed out after ${this.rpcTimeoutMs}ms${this.stderrSuffix()}`,
            ),
          );
        }
      }, this.rpcTimeoutMs);
      timer.unref();

      this.pending.set(id, { resolve, reject, timer });
      this.proc!.stdin.write(line, (err) => {
        if (err) {
          clearTimeout(timer);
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
    const subArgs = ["audit", "verify", `--ledger=${target}`, "--json"];
    for (const pk of normalizePubkeys(opts.pubkey)) {
      subArgs.push(`--pubkey=${pk}`);
    }
    const args = gateCliArgs(this.axiomBin, subArgs);
    const parsed = await execFileJson(this.axiomBin, args, this.env, true, this.rpcTimeoutMs);
    return parsed as unknown as AuditLedgerVerificationReport;
  }

  /** Runs 1 or all 10 live adversarial Attack Arena scenarios against compiled Wasm tools. */
  async runArena(scenarioId = "all"): Promise<ArenaReport> {
    const subArgs = ["arena", `--policy-dir=${this.policyDir}`, "--json"];
    const trimmed = scenarioId.trim();
    if (trimmed.length > 0 && trimmed.toLowerCase() !== "all") {
      subArgs.push(`--scenario=${trimmed}`);
    }
    const args = gateCliArgs(this.axiomBin, subArgs);
    const parsed = await execFileJson(this.axiomBin, args, this.env, true, this.rpcTimeoutMs);
    return parsed as unknown as ArenaReport;
  }

  /** Emits ready-to-paste MCP client configuration JSON (`claude|cursor|vscode|antigravity`). */
  async mcpServerConfig(client: McpClientName): Promise<McpClientConfig> {
    const subArgs = [
      "mcp-config",
      `--client=${client}`,
      `--policy-dir=${this.policyDir}`,
      `--axiom-bin=${this.axiomBin}`,
    ];
    if (this.ledgerPath) {
      subArgs.push(`--ledger=${this.ledgerPath}`);
    }
    const args = gateCliArgs(this.axiomBin, subArgs);
    const parsed = await execFileJson(this.axiomBin, args, this.env, false, this.rpcTimeoutMs);
    return parsed as unknown as McpClientConfig;
  }

  /** Gracefully terminates the pooled `axiom-gate mcp-serve` subprocess. */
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
