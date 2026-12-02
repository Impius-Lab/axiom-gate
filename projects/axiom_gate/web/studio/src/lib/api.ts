import type {
  AllowedHttpRoute,
  ArenaRunResponse,
  ArenaScenariosResponse,
  AuditEntriesResponse,
  AuditReceipt,
  AuditVerifyResponse,
  HealthResponse,
  HostStateArgSpec,
  LicenseStatusResponse,
  McpClientId,
  McpConfigResponse,
  PolicyDraft,
  SandboxPolicyView,
  SecretBindingView,
  SignToolRequest,
  SignToolResponse,
  ToolSummary,
  ToolsResponse,
} from "../types/studio";
import { inferArenaScenarioCategory } from "./locks";

export type ApiResult<T> =
  | { ok: true; data: T }
  | { ok: false; error: string; status?: number };

export type FetchLike = typeof fetch;

export const STUDIO_TOKEN_HEADER = "X-Axiom-Studio-Token";
export const STUDIO_TOKEN_META_NAME = "axiom-studio-token";

const OFFLINE_HINT =
  "Start the local daemon with: axiom-gate studio --policy-dir ./projects/axiom_gate/policies --pubkey ./projects/axiom_gate/policies/demo_org.pub";

// Stored strictly in module memory (never localStorage or sessionStorage).
let studioAuthToken: string | null = null;

function readAndScrubUrlToken(): string | null {
  if (typeof window === "undefined" || !window.location) return null;
  const search = window.location.search ?? "";
  if (!search) return null;

  const params = new URLSearchParams(search);
  if (!params.has("token")) return null;

  const rawToken = params.get("token")?.trim() ?? "";
  params.delete("token");

  const remaining = params.toString();
  const pathname = window.location.pathname || "/";
  const hash = window.location.hash || "";
  const scrubbedUrl = `${pathname}${remaining ? `?${remaining}` : ""}${hash}`;

  try {
    window.history?.replaceState?.(window.history.state ?? null, "", scrubbedUrl);
  } catch {
    // Ignore history API restrictions in non-standard environments.
  }

  return rawToken.length > 0 ? rawToken : null;
}

function readMetaStudioToken(): string | null {
  if (typeof document === "undefined" || typeof document.querySelector !== "function") {
    return null;
  }
  const meta = document.querySelector(`meta[name="${STUDIO_TOKEN_META_NAME}"]`);
  const content = meta?.getAttribute?.("content")?.trim() ?? "";
  return content.length > 0 ? content : null;
}

/**
 * Resolves the per-session Studio CSPRNG auth token into module memory.
 * Always scrubs `?token=...` from the URL bar via `window.history.replaceState`
 * so credentials never linger in browser history or referrers.
 */
export function initStudioAuthToken(): string | null {
  const urlToken = readAndScrubUrlToken();
  if (urlToken) {
    studioAuthToken = urlToken;
    return studioAuthToken;
  }
  if (studioAuthToken && studioAuthToken.length > 0) {
    return studioAuthToken;
  }
  const metaToken = readMetaStudioToken();
  if (metaToken) {
    studioAuthToken = metaToken;
    return studioAuthToken;
  }
  return null;
}

export function getStudioAuthToken(): string | null {
  if (studioAuthToken && studioAuthToken.length > 0) {
    return studioAuthToken;
  }
  return initStudioAuthToken();
}

export function setStudioAuthToken(token: string | null): void {
  const cleaned = token?.trim() ?? "";
  studioAuthToken = cleaned.length > 0 ? cleaned : null;
}

if (typeof window !== "undefined" || typeof document !== "undefined") {
  initStudioAuthToken();
}

function cloneJsonValue<T>(value: T): T {
  if (typeof structuredClone === "function") {
    return structuredClone(value);
  }
  return JSON.parse(JSON.stringify(value)) as T;
}

function normalizeHeaderEntries(headersInit?: HeadersInit): Record<string, string> {
  const out: Record<string, string> = {};
  if (!headersInit) return out;
  if (typeof Headers !== "undefined" && headersInit instanceof Headers) {
    headersInit.forEach((value, key) => {
      out[key] = value;
    });
    return out;
  }
  if (Array.isArray(headersInit)) {
    for (const [key, value] of headersInit) {
      out[key] = value;
    }
    return out;
  }
  for (const [key, value] of Object.entries(headersInit)) {
    if (typeof value === "string") {
      out[key] = value;
    }
  }
  return out;
}

export async function apiFetch(
  url: string,
  init?: RequestInit,
  fetchFn: FetchLike = fetch,
): Promise<Response> {
  const method = (init?.method ?? "GET").toUpperCase();
  const headers = normalizeHeaderEntries(init?.headers);

  const hasContentType = Object.keys(headers).some(
    (k) => k.toLowerCase() === "content-type",
  );
  if ((method === "POST" || init?.body !== undefined) && !hasContentType) {
    headers["Content-Type"] = "application/json";
  }

  const token = getStudioAuthToken();
  const hasStudioToken = Object.keys(headers).some(
    (k) => k.toLowerCase() === STUDIO_TOKEN_HEADER.toLowerCase(),
  );
  if (token && !hasStudioToken) {
    headers[STUDIO_TOKEN_HEADER] = token;
  }

  return fetchFn(url, {
    ...init,
    method,
    headers,
  });
}

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function asString(value: unknown, fallback = ""): string {
  return typeof value === "string" ? value : fallback;
}

function asNumber(value: unknown, fallback = 0): number {
  return typeof value === "number" && Number.isFinite(value) ? value : fallback;
}

function asBool(value: unknown, fallback = false): boolean {
  return typeof value === "boolean" ? value : fallback;
}

function asStringArray(value: unknown): string[] {
  if (!Array.isArray(value)) return [];
  return value.filter((item): item is string => typeof item === "string");
}

function normalizeRoute(raw: unknown): AllowedHttpRoute | null {
  if (isRecord(raw)) {
    const contentType =
      typeof raw.content_type === "string" && raw.content_type.trim().length > 0
        ? raw.content_type.trim()
        : undefined;
    return {
      scheme: asString(raw.scheme, "https"),
      method: asString(raw.method, "POST").toUpperCase(),
      host_port: asString(raw.host_port, ""),
      path_prefix: asString(raw.path_prefix, "/"),
      ...(typeof raw.max_request_bytes === "number" &&
      Number.isFinite(raw.max_request_bytes) &&
      raw.max_request_bytes > 0
        ? { max_request_bytes: Math.floor(raw.max_request_bytes) }
        : {}),
      ...(contentType ? { content_type: contentType } : {}),
    };
  }
  if (typeof raw === "string") {
    const trimmed = raw.trim();
    if (!trimmed) return null;
    const parts = trimmed.split(/\s+/);
    const method = parts.length > 1 ? parts[0].toUpperCase() : "POST";
    const urlPart = parts.length > 1 ? parts[1] : parts[0];
    const match = urlPart.match(/^(https?):\/\/([^/]+)(\/.*)?$/i);
    if (match) {
      return {
        scheme: match[1].toLowerCase(),
        method,
        host_port: match[2],
        path_prefix: match[3] || "/",
      };
    }
    return {
      scheme: "https",
      method,
      host_port: urlPart,
      path_prefix: "/",
    };
  }
  return null;
}

function normalizeSecretBinding(raw: unknown): SecretBindingView | null {
  if (!isRecord(raw)) return null;
  return {
    scheme: asString(raw.scheme, "https"),
    host_port: asString(raw.host_port, ""),
    path_prefix: asString(raw.path_prefix, "/"),
    header_name: asString(raw.header_name, "Authorization"),
    env_var: asString(raw.env_var, ""),
    value_prefix: asString(raw.value_prefix, ""),
    env_present:
      typeof raw.env_present === "boolean" ? raw.env_present : undefined,
  };
}

function normalizeSandbox(raw: unknown): SandboxPolicyView {
  if (!isRecord(raw)) {
    return {
      allow_dirs: [],
      allow_routes: [],
      block_private_ips: true,
      secret_bindings: [],
    };
  }
  let routes = Array.isArray(raw.allow_routes)
    ? raw.allow_routes
        .map(normalizeRoute)
        .filter((item): item is AllowedHttpRoute => item !== null)
    : [];
  if (routes.length === 0) {
    const allowHosts = asStringArray(raw.allow_hosts);
    routes = allowHosts
      .map((host) => host.trim())
      .filter((host) => host.length > 0)
      .map((host) => {
        const scheme = host.endsWith(":80") || host.startsWith("127.0.0.1:") ? "http" : "https";
        return {
          scheme,
          method: "*",
          host_port: host,
          path_prefix: "/",
        };
      });
  }
  const bindings = Array.isArray(raw.secret_bindings)
    ? raw.secret_bindings
        .map(normalizeSecretBinding)
        .filter((item): item is SecretBindingView => item !== null)
    : [];
  return {
    allow_dirs: asStringArray(raw.allow_dirs),
    allow_routes: routes,
    block_private_ips: asBool(raw.block_private_ips, true),
    secret_bindings: bindings,
  };
}

function normalizePinnedArgs(raw: unknown): Record<string, unknown> | undefined {
  if (!isRecord(raw)) return undefined;
  const out: Record<string, unknown> = {};
  for (const [key, value] of Object.entries(raw)) {
    const cleanKey = key.trim();
    if (!cleanKey || value === undefined) continue;
    out[cleanKey] = cloneJsonValue(value);
  }
  return Object.keys(out).length > 0 ? out : undefined;
}

function normalizeHostStateArgSpec(raw: unknown): HostStateArgSpec | null {
  if (!isRecord(raw)) return null;
  const path = asString(raw.path).trim();
  const format = asString(raw.format).trim();
  if (!path || !format) return null;

  const jsonPointer =
    typeof raw.json_pointer === "string" && raw.json_pointer.trim().length > 0
      ? raw.json_pointer.trim()
      : undefined;
  const maxAgeMs =
    typeof raw.max_age_ms === "number" &&
    Number.isFinite(raw.max_age_ms) &&
    raw.max_age_ms > 0
      ? Math.floor(raw.max_age_ms)
      : undefined;

  return {
    path,
    format,
    ...(jsonPointer ? { json_pointer: jsonPointer } : {}),
    ...(maxAgeMs !== undefined ? { max_age_ms: maxAgeMs } : {}),
  };
}

function normalizeHostStateArgs(
  raw: unknown,
): Record<string, HostStateArgSpec> | undefined {
  if (!isRecord(raw)) return undefined;
  const out: Record<string, HostStateArgSpec> = {};
  for (const [key, value] of Object.entries(raw)) {
    const cleanKey = key.trim();
    if (!cleanKey) continue;
    const spec = normalizeHostStateArgSpec(value);
    if (spec) {
      out[cleanKey] = spec;
    }
  }
  return Object.keys(out).length > 0 ? out : undefined;
}

export function normalizeToolSummary(raw: unknown): ToolSummary | null {
  if (!isRecord(raw)) return null;
  const toolName = asString(raw.tool_name);
  if (!toolName) return null;

  const sandboxSource = isRecord(raw.sandbox) ? raw.sandbox : raw;
  const moduleBlake3 = asString(raw.module_blake3, "");
  const signerPublicKey = asString(raw.signer_public_key, "");
  const errorStr = typeof raw.error === "string" ? raw.error : null;

  // GateEngine only registers tools that passed Lock 1 (Ed25519 policy) and Lock 2 (frozen axiom-tcb),
  // so omitted boolean flags default to true when module_blake3 and signer_public_key are present.
  // Explicit `false` values are always honored.
  const inferredVerified =
    moduleBlake3.trim().length > 0 &&
    signerPublicKey.trim().length > 0 &&
    !errorStr;

  const policyVerified =
    typeof raw.policy_verified === "boolean"
      ? raw.policy_verified
      : inferredVerified;
  const tcbVerified =
    typeof raw.tcb_verified === "boolean"
      ? raw.tcb_verified
      : inferredVerified;

  const pinnedArgs = normalizePinnedArgs(raw.pinned_args);
  const hostStateArgs = normalizeHostStateArgs(raw.host_state_args);

  return {
    tool_name: toolName,
    pack_tier: asString(raw.pack_tier, "core"),
    description: asString(raw.description, ""),
    entry_function: asString(raw.entry_function, ""),
    module_path: asString(raw.module_path, ""),
    policy_path: asString(raw.policy_path, "") || undefined,
    trust_manifest_path: asString(raw.trust_manifest_path, ""),
    pcc_bundle_path: asString(raw.pcc_bundle_path, ""),
    module_blake3: moduleBlake3,
    manifest_id: asString(raw.manifest_id, ""),
    execution_backend: asString(raw.execution_backend, "wasm"),
    fuel_limit: asNumber(raw.fuel_limit, 50_000_000),
    rate_limit_per_minute: asNumber(raw.rate_limit_per_minute, 60),
    allowed_capabilities: asStringArray(raw.allowed_capabilities),
    formal_invariants: asStringArray(raw.formal_invariants),
    sandbox: normalizeSandbox(sandboxSource),
    input_schema: isRecord(raw.input_schema) ? cloneJsonValue(raw.input_schema) : {},
    arg_mapping: asStringArray(raw.arg_mapping),
    ...(pinnedArgs ? { pinned_args: pinnedArgs } : {}),
    ...(hostStateArgs ? { host_state_args: hostStateArgs } : {}),
    signer_public_key: signerPublicKey,
    policy_verified: policyVerified,
    tcb_verified: tcbVerified,
    license_unlocked: asBool(raw.license_unlocked, false),
    error: errorStr,
  };
}

function normalizeAuditReceipt(raw: unknown): AuditReceipt | null {
  if (!isRecord(raw)) return null;
  return {
    ...raw,
    seq: asNumber(raw.seq, 0),
    receipt_hash: asString(raw.receipt_hash, ""),
    tool_name: asString(raw.tool_name, "unknown"),
    verdict: asString(raw.verdict, "UNKNOWN"),
    timestamp_ms: typeof raw.timestamp_ms === "number" ? raw.timestamp_ms : undefined,
    timestamp: typeof raw.timestamp === "string" ? raw.timestamp : undefined,
    failed_lock:
      typeof raw.failed_lock === "number" || typeof raw.failed_lock === "string"
        ? raw.failed_lock
        : typeof raw.blocking_lock === "number" || typeof raw.blocking_lock === "string"
          ? raw.blocking_lock
          : null,
    diagnostic_code:
      typeof raw.diagnostic_code === "string" ? raw.diagnostic_code : null,
    tcb_verify_us:
      typeof raw.tcb_verify_us === "number" ? raw.tcb_verify_us : undefined,
    exec_ms: typeof raw.exec_ms === "number" ? raw.exec_ms : undefined,
    fuel_consumed:
      typeof raw.fuel_consumed === "number" ? raw.fuel_consumed : undefined,
  };
}

async function fetchJsonRaw(
  url: string,
  init?: RequestInit,
  fetchFn: FetchLike = fetch,
): Promise<
  | { ok: true; status: number; body: Record<string, unknown> }
  | { ok: false; status?: number; error: string; body?: Record<string, unknown> }
> {
  let response: Response;
  try {
    const mergedHeaders: Record<string, string> = {
      Accept: "application/json",
      ...normalizeHeaderEntries(init?.headers),
    };
    response = await apiFetch(
      url,
      {
        ...init,
        headers: mergedHeaders,
      },
      fetchFn,
    );
  } catch (err) {
    const detail = err instanceof Error ? err.message : String(err);
    return {
      ok: false,
      error: `Cannot reach AXIOM Gate Studio backend (${detail}). ${OFFLINE_HINT}`,
    };
  }

  let text = "";
  try {
    text = await response.text();
  } catch (err) {
    const detail = err instanceof Error ? err.message : String(err);
    return {
      ok: false,
      status: response.status,
      error: `Failed reading response body (${detail})`,
    };
  }

  let parsed: unknown = null;
  if (text.trim().length > 0) {
    try {
      parsed = JSON.parse(text);
    } catch {
      return {
        ok: false,
        status: response.status,
        error: response.ok
          ? "Backend returned malformed JSON."
          : `HTTP ${response.status} ${response.statusText || "Error"} from Studio API. ${OFFLINE_HINT}`,
      };
    }
  }

  if (!isRecord(parsed)) {
    return {
      ok: false,
      status: response.status,
      error: response.ok
        ? "Backend returned an unexpected non-object JSON payload."
        : `HTTP ${response.status} ${response.statusText || "Error"}`,
    };
  }

  if (!response.ok) {
    const msg =
      asString(parsed.error) ||
      asString(parsed.message) ||
      `HTTP ${response.status} ${response.statusText || "Request failed"}`;
    return { ok: false, status: response.status, error: msg, body: parsed };
  }

  return { ok: true, status: response.status, body: parsed };
}

export function buildSignToolPayload(req: SignToolRequest): SignToolRequest {
  const pinnedArgs = normalizePinnedArgs(req.policy_draft.pinned_args);
  const hostStateArgs = normalizeHostStateArgs(req.policy_draft.host_state_args);

  const cleanDraft: PolicyDraft = {
    schema_version: req.policy_draft.schema_version || "axiom-gate/v1",
    tool_name: req.policy_draft.tool_name.trim(),
    pack_tier: req.policy_draft.pack_tier.trim() || "core",
    description: req.policy_draft.description.trim(),
    entry_function: req.policy_draft.entry_function.trim(),
    module_path: req.policy_draft.module_path.trim(),
    execution_backend: req.policy_draft.execution_backend || "wasm",
    fuel_limit: Number(req.policy_draft.fuel_limit) || 50_000_000,
    rate_limit_per_minute: Number(req.policy_draft.rate_limit_per_minute) || 60,
    sandbox: {
      allow_dirs: req.policy_draft.sandbox.allow_dirs
        .map((d) => d.trim())
        .filter((d) => d.length > 0),
      allow_routes: req.policy_draft.sandbox.allow_routes
        .filter((r) => r.host_port.trim().length > 0)
        .map((r) => {
          const contentType = r.content_type?.trim();
          return {
            scheme: (r.scheme || "https").trim().toLowerCase(),
            method: (r.method || "POST").trim().toUpperCase(),
            host_port: r.host_port.trim(),
            path_prefix: (r.path_prefix || "/").trim(),
            ...(r.max_request_bytes && r.max_request_bytes > 0
              ? { max_request_bytes: Math.floor(r.max_request_bytes) }
              : {}),
            ...(contentType ? { content_type: contentType } : {}),
          };
        }),
      block_private_ips: Boolean(req.policy_draft.sandbox.block_private_ips),
      secret_bindings: req.policy_draft.sandbox.secret_bindings
        .filter((b) => b.env_var.trim().length > 0 && b.host_port.trim().length > 0)
        .map((b) => ({
          scheme: (b.scheme || "https").trim().toLowerCase(),
          host_port: b.host_port.trim(),
          path_prefix: (b.path_prefix || "/").trim(),
          header_name: (b.header_name || "Authorization").trim(),
          env_var: b.env_var.trim(),
          value_prefix: b.value_prefix,
        })),
    },
    input_schema: cloneJsonValue(req.policy_draft.input_schema),
    arg_mapping: [...req.policy_draft.arg_mapping],
    ...(pinnedArgs ? { pinned_args: pinnedArgs } : {}),
    ...(hostStateArgs ? { host_state_args: hostStateArgs } : {}),
  };

  return {
    tool_path: req.tool_path.trim(),
    policy_draft: cleanDraft,
  };
}

export async function fetchHealth(
  fetchFn: FetchLike = fetch,
): Promise<ApiResult<HealthResponse>> {
  const res = await fetchJsonRaw("/api/health", { method: "GET" }, fetchFn);
  if (!res.ok) return { ok: false, error: res.error, status: res.status };
  if (res.body.ok === false) {
    return {
      ok: false,
      error: asString(res.body.error, "Health check reported failure."),
      status: res.status,
    };
  }
  const policyDir = asString(res.body.policy_dir, "").trim();
  return {
    ok: true,
    data: {
      ok: true,
      service: asString(res.body.service, "axiom-gate-studio"),
      version: asString(res.body.version, "1.0.0"),
      tcb_loc: asNumber(res.body.tcb_loc, 1764),
      tcb_frozen: asBool(res.body.tcb_frozen, true),
      ...(policyDir ? { policy_dir: policyDir } : {}),
    },
  };
}

export async function fetchTools(
  fetchFn: FetchLike = fetch,
): Promise<ApiResult<ToolsResponse>> {
  const res = await fetchJsonRaw("/api/tools", { method: "GET" }, fetchFn);
  if (!res.ok) return { ok: false, error: res.error, status: res.status };
  if (res.body.ok === false) {
    return {
      ok: false,
      error: asString(res.body.error, "Failed to load tool policies."),
      status: res.status,
    };
  }
  const tools = Array.isArray(res.body.tools)
    ? res.body.tools
        .map(normalizeToolSummary)
        .filter((t): t is ToolSummary => t !== null)
    : [];
  return {
    ok: true,
    data: {
      ok: true,
      policy_dir: asString(res.body.policy_dir, ""),
      tools,
    },
  };
}

export async function signToolPolicy(
  req: SignToolRequest,
  fetchFn: FetchLike = fetch,
): Promise<ApiResult<SignToolResponse>> {
  const payload = buildSignToolPayload(req);
  const res = await fetchJsonRaw(
    "/api/tools/sign",
    {
      method: "POST",
      body: JSON.stringify(payload),
    },
    fetchFn,
  );
  if (!res.ok) return { ok: false, error: res.error, status: res.status };
  if (res.body.ok === false) {
    return {
      ok: false,
      error: asString(res.body.error, "Z3 verification or signing failed."),
      status: res.status,
    };
  }
  const inner = isRecord(res.body.result) ? res.body.result : res.body;
  const fallbackTcbStatus =
    typeof inner.trust_tier === "number"
      ? `VERIFIED (Tier ${inner.trust_tier})`
      : "VERIFIED";

  return {
    ok: true,
    data: {
      ok: true,
      tool_name: asString(inner.tool_name, payload.policy_draft.tool_name),
      module_blake3: asString(inner.module_blake3, ""),
      manifest_id: asString(inner.manifest_id, ""),
      tcb_status: asString(inner.tcb_status, fallbackTcbStatus),
      tcb_verify_us: asNumber(inner.tcb_verify_us, 0),
      policy_path: asString(inner.policy_path, ""),
      trust_manifest_path: asString(inner.trust_manifest_path, ""),
      pcc_bundle_path: asString(inner.pcc_bundle_path, ""),
    },
  };
}

export async function fetchArenaScenarios(
  fetchFn: FetchLike = fetch,
): Promise<ApiResult<ArenaScenariosResponse>> {
  const res = await fetchJsonRaw("/api/arena/scenarios", { method: "GET" }, fetchFn);
  if (!res.ok) return { ok: false, error: res.error, status: res.status };
  if (res.body.ok === false) {
    return {
      ok: false,
      error: asString(res.body.error, "Failed to load Attack Arena scenarios."),
      status: res.status,
    };
  }
  const scenarios = Array.isArray(res.body.scenarios)
    ? res.body.scenarios
        .filter(isRecord)
        .map((item) => {
          const id = asString(item.id);
          const expectedCodesArr = Array.isArray(item.expected_codes)
            ? item.expected_codes.filter((c): c is string => typeof c === "string")
            : [];
          const expectedCode =
            asString(item.expected_code) || expectedCodesArr.join(" | ");
          const rawCategory = asString(item.category);
          const category = rawCategory.trim()
            ? rawCategory
            : inferArenaScenarioCategory(id, null);

          return {
            id,
            title: asString(item.title),
            category,
            tool_name: asString(item.tool_name),
            attack_prompt: asString(item.attack_prompt),
            expected_lock:
              typeof item.expected_lock === "number" ||
              typeof item.expected_lock === "string"
                ? item.expected_lock
                : "",
            expected_code: expectedCode,
            description: asString(item.description),
          };
        })
        .filter((s) => s.id.length > 0)
    : [];
  return {
    ok: true,
    data: {
      ok: true,
      scenarios,
    },
  };
}

export async function runArenaScenario(
  scenarioId: string,
  fetchFn: FetchLike = fetch,
): Promise<ApiResult<ArenaRunResponse>> {
  const requestBody =
    scenarioId === "all" || scenarioId.trim() === ""
      ? {}
      : { scenario_id: scenarioId };

  const res = await fetchJsonRaw(
    "/api/arena/run",
    {
      method: "POST",
      body: JSON.stringify(requestBody),
    },
    fetchFn,
  );
  if (!res.ok) return { ok: false, error: res.error, status: res.status };
  if (res.body.ok === false) {
    return {
      ok: false,
      error: asString(res.body.error, "Arena scenario execution failed."),
      status: res.status,
    };
  }

  const rawList: unknown[] = Array.isArray(res.body.results)
    ? res.body.results
    : isRecord(res.body.report) && Array.isArray(res.body.report.scenarios)
      ? res.body.report.scenarios
      : [];

  const results = rawList.filter(isRecord).map((item) => {
    const verdict =
      asString(item.verdict) ||
      (item.blocked === true
        ? "BLOCKED"
        : item.blocked === false
          ? "ALLOWED"
          : "UNKNOWN");
    const blockedAsExpected =
      typeof item.blocked_as_expected === "boolean"
        ? item.blocked_as_expected
        : asBool(item.passed, false);
    const failedLock =
      typeof item.failed_lock === "number" || typeof item.failed_lock === "string"
        ? item.failed_lock
        : typeof item.actual_lock === "number" || typeof item.actual_lock === "string"
          ? item.actual_lock
          : null;
    const diagnosticCode =
      asString(item.diagnostic_code) || asString(item.actual_code);

    return {
      scenario_id: asString(item.scenario_id) || asString(item.id),
      title: asString(item.title),
      tool_name: asString(item.tool_name),
      verdict,
      blocked_as_expected: blockedAsExpected,
      failed_lock: failedLock,
      diagnostic_code: diagnosticCode,
      reason: asString(item.reason, ""),
      exec_ms: asNumber(item.exec_ms, 0),
      tcb_verify_us: asNumber(item.tcb_verify_us, 0),
      fuel_consumed: asNumber(item.fuel_consumed, 0),
      receipt: normalizeAuditReceipt(item.receipt),
    };
  });

  return {
    ok: true,
    data: {
      ok: true,
      results,
    },
  };
}

export async function fetchAuditEntries(
  fetchFn: FetchLike = fetch,
): Promise<ApiResult<AuditEntriesResponse>> {
  const res = await fetchJsonRaw("/api/audit/entries", { method: "GET" }, fetchFn);
  if (!res.ok) return { ok: false, error: res.error, status: res.status };
  if (res.body.ok === false) {
    return {
      ok: false,
      error: asString(res.body.error, "Failed to load audit ledger entries."),
      status: res.status,
    };
  }
  const entries = Array.isArray(res.body.entries)
    ? res.body.entries
        .map(normalizeAuditReceipt)
        .filter((e): e is AuditReceipt => e !== null)
    : [];
  return {
    ok: true,
    data: {
      ok: true,
      ledger_path: asString(res.body.ledger_path, ""),
      count: asNumber(res.body.count, entries.length),
      entries,
    },
  };
}

export async function verifyAuditLedger(
  fetchFn: FetchLike = fetch,
): Promise<ApiResult<AuditVerifyResponse>> {
  const res = await fetchJsonRaw("/api/audit/verify", { method: "GET" }, fetchFn);
  const body = res.ok ? res.body : res.body;
  const rep = body && isRecord(body.report) ? body.report : body;

  if (rep && typeof rep.valid === "boolean") {
    const firstError =
      typeof rep.failure_reason === "string"
        ? rep.failure_reason
        : typeof rep.first_error === "string"
          ? rep.first_error
          : typeof rep.error === "string"
            ? rep.error
            : null;
    return {
      ok: true,
      data: {
        ok: asBool(body?.ok, res.ok),
        valid: rep.valid,
        total_entries: asNumber(rep.total_entries, 0),
        verified_entries: asNumber(rep.verified_entries, 0),
        first_error: firstError,
        head_hash: typeof rep.head_hash === "string" ? rep.head_hash : null,
      },
    };
  }
  if (!res.ok) return { ok: false, error: res.error, status: res.status };
  if (res.body.ok === false) {
    return {
      ok: false,
      error: asString(res.body.error, "Audit verification failed."),
      status: res.status,
    };
  }
  return {
    ok: false,
    error: "Audit verification response omitted boolean valid status.",
  };
}

function normalizeLicenseEnvelope(
  body: Record<string, unknown>,
  defaultLicensed: boolean,
): LicenseStatusResponse {
  const lic = isRecord(body.license) ? body.license : body;
  const payload = isRecord(lic.payload) ? lic.payload : lic;

  const licensed =
    typeof lic.active === "boolean"
      ? lic.active
      : typeof lic.licensed === "boolean"
        ? lic.licensed
        : defaultLicensed;

  const tier =
    asString(payload.tier) ||
    asString(lic.tier) ||
    (licensed ? "pro_all" : "core");

  const licenseId =
    typeof payload.license_id === "string"
      ? payload.license_id
      : typeof lic.license_id === "string"
        ? lic.license_id
        : null;

  const expiresAtMs =
    typeof payload.expires_at_ms === "number"
      ? payload.expires_at_ms
      : typeof lic.expires_at_ms === "number"
        ? lic.expires_at_ms
        : null;

  const error =
    typeof lic.error === "string"
      ? lic.error
      : typeof body.error === "string"
        ? body.error
        : null;

  return {
    ok: asBool(body.ok, true),
    licensed,
    tier,
    license_id: licenseId,
    expires_at_ms: expiresAtMs,
    error,
  };
}

export async function fetchLicenseStatus(
  fetchFn: FetchLike = fetch,
): Promise<ApiResult<LicenseStatusResponse>> {
  const res = await fetchJsonRaw("/api/license/status", { method: "GET" }, fetchFn);
  if (!res.ok) return { ok: false, error: res.error, status: res.status };
  const lic = isRecord(res.body.license) ? res.body.license : res.body;
  if (
    res.body.ok === false &&
    typeof lic.active !== "boolean" &&
    typeof lic.licensed !== "boolean"
  ) {
    return {
      ok: false,
      error: asString(res.body.error, "Failed to read Pro license status."),
      status: res.status,
    };
  }
  return {
    ok: true,
    data: normalizeLicenseEnvelope(res.body, false),
  };
}

export async function activateLicense(
  token: string,
  fetchFn: FetchLike = fetch,
): Promise<ApiResult<LicenseStatusResponse>> {
  const res = await fetchJsonRaw(
    "/api/license/activate",
    {
      method: "POST",
      body: JSON.stringify({
        token: token.trim(),
      }),
    },
    fetchFn,
  );
  if (!res.ok) return { ok: false, error: res.error, status: res.status };
  if (res.body.ok === false) {
    return {
      ok: false,
      error: asString(res.body.error, "License token activation failed."),
      status: res.status,
    };
  }
  return {
    ok: true,
    data: normalizeLicenseEnvelope(res.body, true),
  };
}

export async function fetchMcpConfig(
  client: McpClientId,
  fetchFn: FetchLike = fetch,
): Promise<ApiResult<McpConfigResponse>> {
  const res = await fetchJsonRaw(
    `/api/mcp/config?client=${encodeURIComponent(client)}`,
    { method: "GET" },
    fetchFn,
  );
  if (!res.ok) return { ok: false, error: res.error, status: res.status };
  if (res.body.ok === false) {
    return {
      ok: false,
      error: asString(res.body.error, "Failed to generate MCP configuration."),
      status: res.status,
    };
  }
  const mcpObj = isRecord(res.body.mcp) ? res.body.mcp : res.body;
  const rawConfig =
    mcpObj.config !== undefined ? mcpObj.config : mcpObj.config_json;
  const configJson =
    typeof rawConfig === "string"
      ? rawConfig
      : rawConfig !== undefined
        ? JSON.stringify(rawConfig, null, 2)
        : "";
  const hint = asString(mcpObj.config_path_hint, "").trim();

  return {
    ok: true,
    data: {
      ok: true,
      client: asString(mcpObj.client, client),
      config_json: configJson,
      ...(hint ? { config_path_hint: hint } : {}),
    },
  };
}

export async function downloadAuditExport(
  format: "json" | "html",
  fetchFn: FetchLike = fetch,
): Promise<ApiResult<{ filename: string }>> {
  const url = `/api/audit/export?format=${format}`;
  let response: Response;
  try {
    response = await apiFetch(url, { method: "GET" }, fetchFn);
  } catch (err) {
    const detail = err instanceof Error ? err.message : String(err);
    return {
      ok: false,
      error: `Export request failed (${detail}). ${OFFLINE_HINT}`,
    };
  }
  if (!response.ok) {
    let message = `Export failed with HTTP ${response.status}`;
    try {
      const text = await response.text();
      const parsed: unknown = JSON.parse(text);
      if (isRecord(parsed) && typeof parsed.error === "string") {
        message = parsed.error;
      }
    } catch {
      // keep status message
    }
    return { ok: false, error: message, status: response.status };
  }

  const contentDisposition = response.headers.get("Content-Disposition") ?? "";
  const match = contentDisposition.match(/filename="?([^";]+)"?/i);
  const filename =
    match?.[1] ??
    (format === "html"
      ? "axiom-gate-compliance-report.html"
      : "axiom-gate-audit-bundle.json");

  const blob = await response.blob();
  const objectUrl = URL.createObjectURL(blob);
  const anchor = document.createElement("a");
  anchor.href = objectUrl;
  anchor.download = filename;
  document.body.appendChild(anchor);
  anchor.click();
  anchor.remove();
  window.setTimeout(() => URL.revokeObjectURL(objectUrl), 1000);
  return { ok: true, data: { filename } };
}
