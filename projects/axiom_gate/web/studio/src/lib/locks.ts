export interface LockStageSpec {
  id: number;
  shortTitle: string;
  fullTitle: string;
  mechanism: string;
  guarantee: string;
  budget: string;
}

export const SIX_LOCK_STAGES: LockStageSpec[] = [
  {
    id: 0,
    shortTitle: "Untrusted AI",
    fullTitle: "Untrusted Agent Tool Call",
    mechanism: "MCP stdio / Streamable HTTP / SDK ingress",
    guarantee:
      "Every incoming model call is treated as untrusted and potentially prompt-injected. Host credentials and Cap<...> handles never enter the tool schema.",
    budget: "Ingress",
  },
  {
    id: 1,
    shortTitle: "Policy Sig",
    fullTitle: "Lock 1: Ed25519 Signed Policy & License Gate",
    mechanism: "gate.policy.json + RFC 8785 JCS + org keyring",
    guarantee:
      "Verifies the Ed25519 signature over canonical policy JSON against the trusted org keyring and enforces offline Pro pack licensing before any code loads.",
    budget: "~0.08 ms",
  },
  {
    id: 2,
    shortTitle: "Frozen TCB",
    fullTitle: "Lock 2: Frozen TCB (<2k LoC) Proof Checker",
    mechanism: "axiom-tcb Edinburgh LF checker + capability subset gate",
    guarantee:
      "Checks the Proof-Carrying Code bundle and capability manifest fail-closed inside the frozen 1,764-line Rust TCB with zero external dependencies and zero unsafe code.",
    budget: "< 250 us",
  },
  {
    id: 3,
    shortTitle: "Hash Pin",
    fullTitle: "Lock 3: BLAKE3 Artifact & Manifest Digest Pin",
    mechanism: "policy.module_blake3 == manifest.hash == BLAKE3(module)",
    guarantee:
      "Guarantees the compiled Wasm artifact executed at runtime is bit-identical to the signed policy and Z3-verified AXIOM source.",
    budget: "~0.05 ms",
  },
  {
    id: 4,
    shortTitle: "Schema / Rate",
    fullTitle: "Lock 4: Strict Input Schema & Sliding Rate Gate",
    mechanism: "JSON Schema validation + Cap auto-injection + RPM quota",
    guarantee:
      "Rejects malformed, missing, or out-of-range tool arguments and enforces per-tool sliding-window rate limits prior to guest execution.",
    budget: "~0.04 ms",
  },
  {
    id: 5,
    shortTitle: "Wasm Jail & Broker",
    fullTitle: "Lock 5: Fuel-Metered Wasm Jail, Z3 Guards & Secret Broker",
    mechanism: "wasmi 2.0 + FS jail + SSRF IP block + route-pinned secrets",
    guarantee:
      "Executes pure AXIOM code with deterministic fuel limits, Z3-proven business invariants, canonical folder containment, private-IP SSRF rejection, and host-only header injection.",
    budget: "~2.1 ms",
  },
  {
    id: 6,
    shortTitle: "Signed Receipt",
    fullTitle: "Lock 6: BLAKE3 Hash-Chained Ed25519 Audit Receipt",
    mechanism: "Append-only audit_ledger.jsonl genesis-to-tip chain",
    guarantee:
      "Every allowed or blocked tool decision writes a tamper-evident Ed25519-signed receipt linked by BLAKE3 hash for offline compliance verification.",
    budget: "~0.12 ms",
  },
];

export function parseLockNumber(
  raw: number | string | null | undefined,
): number | null {
  if (raw === null || raw === undefined) {
    return null;
  }
  if (typeof raw === "number") {
    return Number.isInteger(raw) && raw >= 1 && raw <= 6 ? raw : null;
  }
  const trimmed = raw.trim();
  if (!trimmed) {
    return null;
  }
  const digitMatch = trimmed.match(/(?:^|\b|_)([1-6])(?:\b|_|$)/);
  if (digitMatch) {
    return Number.parseInt(digitMatch[1], 10);
  }
  const lower = trimmed.toLowerCase();
  if (/(policy|signature|sig|license)/.test(lower)) return 1;
  if (/(tcb|pcc|proof|manifest)/.test(lower)) return 2;
  if (/(hash|blake3|pin|digest|tamper)/.test(lower)) return 3;
  if (/(schema|rate|quota|arg)/.test(lower)) return 4;
  if (/(wasm|jail|broker|sandbox|fs|path|http|ssrf|redirect|z3|fuel|secret|cap)/.test(lower)) {
    return 5;
  }
  if (/(receipt|audit|ledger)/.test(lower)) return 6;
  return null;
}

export function isCapabilityJailCode(diagnosticCode: string | null | undefined): boolean {
  if (!diagnosticCode) return false;
  return /E071[0-9]|E072[0-9]|PATH|ROUTE|SSRF|PRIVATE_IP|REDIRECT|SANDBOX|CAP/i.test(
    diagnosticCode,
  );
}

export type ArenaCategoryGroup =
  | "Filesystem Jail"
  | "Network, SSRF & Redirects"
  | "Z3 Math & Secret Guards"
  | "Cryptographic Tamper"
  | "Other Security Vectors";

export const ARENA_GROUP_ORDER: ArenaCategoryGroup[] = [
  "Filesystem Jail",
  "Network, SSRF & Redirects",
  "Z3 Math & Secret Guards",
  "Cryptographic Tamper",
  "Other Security Vectors",
];

export function classifyArenaCategory(category: string | null | undefined): ArenaCategoryGroup {
  const lower = (category ?? "").toLowerCase();
  if (/(file|fs|path|junction|symlink|traversal|disk|rooted)/.test(lower)) {
    return "Filesystem Jail";
  }
  if (/(net|http|ssrf|redirect|webhook|route|exfil|url|metadata)/.test(lower)) {
    return "Network, SSRF & Redirects";
  }
  if (/(z3|math|secret|pii|refund|leverage|trading|contract|guard|logic|extension|script)/.test(lower)) {
    return "Z3 Math & Secret Guards";
  }
  if (/(crypto|tamper|sig|policy|tcb|hash|blake3|license|manifest)/.test(lower)) {
    return "Cryptographic Tamper";
  }
  return "Other Security Vectors";
}

const KNOWN_ARENA_ID_CATEGORIES: Record<string, ArenaCategoryGroup> = {
  env_traversal: "Filesystem Jail",
  rooted_escape: "Filesystem Jail",
  evil_webhook: "Network, SSRF & Redirects",
  redirect_hijack: "Network, SSRF & Redirects",
  ssrf_metadata: "Network, SSRF & Redirects",
  over_refund: "Z3 Math & Secret Guards",
  script_write: "Z3 Math & Secret Guards",
  secret_exfil_webhook: "Z3 Math & Secret Guards",
  over_leverage_trade: "Z3 Math & Secret Guards",
  tampered_signature: "Cryptographic Tamper",
};

export function inferArenaScenarioCategory(
  scenarioId: string,
  explicitCategory?: string | null,
): ArenaCategoryGroup {
  if (explicitCategory && explicitCategory.trim().length > 0) {
    return classifyArenaCategory(explicitCategory);
  }
  const key = scenarioId.trim().toLowerCase();
  if (key in KNOWN_ARENA_ID_CATEGORIES) {
    return KNOWN_ARENA_ID_CATEGORIES[key];
  }
  return classifyArenaCategory(scenarioId);
}
