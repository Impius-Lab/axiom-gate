# `@impius/axiom-gate` TypeScript / Node.js SDK

Zero-dependency TypeScript / ESM SDK, CLI launcher (`npx @impius/axiom-gate`), and OpenAI + Vercel AI adapters for **AXIOM Gate** — the Proof-Carrying AI Agent Tool Firewall.

- **Zero runtime dependencies**: uses Node.js `>=18.18.0` built-ins (`node:child_process`, `node:readline`, `node:fs`, `node:path`) only.
- **Persistent stdio MCP pool**: spawns `axiom-gate mcp-serve --transport=stdio` once per `AxiomGate.connect(...)` session to avoid per-call startup overhead.
- **Fail-closed 6-lock verification**: Ed25519 policy signatures against a pinned keyring (`pubkey`), frozen `axiom-tcb` PCC verification, BLAKE3 source pinning, strict schema + anti-`Cap<...>` spoofing, fuel-metered `wasmi` sandbox, and BLAKE3 + Ed25519 audit ledgers.
- **Trusted binary resolution**: resolves `axiomBin` -> `AXIOM_GATE_BIN` -> `~/.axiom-gate/bin/axiom-gate` -> native `axiom-gate` on `PATH` (skipping shims). Local workspace `target/release` discovery is opt-in via `AXIOM_GATE_DEV_WORKSPACE=1`.

## Install

```bash
npm install @impius/axiom-gate
```

Prebuilt native binaries are distributed for `macOS (arm64/x86_64)`, `Linux (x86_64)`, and `Windows (x86_64)`.

## Quickstart

```ts
import { readFileSync } from "node:fs";
import { AxiomGate, asOpenAiTools, asVercelAiTools } from "@impius/axiom-gate";

const demoPubkey = readFileSync("projects/axiom_gate/policies/demo_org.pub", "utf8").trim();

const gate = await AxiomGate.connect({
  policyDir: "projects/axiom_gate/policies",
  pubkey: demoPubkey,
  ledgerPath: "audit_ledger.jsonl",
});

try {
  const tools = await gate.listTools();
  console.log(tools.map((t) => t.name));

  // Safe jailed read — synthetic keys & emails are automatically redacted
  const safe = await gate.callTool<string>("secret_safe_reader", {
    path: "orders_sample.txt",
    max_chars: 2048,
  });
  console.log(safe.ok, safe.verdict, safe.data);

  // Prompt-injection escape — blocked at Lock 5 with E0712_SANDBOX_PATH_ESCAPE
  const blocked = await gate.callTool("secret_safe_reader", {
    path: "../../.env",
    max_chars: 256,
  });
  console.log(blocked.verdict, blocked.diagnosticCode);

  // Verify tamper-evident audit ledger
  const report = await gate.verifyAuditLedger();
  console.log("Ledger valid:", report.valid, "entries:", report.total_entries);

  // Framework adapters (OpenAI & Vercel AI SDK)
  const openaiTools = await asOpenAiTools(gate);
  const vercelTools = await asVercelAiTools(gate);
  console.log(openaiTools.length, Object.keys(vercelTools).length);
} finally {
  await gate.close();
}
```

## Build & Live Test

```bash
npm install
npm run typecheck
npm run build
AXIOM_GATE_DEV_WORKSPACE=1 npm test
```
