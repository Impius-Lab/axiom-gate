import { renderToStaticMarkup } from "react-dom/server";
import { describe, expect, it } from "vitest";
import { AuditLedgerView } from "./AuditLedgerView";
import { SixLockSchematic } from "./SixLockSchematic";
import { ToolVaultView } from "./ToolVaultView";
import type { ToolSummary } from "../types/studio";

describe("SixLockSchematic SVG rendering", () => {
  it("renders all 6 locks in idle mode with canonical titles", () => {
    const html = renderToStaticMarkup(<SixLockSchematic tcbLoc={1764} />);
    expect(html).toContain("Untrusted AI");
    expect(html).toContain("Policy Sig");
    expect(html).toContain("Frozen TCB");
    expect(html).toContain("Hash Pin");
    expect(html).toContain("Schema / Rate");
    expect(html).toContain("Wasm Jail &amp; Broker");
    expect(html).toContain("Signed Receipt");
    expect(html).toContain("1,764 LoC");
  });

  it("highlights passed locks in emerald, blocking lock in vermilion, and draws Lock 6 bypass arc", () => {
    const html = renderToStaticMarkup(
      <SixLockSchematic
        blockedLock={5}
        verdict="BLOCKED"
        diagnosticCode="E0726"
        execMs={1.85}
        tcbVerifyUs={190}
        tcbLoc={1764}
      />,
    );
    expect(html).toContain('data-blocked-lock="5"');
    expect(html).toContain('data-lock-id="1" data-lock-status="passed"');
    expect(html).toContain('data-lock-id="4" data-lock-status="passed"');
    expect(html).toContain('data-lock-id="5" data-lock-status="stopped"');
    expect(html).toContain('data-lock-id="6" data-lock-status="receipt-logged"');
    expect(html).toContain('data-testid="audit-bypass-arc"');
    expect(html).toContain("#14634A");
    expect(html).toContain("#B83227");
    expect(html).toContain("E0726");
  });

  it("marks all 6 locks emerald on ALLOWED verdict without bypass arc", () => {
    const html = renderToStaticMarkup(
      <SixLockSchematic blockedLock={null} verdict="ALLOWED" execMs={2.1} />,
    );
    expect(html).toContain('data-lock-id="1" data-lock-status="passed"');
    expect(html).toContain('data-lock-id="5" data-lock-status="passed"');
    expect(html).toContain('data-lock-id="6" data-lock-status="receipt-logged"');
    expect(html).not.toContain('data-testid="audit-bypass-arc"');
  });
});

describe("Studio View SSR smoke checks", () => {
  it("renders ToolVaultView permission slips with ENV BOUND / ENV MISSING badges only", () => {
    const sampleTool: ToolSummary = {
      tool_name: "capped_refund_guard",
      pack_tier: "core",
      description: "Issues bounded refunds",
      entry_function: "process_refund",
      module_path: "tools/core/capped_refund_guard.axiom",
      trust_manifest_path: "tools/core/capped_refund_guard.trust.jsonld",
      pcc_bundle_path: "tools/core/capped_refund_guard.pcc.json",
      module_blake3: "blake3:0123456789abcdef0123456789abcdef",
      manifest_id: "axiom_gate_capped_refund_v1",
      execution_backend: "wasm",
      fuel_limit: 50_000_000,
      rate_limit_per_minute: 30,
      allowed_capabilities: ["net.http", "fs.read"],
      formal_invariants: ["amount_cents <= max_refund_cents || ret == Err(1001)"],
      sandbox: {
        allow_dirs: ["./data/refund_logs"],
        allow_routes: [
          {
            scheme: "https",
            method: "POST",
            host_port: "api.stripe.com:443",
            path_prefix: "/v1/refunds",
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
            value_prefix: "Bearer ",
            env_present: true,
          },
          {
            scheme: "https",
            host_port: "api.stripe.com:443",
            path_prefix: "/v1/refunds",
            header_name: "X-Secondary",
            env_var: "BACKUP_KEY",
            value_prefix: "",
            env_present: false,
          },
        ],
      },
      input_schema: { type: "object" },
      arg_mapping: ["order_id"],
      signer_public_key: "ed25519:aabbcc",
      policy_verified: true,
      tcb_verified: true,
      license_unlocked: true,
    };

    const html = renderToStaticMarkup(
      <ToolVaultView
        tools={[sampleTool]}
        policyDir="./projects/axiom_gate"
        loading={false}
        error={null}
        license={{ ok: true, licensed: false, tier: "core" }}
        licenseLoading={false}
        onRefreshAll={async () => {}}
        onOpenMcpModal={() => {}}
        onEditInComposer={() => {}}
        onInspectInArena={() => {}}
        onNotify={() => {}}
      />,
    );

    expect(html).toContain("capped_refund_guard");
    expect(html).toContain("Policy Ed25519");
    expect(html).toContain("TCB &lt;2k LoC");
    expect(html).toContain("ENV BOUND");
    expect(html).toContain("ENV MISSING");
    expect(html).toContain("POST https://api.stripe.com:443/v1/refunds");
  });

  it("renders AuditLedgerView export routes and receipt row fields", () => {
    const html = renderToStaticMarkup(
      <AuditLedgerView
        entries={[
          {
            seq: 7,
            timestamp_ms: 1767268801000,
            tool_name: "secret_safe_reader",
            verdict: "BLOCKED",
            failed_lock: 5,
            diagnostic_code: "E0712",
            tcb_verify_us: 184,
            exec_ms: 1.75,
            receipt_hash: "blake3:abcdef0123456789abcdef0123456789",
          },
        ]}
        ledgerPath="./audit_ledger.jsonl"
        loading={false}
        error={null}
        onRefresh={async () => {}}
        onNotify={() => {}}
      />,
    );

    expect(html).toContain("/api/audit/export?format=html");
    expect(html).toContain("/api/audit/export?format=json");
    expect(html).toContain("Verify Hash Chain");
    expect(html).toContain("#7");
    expect(html).toContain("E0712");
    expect(html).toContain("Lock 5");
  });
});
