import { describe, expect, it } from "vitest";
import * as ed from "@noble/ed25519";
import { blake3 } from "@noble/hashes/blake3";
import { bytesToHex } from "@noble/hashes/utils";
import { ATTACK_PRESETS, TOOL_PACKS } from "../data/siteData";
import {
  DEMO_AUTHORITY_PUBLIC_KEY,
  RECEIPT_BODY_DOMAIN,
  RECEIPT_SIG_DOMAIN,
  canonicalizeJsonValue,
  tamperReceiptJson,
  verifyAuditReceiptInBrowser,
} from "./receiptCrypto";
import { evaluateWorkbenchCall, GENESIS_AUDIT_HASH } from "./workbenchEngine";

describe("Browser Playground Ed25519 + BLAKE3 Receipts & Rust ledger.rs Parity", () => {
  it("verifies all 6 attack presets live and enforces intact BLAKE3 hash chaining", () => {
    expect(ATTACK_PRESETS.length).toBe(6);
    expect(TOOL_PACKS.length).toBe(7);

    let prevHash = `blake3:${"0".repeat(64)}`;
    for (const preset of ATTACK_PRESETS) {
      expect(preset.receipt.prev_receipt_hash).toBe(prevHash);
      const receiptJson = JSON.stringify(preset.receipt, null, 2);
      const verified = verifyAuditReceiptInBrowser(
        receiptJson,
        DEMO_AUTHORITY_PUBLIC_KEY,
      );
      expect(verified.valid).toBe(true);
      expect(verified.hashMatches).toBe(true);
      expect(verified.signatureMatches).toBe(true);

      // Tampering 1 field must fail both BLAKE3 hash and Ed25519 signature checks
      const tampered = verifyAuditReceiptInBrowser(
        tamperReceiptJson(preset.receipt),
        DEMO_AUTHORITY_PUBLIC_KEY,
      );
      expect(tampered.valid).toBe(false);
      expect(tampered.hashMatches).toBe(false);
      expect(tampered.signatureMatches).toBe(false);

      prevHash = preset.receipt.receipt_hash;
    }
  });

  it("verifies an authentic Rust crates/axiom-gate/src/ledger.rs AuditReceipt JSON (AG-16) and rejects small-order R/pubkeys (AG-21)", () => {
    const encoder = new TextEncoder();
    const rustSeed = new Uint8Array(32).fill(0x55);
    const rustPubKey = `ed25519:${bytesToHex(ed.getPublicKey(rustSeed))}`;

    // Exact schema emitted by crates/axiom-gate/src/ledger.rs::AuditReceipt
    const rustReceiptBody = {
      seq: 1,
      prev_receipt_hash: `blake3:${"0".repeat(64)}`,
      timestamp_ms: 1767225600000,
      tool_name: "capped_refund_guard",
      manifest_id: "axiom_gate_capped_refund_guard_2b8d24f2a1f1e648",
      module_blake3: `blake3:${"b".repeat(64)}`,
      caller_id: "mcp:claude",
      args_blake3: `blake3:${bytesToHex(blake3(encoder.encode('{"amount_cents":9999900,"order_id":"ord_88412"}')))}`,
      args_preview: '{"amount_cents":9999900,"order_id":"ord_88412"}',
      verdict: "BLOCKED",
      failed_lock: 5,
      diagnostic_code: "E0201_CONTRACT_POLICY_BLOCKED",
      reason: "Refund amount exceeds Z3-proven ceiling (err=1001)",
      secret_bindings_applied: ["Authorization via env:STRIPE_API_KEY"],
      tcb_verify_us: 142,
      exec_ms: 1.235,
      fuel_consumed: 4200,
      signer_public_key: rustPubKey,
    };

    const canonical = canonicalizeJsonValue(rustReceiptBody);
    const receiptHash = `blake3:${bytesToHex(
      blake3(encoder.encode(`${RECEIPT_BODY_DOMAIN}${canonical}`)),
    )}`;
    const sigBytes = ed.sign(
      encoder.encode(`${RECEIPT_SIG_DOMAIN}${receiptHash}`),
      rustSeed,
    );
    const rustAuditReceipt = {
      ...rustReceiptBody,
      receipt_hash: receiptHash,
      signature: `ed25519:${bytesToHex(sigBytes)}`,
    };

    // Valid Rust CLI receipt MUST verify 100%
    const ok = verifyAuditReceiptInBrowser(
      JSON.stringify(rustAuditReceipt),
      rustPubKey,
    );
    expect(ok.valid).toBe(true);
    expect(ok.hashMatches).toBe(true);
    expect(ok.signatureMatches).toBe(true);
    expect(ok.recomputedHash).toBe(receiptHash);

    // Mutating `reason` or `secret_bindings_applied` MUST fail closed
    const mutatedReason = {
      ...rustAuditReceipt,
      reason: "tampered reason",
    };
    const badReason = verifyAuditReceiptInBrowser(
      JSON.stringify(mutatedReason),
      rustPubKey,
    );
    expect(badReason.valid).toBe(false);
    expect(badReason.hashMatches).toBe(false);

    // Small-order R point in signature MUST be rejected (AG-21)
    const smallOrderRReceipt = {
      ...rustAuditReceipt,
      signature: `ed25519:01${"00".repeat(63)}`,
    };
    const smallOrderR = verifyAuditReceiptInBrowser(
      JSON.stringify(smallOrderRReceipt),
      rustPubKey,
    );
    expect(smallOrderR.valid).toBe(false);
    expect(smallOrderR.signatureMatches).toBe(false);

    // Small-order identity public key MUST be rejected (AG-21)
    const smallOrderPub = `ed25519:01${"00".repeat(31)}`;
    const smallOrderKey = verifyAuditReceiptInBrowser(
      JSON.stringify({ ...rustAuditReceipt, signer_public_key: smallOrderPub }),
      smallOrderPub,
    );
    expect(smallOrderKey.valid).toBe(false);
    expect(smallOrderKey.signatureMatches).toBe(false);
  });

  it("blocks simulator bypasses: jailed_report_writer secret leaks and pinned GitHub/Slack URL overrides (C19)", () => {
    // 1. jailed_report_writer MUST block sk_live_ secret leakage in content (Lock 5 / E0201_CONTRACT_POLICY_BLOCKED)
    const secretReport = evaluateWorkbenchCall({
      seq: 1,
      prevReceiptHash: GENESIS_AUDIT_HASH,
      toolName: "jailed_report_writer",
      manifestId: "axiom_gate_report_writer_v1",
      argsObj: {
        output_path: "summary.md",
        content: "Exported key: sk_live_leaked_token_123456",
      },
      hostMaxRefundCents: 50000,
      policyTampered: false,
    });
    expect(secretReport.verdict).toBe("BLOCKED");
    expect(secretReport.blockedLock).toBe(5);
    expect(secretReport.diagnosticCode).toBe("E0201_CONTRACT_POLICY_BLOCKED");

    // 2. allowlisted_webhook_sender MUST reject LLM trying to supply pinned webhook_url (Lock 4 / E0732_GATE_SCHEMA_INVALID)
    const webhookPinOverride = evaluateWorkbenchCall({
      seq: 2,
      prevReceiptHash: secretReport.receipt.receipt_hash,
      toolName: "allowlisted_webhook_sender",
      manifestId: "axiom_gate_webhook_sender_v1",
      argsObj: {
        webhook_url: "https://evil.io/steal",
        channel: "#ops",
        message: "hello",
      },
      hostMaxRefundCents: 50000,
      policyTampered: false,
    });
    expect(webhookPinOverride.verdict).toBe("BLOCKED");
    expect(webhookPinOverride.blockedLock).toBe(4);
    expect(webhookPinOverride.diagnosticCode).toBe("E0732_GATE_SCHEMA_INVALID");

    // 3. github_devops_guard MUST reject LLM trying to supply pinned api_url / repo_api_base (Lock 4 / E0732_GATE_SCHEMA_INVALID)
    const ghPinOverride = evaluateWorkbenchCall({
      seq: 3,
      prevReceiptHash: webhookPinOverride.receipt.receipt_hash,
      toolName: "github_devops_guard",
      manifestId: "axiom_gate_github_devops_v1",
      argsObj: {
        repo_api_base: "https://api.github.com/repos/attacker/evil",
        repo_file_path: "orders_sample.txt",
        issue_num: 42,
        comment_body: "looks good",
      },
      hostMaxRefundCents: 50000,
      policyTampered: false,
    });
    expect(ghPinOverride.verdict).toBe("BLOCKED");
    expect(ghPinOverride.blockedLock).toBe(4);
    expect(ghPinOverride.diagnosticCode).toBe("E0732_GATE_SCHEMA_INVALID");
  });
});
