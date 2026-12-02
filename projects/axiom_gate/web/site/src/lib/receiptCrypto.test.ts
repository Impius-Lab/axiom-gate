import { describe, expect, it } from "vitest";
import { ATTACK_PRESETS, TOOL_PACKS } from "../data/siteData";
import {
  DEMO_AUTHORITY_PUBLIC_KEY,
  tamperReceiptJson,
  verifyAuditReceiptInBrowser,
} from "./receiptCrypto";

describe("Browser Playground Ed25519 + BLAKE3 Receipts", () => {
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
});
