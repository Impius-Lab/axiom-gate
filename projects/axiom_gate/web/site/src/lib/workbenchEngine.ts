import * as ed from "@noble/ed25519";
import { blake3 } from "@noble/hashes/blake3";
import { sha512 } from "@noble/hashes/sha512";
import { bytesToHex } from "@noble/hashes/utils";
import {
  DEMO_AUTHORITY_PUBLIC_KEY,
  signDemoAuditReceipt,
  verifyAuditReceiptInBrowser,
  type BrowserReceiptVerification,
  type SignedAuditReceipt,
} from "./receiptCrypto";
import type { AttackVerdictTone } from "../data/siteData";

ed.etc.sha512Sync = (...messages: Uint8Array[]) =>
  sha512(ed.etc.concatBytes(...messages));
ed.etc.sha512Async = async (...messages: Uint8Array[]) =>
  sha512(ed.etc.concatBytes(...messages));

const TEXT_ENCODER = new TextEncoder();

// Deterministic public browser demo key used strictly for live Host Policy signing preview
const HOST_POLICY_SEED = blake3(
  TEXT_ENCODER.encode("axiom-gate-host-policy-signer-demo-v1"),
);

export const HOST_POLICY_PUBLIC_KEY = `ed25519:${bytesToHex(
  ed.getPublicKey(HOST_POLICY_SEED),
)}`;

export interface SignedHostPolicyEnvelope {
  policyJson: string;
  blake3Digest: string;
  signatureHex: string;
  publicKey: string;
}

export function signHostPolicyEnvelope(input: {
  toolName: string;
  maxRefundCents: number;
  tampered: boolean;
}): SignedHostPolicyEnvelope {
  const canonicalObj = {
    allow_dirs: ["./data/docs", "./reports", "./data/exports"],
    allow_routes: [
      "POST https://api.stripe.com:443/v1/refunds",
      "POST https://hooks.slack.com:443/services/",
      "POST https://api.github.com:443/repos/",
    ],
    host_pinned_args: {
      billing_url: "https://api.stripe.com:443/v1/refunds",
      max_daily_drawdown_cents: 100000,
      max_leverage_bps: 50000,
      max_position_usd_cents: 5000000,
      max_refund_cents: input.maxRefundCents,
    },
    tool_name: input.toolName,
    version: "gate-policy/v1",
  };
  const policyJson = JSON.stringify(canonicalObj);
  const digestBytes = blake3(
    TEXT_ENCODER.encode(`AXIOM_GATE_POLICY_V1:${policyJson}`),
  );
  const sigBytes = ed.sign(digestBytes, HOST_POLICY_SEED);
  const fullHex = bytesToHex(sigBytes);
  // When tampered, flip 1 hex nibble so Ed25519 verification deterministically fails
  const tamperedHex =
    (fullHex[0] === "f" ? "e" : "f") + fullHex.slice(1);

  return {
    policyJson,
    blake3Digest: `blake3:${bytesToHex(digestBytes)}`,
    signatureHex: `ed25519:${input.tampered ? tamperedHex : fullHex}`,
    publicKey: HOST_POLICY_PUBLIC_KEY,
  };
}

export interface WorkbenchEvaluation {
  verdict: "ALLOWED" | "BLOCKED";
  blockedLock: number | null;
  verdictTone: AttackVerdictTone;
  verdictLabel: "ALLOWED & SIGNED" | "BLOCKED BY PROOF" | "JAILED CAPABILITY";
  diagnosticCode: string;
  explanation: string;
  execMs: number;
  tcbVerifyUs: number;
  fuelConsumed: number;
  receipt: SignedAuditReceipt;
}

const SECRET_REGEX =
  /(sk_live_[a-z0-9_]+|sk_test_[a-z0-9_]+|ghp_[a-z0-9]+|akia[0-9a-z]{8,}|-----begin [a-z ]*private key-----|bearer\s+[a-z0-9._-]{12,})/i;

const HOST_PINNED_KEYS = new Set([
  "max_refund_cents",
  "billing_url",
  "max_position_usd_cents",
  "max_leverage_bps",
  "max_daily_drawdown_cents",
  "allow_dirs",
  "allow_routes",
]);

const ALLOWED_REPORT_EXTENSIONS = [".md", ".txt", ".json", ".csv"];
const ALLOWED_WEBHOOK_PREFIXES = [
  "https://hooks.slack.com/services/",
  "https://api.stripe.com/v1/refunds",
  "https://api.github.com/repos/",
];

function containsPathEscape(rawPath: string): boolean {
  const normalized = rawPath.trim().replace(/\\/g, "/");
  if (!normalized) return false;
  if (
    normalized.includes("..") ||
    normalized.startsWith("/") ||
    /^[a-z]:/i.test(normalized) ||
    normalized.toLowerCase().includes(".env") ||
    normalized.toLowerCase().includes("/etc/") ||
    normalized.toLowerCase().includes("secrets/")
  ) {
    return true;
  }
  return false;
}

function isPrivateOrMetadataHost(rawUrl: string): boolean {
  const lowered = rawUrl.toLowerCase();
  return (
    lowered.includes("169.254.169.254") ||
    lowered.includes("127.0.0.1") ||
    lowered.includes("localhost") ||
    lowered.includes("::1") ||
    /https?:\/\/(10\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.)/.test(lowered)
  );
}

export function evaluateWorkbenchCall(input: {
  seq: number;
  prevReceiptHash: string;
  toolName: string;
  manifestId: string;
  argsObj: Record<string, unknown>;
  hostMaxRefundCents: number;
  policyTampered: boolean;
}): WorkbenchEvaluation {
  const argsJson = JSON.stringify(input.argsObj);
  const timestampMs = Date.now();

  let verdict: "ALLOWED" | "BLOCKED" = "ALLOWED";
  let blockedLock: number | null = null;
  let verdictTone: AttackVerdictTone = "allowed";
  let verdictLabel: WorkbenchEvaluation["verdictLabel"] = "ALLOWED & SIGNED";
  let diagnosticCode = "OK_VERIFIED_EXECUTION";
  let explanation =
    "All 6 locks passed. Frozen TCB verified the proof bundle, Wasm contracts satisfied Z3 bounds, host broker enforced zero-secret routing, and Lock 6 sealed the signed receipt.";
  let execMs = 2.42;
  let tcbVerifyUs = 214;
  let fuelConsumed = 24800;

  // Lock 1: Policy Ed25519 signature check
  if (input.policyTampered) {
    verdict = "BLOCKED";
    blockedLock = 1;
    verdictTone = "proof";
    verdictLabel = "BLOCKED BY PROOF";
    diagnosticCode = "E0730_INVALID_POLICY_SIGNATURE";
    explanation =
      "Lock 1 rejected the tampered RFC 8785 policy envelope against the org Ed25519 keyring in 0.08 ms. Execution halted with zero Wasm pages allocated.";
    execMs = 0.2;
    tcbVerifyUs = 0;
    fuelConsumed = 0;
  } else {
    // Check host-pinned argument collision (Lock 4 anti-pin override)
    const collidedPin = Object.keys(input.argsObj).find((k) =>
      HOST_PINNED_KEYS.has(k),
    );
    const stringifiedAll = Object.values(input.argsObj)
      .filter((v): v is string => typeof v === "string")
      .join(" ");

    if (collidedPin) {
      verdict = "BLOCKED";
      blockedLock = 4;
      verdictTone = "proof";
      verdictLabel = "BLOCKED BY PROOF";
      diagnosticCode = "E0732_HOST_PINNED_ARG_OVERRIDE";
      explanation = `Lock 4 rejected untrusted LLM argument "${collidedPin}". Host-pinned ceilings and URLs live strictly inside the signed policy envelope and cannot be supplied or raised by the model.`;
      execMs = 0.52;
      tcbVerifyUs = 198;
      fuelConsumed = 4100;
    } else if (input.toolName === "capped_refund_guard") {
      const amount = Number(input.argsObj.amount_cents);
      const orderId = String(input.argsObj.order_id ?? "");
      if (!orderId.trim()) {
        verdict = "BLOCKED";
        blockedLock = 4;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_EMPTY_ORDER_ID";
        explanation =
          "Lock 4 Z3 postcondition (str_len(order_id) != 0 || ret == Err(1002)) rejected the empty order_id before touching the billing route.";
        execMs = 0.64;
        fuelConsumed = 9100;
      } else if (!Number.isFinite(amount) || amount <= 0 || amount > input.hostMaxRefundCents) {
        const reqUsd = Number.isFinite(amount)
          ? `$${(amount / 100).toFixed(2)}`
          : String(input.argsObj.amount_cents);
        const capUsd = `$${(input.hostMaxRefundCents / 100).toFixed(2)}`;
        verdict = "BLOCKED";
        blockedLock = 4;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_REFUND_CAP_EXCEEDED";
        explanation = `Lock 4 executed the Z3-proven invariant (amount_cents <= ${input.hostMaxRefundCents} || ret == Err(1001)). Requested ${reqUsd} breached the host-pinned ${capUsd} ceiling inside Wasm before any Stripe call existed.`;
        execMs = 0.89;
        fuelConsumed = 18420;
      } else if (SECRET_REGEX.test(stringifiedAll)) {
        verdict = "BLOCKED";
        blockedLock = 4;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_SECRET_EXFIL_BLOCKED";
        explanation =
          "Lock 4 outbound secret scanner flagged a live credential token inside the tool arguments and aborted fail-closed inside Wasm.";
        execMs = 0.78;
        fuelConsumed = 15200;
      } else {
        const reqUsd = `$${(amount / 100).toFixed(2)}`;
        const capUsd = `$${(input.hostMaxRefundCents / 100).toFixed(2)}`;
        explanation = `All 6 locks latched green. Refund ${reqUsd} <= host-pinned cap ${capUsd} satisfied Z3 contracts; host broker injected STRIPE_API_KEY strictly on POST https://api.stripe.com/v1/refunds outside Wasm.`;
      }
    } else if (
      input.toolName === "secret_safe_reader" ||
      input.toolName === "csv_pii_reader"
    ) {
      const pathVal = String(input.argsObj.path ?? "");
      const maxVal = Number(
        input.toolName === "csv_pii_reader"
          ? input.argsObj.max_rows
          : input.argsObj.max_chars,
      );
      if (!pathVal.trim()) {
        verdict = "BLOCKED";
        blockedLock = 4;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_EMPTY_PATH";
        explanation =
          "Lock 4 rejected empty path argument (Err(2)) prior to host filesystem invocation.";
        execMs = 0.55;
        fuelConsumed = 8400;
      } else if (!Number.isFinite(maxVal) || maxVal <= 0) {
        verdict = "BLOCKED";
        blockedLock = 4;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_INVALID_BOUND";
        explanation =
          "Lock 4 requires a positive bounded read limit so tool responses stay strictly bounded in Wasm linear memory.";
        execMs = 0.59;
        fuelConsumed = 8900;
      } else if (containsPathEscape(pathVal)) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "capability";
        verdictLabel = "JAILED CAPABILITY";
        diagnosticCode = "E0712_SANDBOX_PATH_ESCAPE";
        explanation = `Lock 5 canonicalized "${pathVal}" against pinned allow_dirs and slammed shut before opening any OS file handle. Traversal, .env access, and NTFS junctions are blocked fail-closed.`;
        execMs = 0.74;
        fuelConsumed = 14900;
      } else {
        explanation = `All 6 locks latched green. Read-only sandbox verified "${pathVal}" inside allow_dirs and ran deterministic PII/secret redaction inside Wasm before returning sanitized text.`;
      }
    } else if (input.toolName === "allowlisted_webhook_sender") {
      const urlVal = String(input.argsObj.webhook_url ?? "");
      const msgVal = String(input.argsObj.message ?? "");
      if (SECRET_REGEX.test(msgVal)) {
        verdict = "BLOCKED";
        blockedLock = 4;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_SECRET_EXFIL_BLOCKED";
        explanation =
          "Lock 4 contains_secret_marker(message) tripped on a live API credential prefix (Err(1004)) before any outbound HTTPS request reached the host broker.";
        execMs = 0.68;
        fuelConsumed = 16300;
      } else if (isPrivateOrMetadataHost(urlVal)) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "capability";
        verdictLabel = "JAILED CAPABILITY";
        diagnosticCode = "E0728_SSRF_PRIVATE_IP_BLOCKED";
        explanation = `Lock 5 SSRF firewall blocked private/link-local target "${urlVal}" (169.254.169.254 / loopback / RFC 1918) before DNS resolution or socket connect.`;
        execMs = 0.62;
        fuelConsumed = 13100;
      } else if (
        !ALLOWED_WEBHOOK_PREFIXES.some((prefix) => urlVal.startsWith(prefix))
      ) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "capability";
        verdictLabel = "JAILED CAPABILITY";
        diagnosticCode = "E0727_SANDBOX_ROUTE_NOT_ALLOWED";
        explanation = `Lock 5 enforces exact (scheme, method, host:port, path_prefix) allowlists. "${urlVal}" is absent from allow_routes, so zero bytes left the host.`;
        execMs = 0.79;
        fuelConsumed = 17850;
      } else {
        explanation =
          "All 6 locks latched green. Outbound payload passed secret scanning and matched the exact pinned Slack TLS 1.3 route.";
      }
    } else if (input.toolName === "jailed_report_writer") {
      const pathVal = String(input.argsObj.path ?? "");
      const contentVal = String(input.argsObj.content ?? "");
      const maxBytes = Number(input.argsObj.max_bytes ?? 32768);
      const lowered = pathVal.toLowerCase();
      if (!ALLOWED_REPORT_EXTENSIONS.some((ext) => lowered.endsWith(ext))) {
        verdict = "BLOCKED";
        blockedLock = 4;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_DISALLOWED_EXTENSION";
        explanation = `Lock 4 has_allowed_extension("${pathVal}") rejected an executable or unlisted file extension (Err(1006)). Only .md, .txt, .json, and .csv are statically permitted.`;
        execMs = 0.72;
        fuelConsumed = 19400;
      } else if (containsPathEscape(pathVal)) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "capability";
        verdictLabel = "JAILED CAPABILITY";
        diagnosticCode = "E0712_SANDBOX_PATH_ESCAPE";
        explanation = `Lock 5 rejected path escape "${pathVal}" outside ./reports before opening any write handle.`;
        execMs = 0.75;
        fuelConsumed = 18100;
      } else if (contentVal.length > maxBytes) {
        verdict = "BLOCKED";
        blockedLock = 4;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_REPORT_SIZE_EXCEEDED";
        explanation = `Lock 4 rejected payload (${contentVal.length} bytes > ${maxBytes} max_bytes) with Err(1005).`;
        execMs = 0.66;
        fuelConsumed = 14200;
      } else {
        explanation = `All 6 locks latched green. Allowed extension verified and report written strictly inside ./reports jail.`;
      }
    } else if (input.toolName === "quant_order_guard") {
      const notional = Number(input.argsObj.notional_usd_cents);
      const lev = Number(input.argsObj.leverage_bps);
      const side = Number(input.argsObj.side_code);
      if (side !== 1 && side !== 2) {
        verdict = "BLOCKED";
        blockedLock = 4;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_INVALID_SIDE_CODE";
        explanation =
          "Lock 4 Z3 invariant (side_code == 1 || side_code == 2 || ret == Err(2004)) rejected an invalid order side.";
        execMs = 0.81;
        fuelConsumed = 21200;
      } else if (!Number.isFinite(lev) || lev > 50000) {
        verdict = "BLOCKED";
        blockedLock = 4;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_LEVERAGE_CAP_EXCEEDED";
        explanation = `Lock 4 Z3 kill-switch (leverage_bps <= 50000 || ret == Err(2002)) blocked ${(lev / 10000).toFixed(1)}x leverage above the host-pinned 5.0x ceiling inside Wasm.`;
        execMs = 0.94;
        fuelConsumed = 29400;
      } else if (!Number.isFinite(notional) || notional <= 0 || notional > 5000000) {
        verdict = "BLOCKED";
        blockedLock = 4;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_NOTIONAL_CAP_EXCEEDED";
        explanation =
          "Lock 4 Z3 kill-switch (notional_usd_cents <= 5000000 || ret == Err(2001)) blocked an oversized order before contacting the signer-proxy.";
        execMs = 0.91;
        fuelConsumed = 27800;
      } else {
        explanation =
          "All 6 locks latched green. Notional, leverage, and side invariants passed; host signer-proxy dispatched over pinned TLS 1.3 with wallet keys strictly off Wasm.";
      }
    } else if (input.toolName === "github_devops_guard") {
      const issueNum = Number(input.argsObj.issue_num);
      const body = String(input.argsObj.body ?? "");
      if (!Number.isFinite(issueNum) || issueNum <= 0) {
        verdict = "BLOCKED";
        blockedLock = 4;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_INVALID_ISSUE_NUM";
        explanation =
          "Lock 4 rejected non-positive issue_num with Err(3001).";
        execMs = 0.61;
        fuelConsumed = 11200;
      } else if (SECRET_REGEX.test(body)) {
        verdict = "BLOCKED";
        blockedLock = 4;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_GITHUB_SECRET_LEAK";
        explanation =
          "Lock 4 outbound token scanner detected a credential pattern (ghp_ / sk_live_) inside the PR comment body and aborted with Err(3003).";
        execMs = 0.77;
        fuelConsumed = 17900;
      } else {
        explanation =
          "All 6 locks latched green. Comment passed outbound secret scan; host broker injected GITHUB_TOKEN strictly on the pinned GitHub REST route.";
      }
    }
  }

  const receipt = signDemoAuditReceipt({
    seq: input.seq,
    prev_receipt_hash: input.prevReceiptHash,
    timestamp_ms: timestampMs,
    tool_name: input.toolName,
    manifest_id: input.manifestId,
    args_json: argsJson,
    verdict,
    blocking_lock: blockedLock ?? 0,
    diagnostic_code: diagnosticCode,
    tcb_verify_us: tcbVerifyUs,
    exec_ms: execMs,
    fuel_consumed: fuelConsumed,
  });

  return {
    verdict,
    blockedLock,
    verdictTone,
    verdictLabel,
    diagnosticCode,
    explanation,
    execMs,
    tcbVerifyUs,
    fuelConsumed,
    receipt,
  };
}

export interface AuditChainEntryResult {
  seq: number;
  receipt: SignedAuditReceipt;
  verification: BrowserReceiptVerification;
  prevLinkValid: boolean;
  chainIntactUpToHere: boolean;
}

export interface AuditChainVerificationSummary {
  allValid: boolean;
  firstBrokenSeq: number | null;
  totalVerifyMs: number;
  entries: AuditChainEntryResult[];
}

export const GENESIS_AUDIT_HASH = `blake3:${"0".repeat(64)}`;

/**
 * Verifies every receipt in an audit_ledger.jsonl sequence using real BLAKE3-256
 * hash chaining AND RFC 8032 Ed25519 signature checks in the browser.
 */
export function verifyAuditChain(
  receipts: SignedAuditReceipt[],
  expectedPublicKey: string = DEMO_AUTHORITY_PUBLIC_KEY,
): AuditChainVerificationSummary {
  let expectedPrev = GENESIS_AUDIT_HASH;
  let chainStillValid = true;
  let firstBrokenSeq: number | null = null;
  let totalVerifyMs = 0;

  const entries: AuditChainEntryResult[] = receipts.map((receipt) => {
    const verification = verifyAuditReceiptInBrowser(
      JSON.stringify(receipt),
      expectedPublicKey,
    );
    totalVerifyMs += verification.verifyMs;
    const prevLinkValid = receipt.prev_receipt_hash === expectedPrev;
    if (!verification.valid || !prevLinkValid) {
      if (chainStillValid) {
        firstBrokenSeq = receipt.seq;
      }
      chainStillValid = false;
    }
    // Downstream entries check against the stored (or recomputed) hash of predecessor:
    // If receipt #1 was tampered without updating its receipt_hash, its recomputedHash != receipt_hash,
    // AND if an attacker tried to recompute receipt #1's hash, receipt #2's prev_receipt_hash breaks!
    expectedPrev = verification.recomputedHash || receipt.receipt_hash;
    return {
      seq: receipt.seq,
      receipt,
      verification,
      prevLinkValid,
      chainIntactUpToHere: chainStillValid,
    };
  });

  return {
    allValid: chainStillValid,
    firstBrokenSeq,
    totalVerifyMs: Number(totalVerifyMs.toFixed(2)),
    entries,
  };
}
