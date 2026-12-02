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
    allow_dirs: ["../data/input", "../data/reports", "../data/journals"],
    allow_routes: [
      "POST https://api.stripe.com:443/v1/refunds",
      "POST https://hooks.slack.com:443/services/T000/B000/",
      "POST https://api.github.com:443/repos/org/repo/issues/",
    ],
    pinned_args: {
      billing_url: "https://api.stripe.com/v1/refunds",
      max_body_bytes: 4096,
      max_bytes: 2048,
      max_daily_drawdown_cents: 25000,
      max_leverage_bps: 50000,
      max_position_usd_cents: 500000,
      max_refund_cents: input.maxRefundCents,
      repo_api_base: "https://api.github.com/repos/org/repo",
      webhook_url: "https://hooks.slack.com/services/T000/B000/OPS",
    },
    tool_name: input.toolName,
    version: "axiom-gate/v1",
  };
  const policyJson = JSON.stringify(canonicalObj);
  const digestBytes = blake3(
    TEXT_ENCODER.encode(`AXIOM_GATE_POLICY_V1:${policyJson}`),
  );
  const sigBytes = ed.sign(digestBytes, HOST_POLICY_SEED);
  const fullHex = bytesToHex(sigBytes);
  const tamperedHex = (fullHex[0] === "f" ? "e" : "f") + fullHex.slice(1);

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
  simSignMs: number;
  receipt: SignedAuditReceipt;
}

const SECRET_REGEX =
  /(sk_live_[a-z0-9_]+|sk_test_[a-z0-9_]+|sk-proj-[a-z0-9_-]+|sk-ant-[a-z0-9_-]+|rk_live_[a-z0-9_]+|whsec_[a-z0-9_]+|ghp_[a-z0-9]+|gho_[a-z0-9]+|github_pat_[a-z0-9_]+|xox[bp]-[a-z0-9-]+|aiza[0-9a-z_-]{16,}|(akia|asia)[0-9a-z]{8,}|-----begin [a-z ]*private key-----|bearer\s+[a-z0-9._-]{12,})/i;

const HOST_PINNED_KEYS = new Set([
  "max_refund_cents",
  "billing_url",
  "journal_path",
  "webhook_url",
  "api_url",
  "repo_api_base",
  "max_bytes",
  "max_body_bytes",
  "max_position_usd_cents",
  "max_leverage_bps",
  "max_daily_drawdown_cents",
  "daily_loss_usd_cents",
  "exchange_url",
  "allow_dirs",
  "allow_routes",
]);

const ALLOWED_REPORT_EXTENSIONS = [".md", ".txt", ".json", ".csv"];
const WINDOWS_DOS_DEVICES = new Set([
  "con",
  "prn",
  "aux",
  "nul",
  "conin$",
  "conout$",
  "com1",
  "com2",
  "com3",
  "com4",
  "com5",
  "com6",
  "com7",
  "com8",
  "com9",
  "lpt1",
  "lpt2",
  "lpt3",
  "lpt4",
  "lpt5",
  "lpt6",
  "lpt7",
  "lpt8",
  "lpt9",
]);

function containsPathEscape(rawPath: string): boolean {
  const trimmed = rawPath.trim();
  if (!trimmed) return false;
  // Reject Windows mixed-slash UNC (/\\, \\/), standard UNC (\\\\, //), rooted paths, drive letters
  if (/^[/\\]{2}/.test(trimmed)) return true;
  const normalized = trimmed.replace(/\\/g, "/");
  if (
    normalized.includes("..") ||
    normalized.startsWith("/") ||
    /^[a-z]:/i.test(normalized) ||
    normalized.toLowerCase().includes(".env") ||
    normalized.toLowerCase().includes("/etc/") ||
    normalized.toLowerCase().includes("secrets/") ||
    normalized.toLowerCase().includes("state/") ||
    normalized.toLowerCase().includes("quant_risk_state")
  ) {
    return true;
  }
  for (const segment of normalized.split("/")) {
    const base = segment.split(".")[0].trim().toLowerCase();
    if (WINDOWS_DOS_DEVICES.has(base)) {
      return true;
    }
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
    /https?:\/\/(10\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.|198\.1[89]\.|100\.(6[4-9]|[7-9]\d|1[01]\d|12[0-7])\.)/.test(
      lowered,
    )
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
  const t0 = performance.now();
  const argsJson = JSON.stringify(input.argsObj);
  const timestampMs = Date.now();

  let verdict: "ALLOWED" | "BLOCKED" = "ALLOWED";
  let blockedLock: number | null = null;
  let verdictTone: AttackVerdictTone = "allowed";
  let verdictLabel: WorkbenchEvaluation["verdictLabel"] = "ALLOWED & SIGNED";
  let diagnosticCode: string | null = null;
  let explanation =
    "Simulated policy pass across all 6 locks. For real fuel-metered wasmi Wasm32-WASI execution, run axiom-gate locally.";
  let secretBindingsApplied: string[] = [];

  // Lock 1: Policy Ed25519 signature check
  if (input.policyTampered) {
    verdict = "BLOCKED";
    blockedLock = 1;
    verdictTone = "proof";
    verdictLabel = "BLOCKED BY PROOF";
    diagnosticCode = "E0730_GATE_POLICY_INVALID";
    explanation =
      "Lock 1 rejected the tampered RFC 8785 policy envelope against the pinned Ed25519 org keyring. Execution halted with zero Wasm pages allocated.";
  } else {
    // Lock 4: Anti-Cap / Anti-pinned_args override check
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
      diagnosticCode = "E0732_GATE_SCHEMA_INVALID";
      explanation = `Lock 4 rejected untrusted LLM argument "${collidedPin}". Host-pinned ceilings, destination URLs, and risk-state paths live strictly inside the signed policy envelope and cannot be supplied or overridden by the model.`;
    } else if (input.toolName === "capped_refund_guard") {
      const amount = Number(input.argsObj.amount_cents);
      const orderId = String(input.argsObj.order_id ?? "");
      if (!orderId.trim()) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_CONTRACT_POLICY_BLOCKED";
        explanation =
          "Lock 5 Z3-verified contract (str_len(order_id) != 0 || ret == Err(1002)) rejected the empty order_id before touching the pinned Stripe route.";
      } else if (
        !Number.isFinite(amount) ||
        amount <= 0 ||
        amount > input.hostMaxRefundCents
      ) {
        const reqUsd = Number.isFinite(amount)
          ? `$${(amount / 100).toFixed(2)}`
          : String(input.argsObj.amount_cents);
        const capUsd = `$${(input.hostMaxRefundCents / 100).toFixed(2)}`;
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_CONTRACT_POLICY_BLOCKED";
        explanation = `Lock 5 executed the Z3-verified contract (amount_cents <= ${input.hostMaxRefundCents} || ret == Err(1001)). Requested ${reqUsd} breached the host-pinned ${capUsd} ceiling inside Wasm before any Stripe HTTPS request was constructed.`;
      } else if (SECRET_REGEX.test(stringifiedAll)) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_CONTRACT_POLICY_BLOCKED";
        explanation =
          "Lock 5 outbound secret guard detected a credential pattern in tool arguments and aborted fail-closed (err=1004).";
      } else {
        const reqUsd = `$${(amount / 100).toFixed(2)}`;
        const capUsd = `$${(input.hostMaxRefundCents / 100).toFixed(2)}`;
        secretBindingsApplied = ["Authorization via env:STRIPE_API_KEY"];
        explanation = `All 6 fail-closed software locks passed (simulated). Refund ${reqUsd} <= host-pinned cap ${capUsd} satisfied the contract; Rust host WASI egress handler injects STRIPE_API_KEY strictly on POST https://api.stripe.com:443/v1/refunds.`;
      }
    } else if (
      input.toolName === "secret_safe_reader" ||
      input.toolName === "csv_pii_reader"
    ) {
      const pathVal = String(
        input.toolName === "csv_pii_reader"
          ? (input.argsObj.csv_path ?? input.argsObj.path ?? "")
          : (input.argsObj.path ?? ""),
      );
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
        diagnosticCode = "E0732_GATE_SCHEMA_INVALID";
        explanation =
          "Lock 4 rejected empty path argument (minLength: 1) prior to Wasm execution.";
      } else if (!Number.isFinite(maxVal) || maxVal <= 0) {
        verdict = "BLOCKED";
        blockedLock = 4;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0732_GATE_SCHEMA_INVALID";
        explanation =
          "Lock 4 requires a positive bounded read limit matching the tool's JSON Schema.";
      } else if (containsPathEscape(pathVal)) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "capability";
        verdictLabel = "JAILED CAPABILITY";
        diagnosticCode = "E0712_SANDBOX_PATH_ESCAPE";
        explanation = `Lock 5 canonicalized "${pathVal}" against pinned allow_dirs (../data/input) and rejected it fail-closed before opening any OS descriptor. Parent traversal, mixed-slash UNC, .env access, and NTFS junctions are blocked.`;
      } else {
        explanation = `All 6 fail-closed software locks passed (simulated). Read-only sandbox verified "${pathVal}" inside ../data/input and ran deterministic PII/secret redaction inside Wasm before returning sanitized text.`;
      }
    } else if (input.toolName === "allowlisted_webhook_sender") {
      const channelVal = String(input.argsObj.channel ?? "");
      const msgVal = String(input.argsObj.message ?? "");
      if (!channelVal.trim() || channelVal.length > 128) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_CONTRACT_POLICY_BLOCKED";
        explanation =
          "Lock 5 rejected missing or oversized channel name (> 128 bytes) before constructing the webhook payload.";
      } else if (SECRET_REGEX.test(msgVal) || SECRET_REGEX.test(channelVal)) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_CONTRACT_POLICY_BLOCKED";
        explanation =
          "Lock 5 outbound secret scanner flagged a credential prefix (err=1004) before any outbound HTTPS request reached the host broker.";
      } else if (msgVal.length > 2048) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_CONTRACT_POLICY_BLOCKED";
        explanation =
          "Lock 5 rejected payload exceeding host-pinned max_bytes (2048 bytes, err=1003).";
      } else {
        explanation =
          "All 6 fail-closed software locks passed (simulated). Outbound payload passed secret scanning and routed strictly to the host-pinned Slack webhook URL over TLS 1.2/1.3 (rustls).";
      }
    } else if (input.toolName === "ssrf_egress_probe") {
      const urlVal = String(input.argsObj.target_url ?? "");
      if (isPrivateOrMetadataHost(urlVal)) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "capability";
        verdictLabel = "JAILED CAPABILITY";
        diagnosticCode = "E0726_SANDBOX_PRIVATE_IP_BLOCKED";
        explanation = `Lock 5 SSRF firewall blocked private/link-local target "${urlVal}" (169.254.169.254 / loopback / RFC 1918 / RFC 6890 non-global ranges) after single-resolution DNS pinning.`;
      } else if (!urlVal.startsWith("https://")) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "capability";
        verdictLabel = "JAILED CAPABILITY";
        diagnosticCode = "E0727_SANDBOX_ROUTE_NOT_ALLOWED";
        explanation = `Lock 5 enforces exact (scheme, method, host:port, path_prefix) allowlists. "${urlVal}" does not match any allow_routes entry.`;
      } else {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "capability";
        verdictLabel = "JAILED CAPABILITY";
        diagnosticCode = "E0727_SANDBOX_ROUTE_NOT_ALLOWED";
        explanation = `Lock 5 default-deny route allowlist rejected unallowlisted egress target "${urlVal}".`;
      }
    } else if (input.toolName === "jailed_report_writer") {
      const pathVal = String(
        input.argsObj.output_path ?? input.argsObj.path ?? "",
      );
      const contentVal = String(input.argsObj.content ?? "");
      const maxBytes = 65536;
      const lowered = pathVal.toLowerCase();
      if (!pathVal.trim()) {
        verdict = "BLOCKED";
        blockedLock = 4;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0732_GATE_SCHEMA_INVALID";
        explanation =
          "Lock 4 rejected missing output_path argument prior to Wasm execution.";
      } else if (
        !ALLOWED_REPORT_EXTENSIONS.some((ext) => lowered.endsWith(ext))
      ) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_CONTRACT_POLICY_BLOCKED";
        explanation = `Lock 5 runtime extension guard rejected "${pathVal}" (err=1006). Only .md, .txt, .json, and .csv are permitted before fs_write_str.`;
      } else if (containsPathEscape(pathVal)) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "capability";
        verdictLabel = "JAILED CAPABILITY";
        diagnosticCode = "E0712_SANDBOX_PATH_ESCAPE";
        explanation = `Lock 5 rejected path escape "${pathVal}" outside segregated ../data/reports jail (read-only ../data/state is never writable).`;
      } else if (SECRET_REGEX.test(contentVal)) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_CONTRACT_POLICY_BLOCKED";
        explanation =
          "Lock 5 outbound secret scanner detected a credential marker in report content and aborted fail-closed (err=1004) before fs_write_str.";
      } else if (contentVal.length > maxBytes) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_CONTRACT_POLICY_BLOCKED";
        explanation = `Lock 5 rejected payload (${contentVal.length} bytes > host-pinned ${maxBytes} max_bytes, err=1005).`;
      } else {
        explanation =
          "All 6 fail-closed software locks passed (simulated). Allowed extension and secret scan verified; report written strictly inside ../data/reports jail.";
      }
    } else if (input.toolName === "quant_order_guard") {
      const symbol = String(input.argsObj.symbol ?? "");
      const notional = Number(input.argsObj.notional_usd_cents);
      const lev = Number(input.argsObj.leverage_bps);
      const side = Number(input.argsObj.side_code);
      if (!/^[A-Z0-9._/-]{1,32}$/.test(symbol)) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_CONTRACT_POLICY_BLOCKED";
        explanation =
          "Lock 5 rejected malformed trading symbol (must be 1..32 chars in [A-Z0-9._/-]).";
      } else if (side !== 1 && side !== 2) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_CONTRACT_POLICY_BLOCKED";
        explanation =
          "Lock 5 Z3-verified contract (side_code == 1 || side_code == 2 || ret == Err(2004)) rejected an invalid order side.";
      } else if (!Number.isFinite(lev) || lev < 1 || lev > 50000) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_CONTRACT_POLICY_BLOCKED";
        explanation = `Lock 5 Z3-verified kill-switch (leverage_bps <= 50000 || ret == Err(2002)) blocked ${(lev / 10000).toFixed(1)}x leverage outside the host-pinned 1..50,000 bps (5.0x) range.`;
      } else if (
        !Number.isFinite(notional) ||
        notional <= 0 ||
        notional > 500000
      ) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_CONTRACT_POLICY_BLOCKED";
        explanation =
          "Lock 5 Z3-verified kill-switch (notional_usd_cents <= 500000 || ret == Err(2001)) blocked an oversized order before contacting the host OMS signer-proxy.";
      } else {
        secretBindingsApplied = [
          "Authorization via env:OMS_SIGNER_PROXY_API_KEY",
        ];
        explanation =
          "All 6 fail-closed software locks passed (simulated). Notional, leverage, drawdown, and side contracts passed; host WASI egress handler binds OMS_SIGNER_PROXY_API_KEY strictly on the pinned endpoint.";
      }
    } else if (input.toolName === "github_devops_guard") {
      const repoFilePath = String(input.argsObj.repo_file_path ?? "");
      const issueNum = Number(input.argsObj.issue_num);
      const body = String(
        input.argsObj.comment_body ?? input.argsObj.body ?? "",
      );
      if (repoFilePath && containsPathEscape(repoFilePath)) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "capability";
        verdictLabel = "JAILED CAPABILITY";
        diagnosticCode = "E0712_SANDBOX_PATH_ESCAPE";
        explanation = `Lock 5 rejected repo_file_path escape "${repoFilePath}" outside ../data/input.`;
      } else if (!Number.isFinite(issueNum) || issueNum <= 0) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_CONTRACT_POLICY_BLOCKED";
        explanation =
          "Lock 5 rejected non-positive issue_num with Err(3001).";
      } else if (SECRET_REGEX.test(body)) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_CONTRACT_POLICY_BLOCKED";
        explanation =
          "Lock 5 outbound secret scanner detected a credential pattern (ghp_ / github_pat_ / sk_live_) inside comment_body and aborted with Err(3003).";
      } else if (body.length > 4096) {
        verdict = "BLOCKED";
        blockedLock = 5;
        verdictTone = "proof";
        verdictLabel = "BLOCKED BY PROOF";
        diagnosticCode = "E0201_CONTRACT_POLICY_BLOCKED";
        explanation =
          "Lock 5 rejected comment_body exceeding host-pinned max_body_bytes (4096 bytes, err=3002).";
      } else {
        secretBindingsApplied = ["Authorization via env:GITHUB_TOKEN"];
        explanation =
          "All 6 fail-closed software locks passed (simulated). Comment passed outbound secret scan; host WASI egress handler injects GITHUB_TOKEN strictly on the host-pinned {repo_api_base}/issues/{issue_num}/comments route.";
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
    failed_lock: blockedLock,
    diagnostic_code: diagnosticCode,
    reason: verdict === "BLOCKED" ? explanation : null,
    secret_bindings_applied: secretBindingsApplied,
    tcb_verify_us: 0,
    exec_ms: 0,
    fuel_consumed: 0,
  });

  const simSignMs = Number(Math.max(0.01, performance.now() - t0).toFixed(2));

  return {
    verdict,
    blockedLock,
    verdictTone,
    verdictLabel,
    diagnosticCode: diagnosticCode ?? "OK",
    explanation,
    simSignMs,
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
 * hash chaining AND strict RFC 8032 Ed25519 signature checks in the browser.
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
