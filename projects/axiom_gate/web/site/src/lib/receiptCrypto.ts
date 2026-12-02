import * as ed from "@noble/ed25519";
import { blake3 } from "@noble/hashes/blake3";
import { sha512 } from "@noble/hashes/sha512";
import { bytesToHex, hexToBytes } from "@noble/hashes/utils";

ed.etc.sha512Sync = (...messages: Uint8Array[]) =>
  sha512(ed.etc.concatBytes(...messages));
ed.etc.sha512Async = async (...messages: Uint8Array[]) =>
  sha512(ed.etc.concatBytes(...messages));

const TEXT_ENCODER = new TextEncoder();

export interface SignedAuditReceipt {
  seq: number;
  prev_receipt_hash: string;
  receipt_hash: string;
  timestamp_ms: number;
  tool_name: string;
  manifest_id: string;
  module_blake3: string;
  caller_id: string;
  args_blake3: string;
  verdict: "ALLOWED" | "BLOCKED";
  blocking_lock: number;
  diagnostic_code: string;
  tcb_verify_us: number;
  exec_ms: number;
  fuel_consumed: number;
  signer_public_key: string;
  signature: string;
}

export interface BrowserReceiptVerification {
  valid: boolean;
  hashMatches: boolean;
  signatureMatches: boolean;
  recomputedHash: string;
  claimedHash: string;
  signerPublicKey: string;
  verifyMs: number;
  error?: string;
}

// Deterministic public demo authority keypair used ONLY to sign interactive playground receipts.
const DEMO_AUTHORITY_SEED = blake3(
  TEXT_ENCODER.encode("axiom-gate-public-playground-demo-authority-v1"),
);
export const DEMO_AUTHORITY_PUBLIC_KEY = `ed25519:${bytesToHex(
  ed.getPublicKey(DEMO_AUTHORITY_SEED),
)}`;

function canonicalReceiptBody(
  fields: Omit<SignedAuditReceipt, "receipt_hash" | "signature">,
): string {
  return JSON.stringify({
    args_blake3: fields.args_blake3,
    blocking_lock: fields.blocking_lock,
    caller_id: fields.caller_id,
    diagnostic_code: fields.diagnostic_code,
    exec_ms: fields.exec_ms,
    fuel_consumed: fields.fuel_consumed,
    manifest_id: fields.manifest_id,
    module_blake3: fields.module_blake3,
    prev_receipt_hash: fields.prev_receipt_hash,
    seq: fields.seq,
    signer_public_key: fields.signer_public_key,
    tcb_verify_us: fields.tcb_verify_us,
    timestamp_ms: fields.timestamp_ms,
    tool_name: fields.tool_name,
    verdict: fields.verdict,
  });
}

export function blake3Prefixed(text: string): string {
  return `blake3:${bytesToHex(blake3(TEXT_ENCODER.encode(text)))}`;
}

export function signDemoAuditReceipt(input: {
  seq: number;
  prev_receipt_hash: string;
  timestamp_ms: number;
  tool_name: string;
  manifest_id: string;
  args_json: string;
  verdict: "ALLOWED" | "BLOCKED";
  blocking_lock: number;
  diagnostic_code: string;
  tcb_verify_us: number;
  exec_ms: number;
  fuel_consumed: number;
}): SignedAuditReceipt {
  const baseFields: Omit<SignedAuditReceipt, "receipt_hash" | "signature"> = {
    seq: input.seq,
    prev_receipt_hash: input.prev_receipt_hash,
    timestamp_ms: input.timestamp_ms,
    tool_name: input.tool_name,
    manifest_id: input.manifest_id,
    module_blake3: blake3Prefixed(`axiom-module:${input.tool_name}:v7.0`),
    caller_id: "mcp:untrusted-llm-session-01",
    args_blake3: blake3Prefixed(input.args_json),
    verdict: input.verdict,
    blocking_lock: input.blocking_lock,
    diagnostic_code: input.diagnostic_code,
    tcb_verify_us: input.tcb_verify_us,
    exec_ms: input.exec_ms,
    fuel_consumed: input.fuel_consumed,
    signer_public_key: DEMO_AUTHORITY_PUBLIC_KEY,
  };

  const canonicalBody = canonicalReceiptBody(baseFields);
  const receipt_hash = blake3Prefixed(`AXIOM_GATE_RECEIPT_V1:${canonicalBody}`);
  const sigMessage = TEXT_ENCODER.encode(
    `AXIOM_GATE_RECEIPT_SIG_V1:${receipt_hash}:${canonicalBody}`,
  );
  const sigBytes = ed.sign(sigMessage, DEMO_AUTHORITY_SEED);

  return {
    ...baseFields,
    receipt_hash,
    signature: `ed25519:${bytesToHex(sigBytes)}`,
  };
}

/**
 * Verifies a signed AuditReceipt live in the browser using real BLAKE3-256
 * hash recomputation and RFC 8032 Ed25519 signature verification.
 */
export function verifyAuditReceiptInBrowser(
  receiptJson: string,
  expectedPublicKey: string = DEMO_AUTHORITY_PUBLIC_KEY,
): BrowserReceiptVerification {
  const t0 = performance.now();
  let parsed: SignedAuditReceipt;
  try {
    parsed = JSON.parse(receiptJson) as SignedAuditReceipt;
  } catch {
    return {
      valid: false,
      hashMatches: false,
      signatureMatches: false,
      recomputedHash: "",
      claimedHash: "",
      signerPublicKey: expectedPublicKey,
      verifyMs: Number((performance.now() - t0).toFixed(3)),
      error: "Receipt JSON could not be parsed",
    };
  }

  const canonicalBody = canonicalReceiptBody({
    seq: parsed.seq,
    prev_receipt_hash: parsed.prev_receipt_hash,
    timestamp_ms: parsed.timestamp_ms,
    tool_name: parsed.tool_name,
    manifest_id: parsed.manifest_id,
    module_blake3: parsed.module_blake3,
    caller_id: parsed.caller_id,
    args_blake3: parsed.args_blake3,
    verdict: parsed.verdict,
    blocking_lock: parsed.blocking_lock,
    diagnostic_code: parsed.diagnostic_code,
    tcb_verify_us: parsed.tcb_verify_us,
    exec_ms: parsed.exec_ms,
    fuel_consumed: parsed.fuel_consumed,
    signer_public_key: parsed.signer_public_key,
  });

  const recomputedHash = blake3Prefixed(
    `AXIOM_GATE_RECEIPT_V1:${canonicalBody}`,
  );
  const hashMatches = recomputedHash === parsed.receipt_hash;

  const pubHex = expectedPublicKey.startsWith("ed25519:")
    ? expectedPublicKey.slice("ed25519:".length)
    : expectedPublicKey;
  const sigHex =
    typeof parsed.signature === "string" &&
    parsed.signature.startsWith("ed25519:")
      ? parsed.signature.slice("ed25519:".length)
      : "";

  let signatureMatches = false;
  if (/^[0-9a-f]{64}$/i.test(pubHex) && /^[0-9a-f]{128}$/i.test(sigHex)) {
    const sigMessage = TEXT_ENCODER.encode(
      `AXIOM_GATE_RECEIPT_SIG_V1:${parsed.receipt_hash}:${canonicalBody}`,
    );
    try {
      signatureMatches = ed.verify(
        hexToBytes(sigHex.toLowerCase()),
        sigMessage,
        hexToBytes(pubHex.toLowerCase()),
      );
    } catch {
      signatureMatches = false;
    }
  }

  const keyMatches = parsed.signer_public_key === expectedPublicKey;
  const valid = hashMatches && signatureMatches && keyMatches;
  const verifyMs = Number(Math.max(0.01, performance.now() - t0).toFixed(3));

  let error: string | undefined;
  if (!keyMatches) {
    error = "Signer public key does not match trusted authority key";
  } else if (!hashMatches && !signatureMatches) {
    error = "BLAKE3 receipt digest and Ed25519 signature both failed (tampering detected)";
  } else if (!hashMatches) {
    error = "BLAKE3 receipt digest mismatch (payload field modified)";
  } else if (!signatureMatches) {
    error = "Ed25519 signature verification failed";
  }

  return {
    valid,
    hashMatches,
    signatureMatches,
    recomputedHash,
    claimedHash: parsed.receipt_hash ?? "",
    signerPublicKey: parsed.signer_public_key ?? "",
    verifyMs,
    error,
  };
}

/**
 * Mutates a single character inside a receipt JSON field so visitors can test
 * tamper detection live against the Ed25519 + BLAKE3 verifier.
 */
export function tamperReceiptJson(receipt: SignedAuditReceipt): string {
  const mutated: SignedAuditReceipt = {
    ...receipt,
    verdict: receipt.verdict === "BLOCKED" ? "ALLOWED" : "BLOCKED",
  };
  return JSON.stringify(mutated, null, 2);
}
