import * as ed from "@noble/ed25519";
import { blake3 } from "@noble/hashes/blake3";
import { sha512 } from "@noble/hashes/sha512";
import { bytesToHex, hexToBytes } from "@noble/hashes/utils";

ed.etc.sha512Sync = (...messages: Uint8Array[]) =>
  sha512(ed.etc.concatBytes(...messages));
ed.etc.sha512Async = async (...messages: Uint8Array[]) =>
  sha512(ed.etc.concatBytes(...messages));

const TEXT_ENCODER = new TextEncoder();

export const RECEIPT_BODY_DOMAIN = "AXIOM_GATE_RECEIPT_BODY_V1:";
export const RECEIPT_SIG_DOMAIN = "AXIOM_GATE_RECEIPT_V1:";
const MAX_ARGS_PREVIEW_CHARS = 160;

/**
 * Exact 1:1 TypeScript mirror of Rust `crates/axiom-gate/src/ledger.rs::AuditReceipt`.
 */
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
  args_preview: string;
  verdict: "ALLOWED" | "BLOCKED" | string;
  failed_lock: number | null;
  diagnostic_code: string | null;
  reason: string | null;
  secret_bindings_applied: string[];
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

// Deterministic public demo authority keypair used ONLY to sign interactive browser simulator receipts.
const DEMO_AUTHORITY_SEED = blake3(
  TEXT_ENCODER.encode("axiom-gate-public-playground-demo-authority-v1"),
);
export const DEMO_AUTHORITY_PUBLIC_KEY = `ed25519:${bytesToHex(
  ed.getPublicKey(DEMO_AUTHORITY_SEED),
)}`;

/**
 * RFC 8785 canonical JSON serializer matching `crates/axiom-tcb/src/manifest/canonical.rs`.
 * Sorts all object keys recursively by UTF-16 code units with zero extra whitespace.
 */
export function canonicalizeJsonValue(value: unknown): string {
  if (value === null) {
    return "null";
  }
  if (typeof value === "boolean") {
    return value ? "true" : "false";
  }
  if (typeof value === "number") {
    if (!Number.isFinite(value)) {
      throw new Error("Non-finite JSON number cannot be canonicalized");
    }
    return Object.is(value, -0) ? "0" : String(value);
  }
  if (typeof value === "string") {
    return JSON.stringify(value);
  }
  if (Array.isArray(value)) {
    return `[${value.map((el) => canonicalizeJsonValue(el)).join(",")}]`;
  }
  if (typeof value === "object") {
    const record = value as Record<string, unknown>;
    const keys = Object.keys(record).sort();
    const entries: string[] = [];
    for (const k of keys) {
      const v = record[k];
      if (v === undefined) {
        continue;
      }
      entries.push(`${JSON.stringify(k)}:${canonicalizeJsonValue(v)}`);
    }
    return `{${entries.join(",")}}`;
  }
  throw new Error(`Unsupported JSON value type: ${typeof value}`);
}

export function blake3Prefixed(text: string): string {
  return `blake3:${bytesToHex(blake3(TEXT_ENCODER.encode(text)))}`;
}

function isNonSmallOrderPointHex(hex32Bytes: string): boolean {
  if (!/^[0-9a-f]{64}$/i.test(hex32Bytes)) {
    return false;
  }
  try {
    const pt = ed.ExtendedPoint.fromHex(hex32Bytes.toLowerCase(), false);
    return !pt.isSmallOrder();
  } catch {
    return false;
  }
}

function redactArgsPreview(argsJson: string): string {
  const scrubbed = argsJson
    .replace(
      /(sk_live_|sk_test_|ghp_|gho_|github_pat_|AKIA|ASIA|xoxb-|xoxp-|eyJ|Bearer\s+|-----BEGIN [A-Z ]*PRIVATE KEY-----)[^"}\s]*/gi,
      "[REDACTED_CREDENTIAL]",
    )
    .trim();
  if (scrubbed.length <= MAX_ARGS_PREVIEW_CHARS) {
    return scrubbed;
  }
  return `${scrubbed.slice(0, MAX_ARGS_PREVIEW_CHARS - 3)}...`;
}

/**
 * Computes BLAKE3 `receipt_hash` over the entire receipt JSON object minus
 * `receipt_hash` and `signature`, matching `crates/axiom-gate/src/ledger.rs::compute_receipt_hash`.
 */
export function computeAuditReceiptHash(
  receiptObj: Record<string, unknown>,
): string {
  const bodyObj: Record<string, unknown> = {};
  for (const [key, val] of Object.entries(receiptObj)) {
    if (key === "receipt_hash" || key === "signature") {
      continue;
    }
    bodyObj[key] = val;
  }
  const canonicalBody = canonicalizeJsonValue(bodyObj);
  return blake3Prefixed(`${RECEIPT_BODY_DOMAIN}${canonicalBody}`);
}

export function signDemoAuditReceipt(input: {
  seq: number;
  prev_receipt_hash: string;
  timestamp_ms: number;
  tool_name: string;
  manifest_id: string;
  args_json: string;
  verdict: "ALLOWED" | "BLOCKED";
  failed_lock: number | null;
  diagnostic_code: string | null;
  reason?: string | null;
  secret_bindings_applied?: string[];
  tcb_verify_us: number;
  exec_ms: number;
  fuel_consumed: number;
}): SignedAuditReceipt {
  let argsCanonical = input.args_json;
  try {
    argsCanonical = canonicalizeJsonValue(JSON.parse(input.args_json));
  } catch {
    argsCanonical = input.args_json;
  }

  const baseFields: Omit<SignedAuditReceipt, "receipt_hash" | "signature"> = {
    seq: input.seq,
    prev_receipt_hash: input.prev_receipt_hash,
    timestamp_ms: input.timestamp_ms,
    tool_name: input.tool_name,
    manifest_id: input.manifest_id,
    module_blake3: blake3Prefixed(`axiom-module:${input.tool_name}:v0.1.1`),
    caller_id: "simulator:browser-demo",
    args_blake3: blake3Prefixed(argsCanonical),
    args_preview: redactArgsPreview(argsCanonical),
    verdict: input.verdict,
    failed_lock: input.failed_lock,
    diagnostic_code: input.diagnostic_code,
    reason: input.reason ?? null,
    secret_bindings_applied: input.secret_bindings_applied ?? [],
    tcb_verify_us: input.tcb_verify_us,
    exec_ms: input.exec_ms,
    fuel_consumed: input.fuel_consumed,
    signer_public_key: DEMO_AUTHORITY_PUBLIC_KEY,
  };

  const receipt_hash = computeAuditReceiptHash(
    baseFields as unknown as Record<string, unknown>,
  );
  const sigMessage = TEXT_ENCODER.encode(`${RECEIPT_SIG_DOMAIN}${receipt_hash}`);
  const sigBytes = ed.sign(sigMessage, DEMO_AUTHORITY_SEED);

  return {
    ...baseFields,
    receipt_hash,
    signature: `ed25519:${bytesToHex(sigBytes)}`,
  };
}

/**
 * Verifies a signed AuditReceipt live in the browser using exact 1:1 Rust ledger.rs
 * canonical BLAKE3-256 hash recomputation and strict RFC 8032 Ed25519 verification
 * (`zip215: false`, rejecting small-order public keys and small-order R points).
 */
export function verifyAuditReceiptInBrowser(
  receiptJson: string,
  expectedPublicKey: string = DEMO_AUTHORITY_PUBLIC_KEY,
): BrowserReceiptVerification {
  const t0 = performance.now();
  let parsedRaw: unknown;
  try {
    parsedRaw = JSON.parse(receiptJson);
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

  if (
    typeof parsedRaw !== "object" ||
    parsedRaw === null ||
    Array.isArray(parsedRaw)
  ) {
    return {
      valid: false,
      hashMatches: false,
      signatureMatches: false,
      recomputedHash: "",
      claimedHash: "",
      signerPublicKey: expectedPublicKey,
      verifyMs: Number((performance.now() - t0).toFixed(3)),
      error: "Receipt JSON must be an object",
    };
  }

  const parsedObj = parsedRaw as Record<string, unknown>;
  const claimedHash =
    typeof parsedObj.receipt_hash === "string" ? parsedObj.receipt_hash : "";
  const signerPublicKey =
    typeof parsedObj.signer_public_key === "string"
      ? parsedObj.signer_public_key
      : "";
  const rawSignature =
    typeof parsedObj.signature === "string" ? parsedObj.signature : "";

  let recomputedHash: string;
  try {
    recomputedHash = computeAuditReceiptHash(parsedObj);
  } catch (err) {
    return {
      valid: false,
      hashMatches: false,
      signatureMatches: false,
      recomputedHash: "",
      claimedHash,
      signerPublicKey,
      verifyMs: Number((performance.now() - t0).toFixed(3)),
      error:
        err instanceof Error
          ? err.message
          : "Receipt body could not be canonicalized",
    };
  }

  const hashMatches = recomputedHash === claimedHash;

  const normalizedExpectedKey = expectedPublicKey.trim().startsWith("ed25519:")
    ? expectedPublicKey.trim().toLowerCase()
    : `ed25519:${expectedPublicKey.trim().toLowerCase()}`;
  const normalizedSignerKey = signerPublicKey.trim().startsWith("ed25519:")
    ? signerPublicKey.trim().toLowerCase()
    : `ed25519:${signerPublicKey.trim().toLowerCase()}`;

  const pubHex = normalizedExpectedKey.slice("ed25519:".length);
  const sigHex = rawSignature.startsWith("ed25519:")
    ? rawSignature.slice("ed25519:".length)
    : "";

  let signatureMatches = false;
  if (
    /^[0-9a-f]{64}$/.test(pubHex) &&
    /^[0-9a-f]{128}$/i.test(sigHex) &&
    isNonSmallOrderPointHex(pubHex) &&
    isNonSmallOrderPointHex(sigHex.slice(0, 64))
  ) {
    const sigBytes = hexToBytes(sigHex.toLowerCase());
    const pubBytes = hexToBytes(pubHex);
    try {
      const verifyOverRecomputed = ed.verify(
        sigBytes,
        TEXT_ENCODER.encode(`${RECEIPT_SIG_DOMAIN}${recomputedHash}`),
        pubBytes,
        { zip215: false },
      );
      if (hashMatches) {
        signatureMatches = verifyOverRecomputed;
      } else {
        const verifyOverClaimed = ed.verify(
          sigBytes,
          TEXT_ENCODER.encode(`${RECEIPT_SIG_DOMAIN}${claimedHash}`),
          pubBytes,
          { zip215: false },
        );
        signatureMatches = verifyOverRecomputed && verifyOverClaimed;
      }
    } catch {
      signatureMatches = false;
    }
  }

  const keyMatches = normalizedSignerKey === normalizedExpectedKey;
  const valid = hashMatches && signatureMatches && keyMatches;
  const verifyMs = Number(Math.max(0.01, performance.now() - t0).toFixed(3));

  let error: string | undefined;
  if (!keyMatches) {
    error = "Signer public key does not match trusted authority key";
  } else if (!hashMatches && !signatureMatches) {
    error =
      "BLAKE3 receipt digest and Ed25519 signature both failed (tampering detected)";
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
    claimedHash,
    signerPublicKey,
    verifyMs,
    error,
  };
}

/**
 * Mutates a single field inside a receipt JSON object so visitors can test
 * tamper detection live against the Ed25519 + BLAKE3 verifier.
 */
export function tamperReceiptJson(receipt: SignedAuditReceipt): string {
  const mutated: SignedAuditReceipt = {
    ...receipt,
    verdict: receipt.verdict === "BLOCKED" ? "ALLOWED" : "BLOCKED",
  };
  return JSON.stringify(mutated, null, 2);
}
