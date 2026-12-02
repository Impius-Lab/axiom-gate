import * as ed from "@noble/ed25519";
import { blake3 } from "@noble/hashes/blake3";
import { sha512 } from "@noble/hashes/sha512";
import { bytesToHex, hexToBytes } from "@noble/hashes/utils";

// Configure synchronous + asynchronous SHA-512 once for @noble/ed25519 v2
// so signing and verification run identically in Cloudflare Workers, Node, and Browser.
ed.etc.sha512Sync = (...messages: Uint8Array[]) =>
  sha512(ed.etc.concatBytes(...messages));
ed.etc.sha512Async = async (...messages: Uint8Array[]) =>
  sha512(ed.etc.concatBytes(...messages));

export const LICENSE_TOKEN_PREFIX = "GATE-PRO-V1";
export const LICENSE_SIGNING_DOMAIN = "AXIOM_GATE_LICENSE_V1:";

export const VALID_LICENSE_TIERS = [
  "pro_all",
  "team_org",
  "pro_quant",
  "pro_github",
  "pro_csv",
] as const;

export type LicenseTier = (typeof VALID_LICENSE_TIERS)[number];

export interface LicensePayload {
  version: 1;
  license_id: string;
  tier: LicenseTier;
  holder_email_hash: string;
  issued_at_ms: number;
  expires_at_ms: number | null;
  whop_membership_id: string;
}

export interface MintedLicense {
  token: string;
  payload: LicensePayload;
  canonicalJson: string;
  publicKey: string;
  signatureHex: string;
}

export interface LicenseVerifyResult {
  valid: boolean;
  expired: boolean;
  payload: LicensePayload | null;
  public_key: string | null;
  error?: string;
}

const TEXT_ENCODER = new TextEncoder();
const TEXT_DECODER = new TextDecoder("utf-8", {
  fatal: true,
  ignoreBOM: false,
});

const B64URL_ALPHABET =
  "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_";
const B64URL_LOOKUP = new Int16Array(128).fill(-1);
for (let i = 0; i < B64URL_ALPHABET.length; i += 1) {
  B64URL_LOOKUP[B64URL_ALPHABET.charCodeAt(i)] = i;
}

/**
 * Unpadded RFC 4648 base64url encoding (pure Uint8Array, zero Node Buffer dependency).
 */
export function base64UrlEncode(bytes: Uint8Array): string {
  let out = "";
  let i = 0;
  for (; i + 2 < bytes.length; i += 3) {
    const n = (bytes[i] << 16) | (bytes[i + 1] << 8) | bytes[i + 2];
    out +=
      B64URL_ALPHABET[(n >>> 18) & 63] +
      B64URL_ALPHABET[(n >>> 12) & 63] +
      B64URL_ALPHABET[(n >>> 6) & 63] +
      B64URL_ALPHABET[n & 63];
  }
  const rem = bytes.length - i;
  if (rem === 1) {
    const n = bytes[i] << 16;
    out +=
      B64URL_ALPHABET[(n >>> 18) & 63] + B64URL_ALPHABET[(n >>> 12) & 63];
  } else if (rem === 2) {
    const n = (bytes[i] << 16) | (bytes[i + 1] << 8);
    out +=
      B64URL_ALPHABET[(n >>> 18) & 63] +
      B64URL_ALPHABET[(n >>> 12) & 63] +
      B64URL_ALPHABET[(n >>> 6) & 63];
  }
  return out;
}

/**
 * Strict unpadded RFC 4648 base64url decoding. Rejects padding, whitespace,
 * invalid characters, and non-canonical trailing bits.
 */
export function base64UrlDecode(input: string): Uint8Array {
  if (input.length === 0 || input.length % 4 === 1) {
    throw new Error("Invalid base64url length");
  }
  const rem = input.length % 4;
  const fullQuads = (input.length - rem) / 4;
  const outLen = fullQuads * 3 + (rem === 2 ? 1 : rem === 3 ? 2 : 0);
  const out = new Uint8Array(outLen);

  let inIdx = 0;
  let outIdx = 0;

  const decodeChar = (idx: number): number => {
    const code = input.charCodeAt(idx);
    if (code >= 128) {
      throw new Error("Invalid base64url character");
    }
    const val = B64URL_LOOKUP[code];
    if (val < 0) {
      throw new Error("Invalid base64url character");
    }
    return val;
  };

  for (let q = 0; q < fullQuads; q += 1) {
    const a = decodeChar(inIdx);
    const b = decodeChar(inIdx + 1);
    const c = decodeChar(inIdx + 2);
    const d = decodeChar(inIdx + 3);
    inIdx += 4;
    const n = (a << 18) | (b << 12) | (c << 6) | d;
    out[outIdx] = (n >>> 16) & 0xff;
    out[outIdx + 1] = (n >>> 8) & 0xff;
    out[outIdx + 2] = n & 0xff;
    outIdx += 3;
  }

  if (rem === 2) {
    const a = decodeChar(inIdx);
    const b = decodeChar(inIdx + 1);
    if ((b & 0x0f) !== 0) {
      throw new Error("Non-canonical base64url trailing bits");
    }
    out[outIdx] = (a << 2) | (b >>> 4);
  } else if (rem === 3) {
    const a = decodeChar(inIdx);
    const b = decodeChar(inIdx + 1);
    const c = decodeChar(inIdx + 2);
    if ((c & 0x03) !== 0) {
      throw new Error("Non-canonical base64url trailing bits");
    }
    const n = (a << 12) | (b << 6) | c;
    out[outIdx] = (n >>> 10) & 0xff;
    out[outIdx + 1] = (n >>> 2) & 0xff;
  }

  return out;
}

export function isValidLicenseTier(value: unknown): value is LicenseTier {
  return (
    typeof value === "string" &&
    (VALID_LICENSE_TIERS as readonly string[]).includes(value)
  );
}

/**
 * Computes BLAKE3-256 over ASCII-lowercased, trimmed UTF-8 email bytes,
 * matching Rust `blake3::hash(email.trim().to_ascii_lowercase().as_bytes())`.
 */
export function hashHolderEmail(email: string): string {
  const normalized = email
    .trim()
    .replace(/[A-Z]/g, (ch) => ch.toLowerCase());
  const digest = blake3(TEXT_ENCODER.encode(normalized));
  return `blake3:${bytesToHex(digest)}`;
}

export function validateLicensePayload(
  raw: unknown,
): { ok: true; payload: LicensePayload } | { ok: false; error: string } {
  if (typeof raw !== "object" || raw === null || Array.isArray(raw)) {
    return { ok: false, error: "License payload must be a JSON object" };
  }
  const obj = raw as Record<string, unknown>;
  const allowedKeys = new Set([
    "expires_at_ms",
    "holder_email_hash",
    "issued_at_ms",
    "license_id",
    "tier",
    "version",
    "whop_membership_id",
  ]);
  for (const key of Object.keys(obj)) {
    if (!allowedKeys.has(key)) {
      return { ok: false, error: `Unexpected license payload field: ${key}` };
    }
  }
  if (obj.version !== 1) {
    return { ok: false, error: "Unsupported license payload version" };
  }
  if (
    typeof obj.license_id !== "string" ||
    obj.license_id.length === 0 ||
    obj.license_id.length > 128
  ) {
    return { ok: false, error: "Invalid license_id" };
  }
  if (!isValidLicenseTier(obj.tier)) {
    return { ok: false, error: "Invalid license tier" };
  }
  if (
    typeof obj.holder_email_hash !== "string" ||
    !/^blake3:[0-9a-f]{64}$/.test(obj.holder_email_hash)
  ) {
    return {
      ok: false,
      error: "holder_email_hash must be blake3:<64 lowercase hex>",
    };
  }
  if (
    typeof obj.issued_at_ms !== "number" ||
    !Number.isSafeInteger(obj.issued_at_ms) ||
    obj.issued_at_ms < 0
  ) {
    return { ok: false, error: "issued_at_ms must be a non-negative integer" };
  }
  if (
    obj.expires_at_ms !== null &&
    (typeof obj.expires_at_ms !== "number" ||
      !Number.isSafeInteger(obj.expires_at_ms) ||
      obj.expires_at_ms <= obj.issued_at_ms)
  ) {
    return {
      ok: false,
      error: "expires_at_ms must be null or a safe integer greater than issued_at_ms",
    };
  }
  if (
    typeof obj.whop_membership_id !== "string" ||
    obj.whop_membership_id.length === 0 ||
    obj.whop_membership_id.length > 128
  ) {
    return { ok: false, error: "Invalid whop_membership_id" };
  }

  return {
    ok: true,
    payload: {
      version: 1,
      license_id: obj.license_id,
      tier: obj.tier,
      holder_email_hash: obj.holder_email_hash,
      issued_at_ms: obj.issued_at_ms,
      expires_at_ms: obj.expires_at_ms,
      whop_membership_id: obj.whop_membership_id,
    },
  };
}

/**
 * Serializes a LicensePayload into strict RFC 8785 JCS canonical JSON:
 * alphabetical keys, zero extra whitespace, byte-for-byte identical to Rust.
 */
export function canonicalizeLicensePayload(payload: LicensePayload): string {
  const checked = validateLicensePayload(payload);
  if (!checked.ok) {
    throw new Error(checked.error);
  }
  const p = checked.payload;
  return JSON.stringify({
    expires_at_ms: p.expires_at_ms,
    holder_email_hash: p.holder_email_hash,
    issued_at_ms: p.issued_at_ms,
    license_id: p.license_id,
    tier: p.tier,
    version: p.version,
    whop_membership_id: p.whop_membership_id,
  });
}

function stripKeyPrefix(raw: string): string {
  const trimmed = raw.trim();
  return trimmed.startsWith("ed25519:") ? trimmed.slice("ed25519:".length) : trimmed;
}

export function parseKeyHex32(raw: string, label: string): Uint8Array {
  const hex = stripKeyPrefix(raw);
  if (!/^[0-9a-fA-F]{64}$/.test(hex)) {
    throw new Error(`${label} must be 64 hex characters (32 bytes)`);
  }
  return hexToBytes(hex.toLowerCase());
}

export function formatPublicKey(pubKey: string): string {
  const bytes = parseKeyHex32(pubKey, "Public key");
  return `ed25519:${bytesToHex(bytes)}`;
}

export function derivePublicKey(privKeyHex: string): string {
  const seed = parseKeyHex32(privKeyHex, "Private key");
  const pub = ed.getPublicKey(seed);
  return `ed25519:${bytesToHex(pub)}`;
}

/**
 * Mints a GATE-PRO-V1.<payload_b64url>.<sig_b64url> offline-verifiable token.
 */
export function mintLicenseToken(
  payload: LicensePayload,
  privKeyHex: string,
): MintedLicense {
  const seed = parseKeyHex32(privKeyHex, "Private key");
  const canonicalJson = canonicalizeLicensePayload(payload);
  const signingMessage = TEXT_ENCODER.encode(
    `${LICENSE_SIGNING_DOMAIN}${canonicalJson}`,
  );
  const sigBytes = ed.sign(signingMessage, seed);
  const payloadBytes = TEXT_ENCODER.encode(canonicalJson);
  const token = `${LICENSE_TOKEN_PREFIX}.${base64UrlEncode(payloadBytes)}.${base64UrlEncode(sigBytes)}`;
  const publicKey = `ed25519:${bytesToHex(ed.getPublicKey(seed))}`;
  return {
    token,
    payload: validateLicensePayload(payload).ok
      ? (validateLicensePayload(payload) as { ok: true; payload: LicensePayload })
          .payload
      : payload,
    canonicalJson,
    publicKey,
    signatureHex: bytesToHex(sigBytes),
  };
}

const MAX_LICENSE_TOKEN_BYTES = 8 * 1024;

function isStrictEd25519PointNonSmallOrder(bytes32: Uint8Array): boolean {
  if (bytes32.length !== 32) {
    return false;
  }
  try {
    const point = ed.ExtendedPoint.fromHex(bytesToHex(bytes32), false);
    return !point.isSmallOrder();
  } catch {
    return false;
  }
}

/**
 * Verifies a GATE-PRO-V1 token offline against an Ed25519 public key.
 * Checks structure, canonical JCS payload, strict RFC 8032 Ed25519 signature
 * (non-small-order public key & R point, zip215: false), and expiration.
 */
export function verifyLicenseToken(
  token: string,
  pubKey: string,
  nowMs: number = Date.now(),
): LicenseVerifyResult {
  if (!Number.isFinite(nowMs) || nowMs <= 0) {
    return {
      valid: false,
      expired: false,
      payload: null,
      public_key: null,
      error: "Invalid verification clock timestamp",
    };
  }

  let pubBytes: Uint8Array;
  let formattedPubKey: string;
  try {
    pubBytes = parseKeyHex32(pubKey, "Public key");
    if (!isStrictEd25519PointNonSmallOrder(pubBytes)) {
      throw new Error("Public key is invalid or small-order");
    }
    formattedPubKey = `ed25519:${bytesToHex(pubBytes)}`;
  } catch (err) {
    return {
      valid: false,
      expired: false,
      payload: null,
      public_key: null,
      error: err instanceof Error ? err.message : "Invalid public key",
    };
  }

  const trimmed = token.trim();
  if (trimmed.length > MAX_LICENSE_TOKEN_BYTES) {
    return {
      valid: false,
      expired: false,
      payload: null,
      public_key: formattedPubKey,
      error: "License token exceeds maximum allowed size",
    };
  }
  const parts = trimmed.split(".");
  if (parts.length !== 3) {
    return {
      valid: false,
      expired: false,
      payload: null,
      public_key: formattedPubKey,
      error: "Token must have 3 dot-separated segments",
    };
  }
  const [prefix, payloadB64, sigB64] = parts;
  if (prefix !== LICENSE_TOKEN_PREFIX) {
    return {
      valid: false,
      expired: false,
      payload: null,
      public_key: formattedPubKey,
      error: `Expected token prefix ${LICENSE_TOKEN_PREFIX}`,
    };
  }

  let payloadBytes: Uint8Array;
  let sigBytes: Uint8Array;
  try {
    payloadBytes = base64UrlDecode(payloadB64);
    sigBytes = base64UrlDecode(sigB64);
  } catch (err) {
    return {
      valid: false,
      expired: false,
      payload: null,
      public_key: formattedPubKey,
      error: err instanceof Error ? err.message : "Malformed base64url segment",
    };
  }

  if (sigBytes.length !== 64) {
    return {
      valid: false,
      expired: false,
      payload: null,
      public_key: formattedPubKey,
      error: "Ed25519 signature must be exactly 64 bytes",
    };
  }

  let payloadJson: string;
  try {
    payloadJson = TEXT_DECODER.decode(payloadBytes);
  } catch {
    return {
      valid: false,
      expired: false,
      payload: null,
      public_key: formattedPubKey,
      error: "License payload is not valid UTF-8",
    };
  }

  let parsedRaw: unknown;
  try {
    parsedRaw = JSON.parse(payloadJson);
  } catch {
    return {
      valid: false,
      expired: false,
      payload: null,
      public_key: formattedPubKey,
      error: "License payload is not valid JSON",
    };
  }

  const validated = validateLicensePayload(parsedRaw);
  if (!validated.ok) {
    return {
      valid: false,
      expired: false,
      payload: null,
      public_key: formattedPubKey,
      error: validated.error,
    };
  }

  const canonical = canonicalizeLicensePayload(validated.payload);
  if (payloadJson !== canonical) {
    return {
      valid: false,
      expired: false,
      payload: null,
      public_key: formattedPubKey,
      error: "License payload JSON is not in canonical RFC 8785 form",
    };
  }

  const signingMessage = TEXT_ENCODER.encode(
    `${LICENSE_SIGNING_DOMAIN}${payloadJson}`,
  );
  let sigValid = false;
  try {
    const rBytes = sigBytes.subarray(0, 32);
    if (isStrictEd25519PointNonSmallOrder(rBytes)) {
      sigValid = ed.verify(sigBytes, signingMessage, pubBytes, { zip215: false });
    }
  } catch {
    sigValid = false;
  }

  if (!sigValid) {
    return {
      valid: false,
      expired: false,
      payload: null,
      public_key: formattedPubKey,
      error: "Ed25519 signature verification failed",
    };
  }

  if (
    validated.payload.expires_at_ms !== null &&
    nowMs > validated.payload.expires_at_ms
  ) {
    return {
      valid: false,
      expired: true,
      payload: validated.payload,
      public_key: formattedPubKey,
      error: "License token has expired",
    };
  }

  return {
    valid: true,
    expired: false,
    payload: validated.payload,
    public_key: formattedPubKey,
  };
}
