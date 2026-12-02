import { bytesToHex } from "@noble/hashes/utils";
import {
  derivePublicKey,
  formatPublicKey,
  hashHolderEmail,
  mintLicenseToken,
  verifyLicenseToken,
  type LicensePayload,
  type LicenseTier,
} from "./license";

export interface KvPutOptions {
  expirationTtl?: number;
}

export interface KvBinding {
  get(key: string): Promise<string | null>;
  put(key: string, value: string, options?: KvPutOptions): Promise<void>;
  delete(key: string): Promise<void>;
}

export interface AssetsBinding {
  fetch(request: Request): Promise<Response>;
}

export interface WorkerEnv {
  ASSETS?: AssetsBinding;
  LICENSE_KV?: KvBinding;
  WHOP_WEBHOOK_SECRET?: string;
  ALLOW_LEGACY_WHOP_SIG?: string;
  AXIOM_GATE_LICENSE_PRIVKEY_HEX?: string;
  AXIOM_GATE_LICENSE_PUBKEY_HEX?: string;
  WHOP_PRODUCT_PRO_ALL?: string;
  WHOP_PRODUCT_PRO_QUANT?: string;
  WHOP_PRODUCT_PRO_GITHUB?: string;
  WHOP_PRODUCT_PRO_CSV?: string;
  WHOP_PRODUCT_TEAM_ORG?: string;
  WHOP_IGNORED_PRODUCTS?: string;
  GOOGLE_SITE_VERIFICATION?: string;
  RESEND_API_KEY?: string;
  LICENSE_FROM_EMAIL?: string;
  AXIOM_GATE_SITE_URL?: string;
}

interface StoredLicenseRecord {
  license_id: string;
  whop_membership_id: string;
  tier: LicenseTier;
  token: string;
  public_key: string;
  holder_email_hash: string;
  issued_at_ms: number;
  expires_at_ms: number | null;
  revoked: boolean;
  revoked_at_ms?: number;
  last_event_ts_sec?: number;
  last_payment_id?: string | null;
  refunded_payment_ids?: string[];
}

interface RevocationMarkerRecord {
  revoked: true;
  revoked_at_ms: number;
  last_event_ts_sec: number;
  event: string;
  whop_membership_id: string;
  refunded_payment_ids: string[];
}

const MAX_WEBHOOK_BYTES = 256 * 1024;
const MAX_VERIFY_BYTES = 16 * 1024;
const STANDARD_WEBHOOK_TOLERANCE_SEC = 300;
const WEBHOOK_DEDUPE_TTL_SEC = 86_400;
const MAX_SIGNATURE_PARTS = 8;
const RESEND_TIMEOUT_MS = 5_000;
const TEAM_ORG_DEFAULT_TTL_MS = 365 * 24 * 60 * 60 * 1000;
const DEFAULT_SITE_URL =
  "https://axiom-gate-site.weight-space-engineering.workers.dev";
const TEXT_ENCODER = new TextEncoder();

function jsonResponse(
  data: unknown,
  status = 200,
  extraHeaders?: Record<string, string>,
): Response {
  return new Response(JSON.stringify(data), {
    status,
    headers: {
      "Content-Type": "application/json; charset=utf-8",
      "Cache-Control": "no-store",
      "Strict-Transport-Security": "max-age=63072000; includeSubDomains",
      "Content-Security-Policy": "default-src 'none'; frame-ancestors 'none'",
      "X-Frame-Options": "DENY",
      "X-Content-Type-Options": "nosniff",
      "Referrer-Policy": "no-referrer",
      ...extraHeaders,
    },
  });
}

async function readBoundedText(
  request: Request,
  maxBytes: number,
): Promise<
  { ok: true; text: string } | { ok: false; status: number; error: string }
> {
  const contentLength = request.headers.get("content-length");
  if (contentLength !== null) {
    const parsedLen = Number(contentLength);
    if (Number.isFinite(parsedLen) && parsedLen > maxBytes) {
      return { ok: false, status: 413, error: "Payload too large" };
    }
  }

  if (!request.body) {
    return { ok: true, text: "" };
  }

  const reader = request.body.getReader();
  const chunks: Uint8Array[] = [];
  let totalBytes = 0;

  try {
    for (;;) {
      const { done, value } = await reader.read();
      if (done) {
        break;
      }
      if (!value || value.byteLength === 0) {
        continue;
      }
      if (totalBytes + value.byteLength > maxBytes) {
        await reader.cancel().catch(() => {});
        return { ok: false, status: 413, error: "Payload too large" };
      }
      chunks.push(value);
      totalBytes += value.byteLength;
    }
  } finally {
    reader.releaseLock();
  }

  const merged = new Uint8Array(totalBytes);
  let offset = 0;
  for (const chunk of chunks) {
    merged.set(chunk, offset);
    offset += chunk.byteLength;
  }

  try {
    const decoder = new TextDecoder("utf-8", {
      fatal: true,
      ignoreBOM: false,
    });
    return { ok: true, text: decoder.decode(merged) };
  } catch {
    return { ok: false, status: 400, error: "Invalid UTF-8 request body" };
  }
}

/**
 * Constant-time string comparison hashing both inputs to fixed 32-byte SHA-256
 * digests first so neither length nor early bytes leak via timing.
 */
async function constantTimeEqual(a: string, b: string): Promise<boolean> {
  const [hashA, hashB] = await Promise.all([
    crypto.subtle.digest("SHA-256", TEXT_ENCODER.encode(a)),
    crypto.subtle.digest("SHA-256", TEXT_ENCODER.encode(b)),
  ]);
  const subtleWithTse = crypto.subtle as SubtleCrypto & {
    timingSafeEqual?: (left: ArrayBuffer, right: ArrayBuffer) => boolean;
  };
  if (typeof subtleWithTse.timingSafeEqual === "function") {
    return subtleWithTse.timingSafeEqual(hashA, hashB);
  }
  const viewA = new Uint8Array(hashA);
  const viewB = new Uint8Array(hashB);
  let diff = 0;
  for (let i = 0; i < viewA.length; i += 1) {
    diff |= viewA[i] ^ viewB[i];
  }
  return diff === 0;
}

function bytesToStandardBase64(bytes: Uint8Array): string {
  let binary = "";
  for (let i = 0; i < bytes.length; i += 1) {
    binary += String.fromCharCode(bytes[i]);
  }
  return btoa(binary);
}

export async function computeWhopHmacHex(
  rawBody: string,
  secret: string,
): Promise<string> {
  const key = await crypto.subtle.importKey(
    "raw",
    TEXT_ENCODER.encode(secret),
    { name: "HMAC", hash: "SHA-256" },
    false,
    ["sign"],
  );
  const mac = await crypto.subtle.sign(
    "HMAC",
    key,
    TEXT_ENCODER.encode(rawBody),
  );
  return bytesToHex(new Uint8Array(mac));
}

/**
 * Computes Whop's Standard Webhooks v1 Base64 HMAC-SHA256 signature over
 * `${webhookId}.${webhookTimestamp}.${rawBody}` using the literal UTF-8 bytes of `secret`
 * (including any `ws_` prefix — Whop signs with raw UTF-8 secret bytes, NOT base64-decoded).
 */
export async function computeStandardWebhookSignatureBase64(
  webhookId: string,
  webhookTimestamp: string,
  rawBody: string,
  secret: string,
): Promise<string> {
  const key = await crypto.subtle.importKey(
    "raw",
    TEXT_ENCODER.encode(secret),
    { name: "HMAC", hash: "SHA-256" },
    false,
    ["sign"],
  );
  const signedPayload = `${webhookId}.${webhookTimestamp}.${rawBody}`;
  const mac = await crypto.subtle.sign(
    "HMAC",
    key,
    TEXT_ENCODER.encode(signedPayload),
  );
  return bytesToStandardBase64(new Uint8Array(mac));
}

function normalizeSignatureHeader(header: string): string | null {
  const trimmed = header.trim();
  if (!trimmed) {
    return null;
  }
  let candidate = trimmed;
  if (candidate.toLowerCase().startsWith("sha256=")) {
    candidate = candidate.slice("sha256=".length).trim();
  } else if (candidate.toLowerCase().startsWith("v1=")) {
    candidate = candidate.slice("v1=".length).trim();
  }
  if (!/^[0-9a-fA-F]{64}$/.test(candidate)) {
    return null;
  }
  return candidate.toLowerCase();
}

export async function verifyStandardWebhookSignature(
  rawBody: string,
  webhookId: string | null,
  webhookTimestamp: string | null,
  webhookSignature: string | null,
  secret: string,
  nowMs: number = Date.now(),
): Promise<boolean> {
  if (!webhookId || !webhookTimestamp || !webhookSignature || !secret) {
    return false;
  }
  const trimmedId = webhookId.trim();
  const trimmedTs = webhookTimestamp.trim();
  if (!trimmedId || !/^\d+$/.test(trimmedTs)) {
    return false;
  }
  const tsNum = Number(trimmedTs);
  if (!Number.isSafeInteger(tsNum) || tsNum <= 0) {
    return false;
  }
  const nowSec = Math.floor(nowMs / 1000);
  if (Math.abs(nowSec - tsNum) > STANDARD_WEBHOOK_TOLERANCE_SEC) {
    return false;
  }

  const entries = webhookSignature.trim().split(/\s+/).filter(Boolean);
  if (entries.length === 0 || entries.length > MAX_SIGNATURE_PARTS) {
    return false;
  }

  const expectedB64 = await computeStandardWebhookSignatureBase64(
    trimmedId,
    trimmedTs,
    rawBody,
    secret,
  );
  for (const entry of entries) {
    if (!entry.startsWith("v1,")) {
      continue;
    }
    const providedB64 = entry.slice("v1,".length).trim();
    if (providedB64 && (await constantTimeEqual(providedB64, expectedB64))) {
      return true;
    }
  }
  return false;
}

export async function verifyWhopSignature(
  rawBody: string,
  signatureHeader: string | null,
  secret: string,
): Promise<boolean> {
  if (!signatureHeader || !secret) {
    return false;
  }
  const provided = normalizeSignatureHeader(signatureHeader);
  if (!provided) {
    return false;
  }
  const expected = await computeWhopHmacHex(rawBody, secret);
  return constantTimeEqual(provided, expected);
}

function resolveProductTier(
  productCandidates: string[],
  env: WorkerEnv,
): LicenseTier | null {
  const map: Array<[string | undefined, LicenseTier]> = [
    [env.WHOP_PRODUCT_PRO_ALL?.trim(), "pro_all"],
    [env.WHOP_PRODUCT_TEAM_ORG?.trim(), "team_org"],
    [env.WHOP_PRODUCT_PRO_QUANT?.trim(), "pro_quant"],
    [env.WHOP_PRODUCT_PRO_GITHUB?.trim(), "pro_github"],
    [env.WHOP_PRODUCT_PRO_CSV?.trim(), "pro_csv"],
  ];
  for (const candidate of productCandidates) {
    for (const [configuredId, tier] of map) {
      if (configuredId && candidate === configuredId) {
        return tier;
      }
    }
  }
  return null;
}

function normalizeTimestampMs(value: unknown): number | null {
  if (value === null || value === undefined || value === "") {
    return null;
  }
  if (typeof value === "number" && Number.isFinite(value) && value >= 0) {
    return value < 1_000_000_000_000
      ? Math.trunc(value * 1000)
      : Math.trunc(value);
  }
  if (typeof value === "string") {
    const parsed = Date.parse(value);
    if (!Number.isNaN(parsed) && parsed >= 0) {
      return parsed;
    }
  }
  return null;
}

function asRecord(value: unknown): Record<string, unknown> {
  if (typeof value === "object" && value !== null && !Array.isArray(value)) {
    return value as Record<string, unknown>;
  }
  return {};
}

function readString(obj: Record<string, unknown>, key: string): string | null {
  const val = obj[key];
  return typeof val === "string" && val.trim().length > 0 ? val.trim() : null;
}

function resolveEventTimestampSec(
  stdTs: string | null,
  parsed: Record<string, unknown>,
  data: Record<string, unknown>,
): number {
  if (stdTs && /^\d+$/.test(stdTs.trim())) {
    const parsedStd = Number(stdTs.trim());
    if (Number.isSafeInteger(parsedStd) && parsedStd > 0) {
      return parsedStd;
    }
  }
  const fromPayloadMs = normalizeTimestampMs(
    data.updated_at ??
      data.created_at ??
      parsed.timestamp ??
      parsed.created_at ??
      null,
  );
  if (fromPayloadMs !== null && fromPayloadMs > 0) {
    return Math.floor(fromPayloadMs / 1000);
  }
  return Math.floor(Date.now() / 1000);
}

function parseRevocationMarker(
  raw: string | null,
): RevocationMarkerRecord | null {
  if (!raw) {
    return null;
  }
  try {
    const obj = asRecord(JSON.parse(raw));
    const refunded = Array.isArray(obj.refunded_payment_ids)
      ? obj.refunded_payment_ids.filter(
          (item): item is string => typeof item === "string" && item.length > 0,
        )
      : [];
    const lastTs =
      typeof obj.last_event_ts_sec === "number" &&
      Number.isFinite(obj.last_event_ts_sec)
        ? Math.trunc(obj.last_event_ts_sec)
        : typeof obj.revoked_at_ms === "number" &&
            Number.isFinite(obj.revoked_at_ms)
          ? Math.floor(obj.revoked_at_ms / 1000)
          : 0;
    return {
      revoked: true,
      revoked_at_ms:
        typeof obj.revoked_at_ms === "number" ? obj.revoked_at_ms : 0,
      last_event_ts_sec: lastTs,
      event: typeof obj.event === "string" ? obj.event : "revoked",
      whop_membership_id:
        typeof obj.whop_membership_id === "string"
          ? obj.whop_membership_id
          : "",
      refunded_payment_ids: refunded,
    };
  } catch {
    return {
      revoked: true,
      revoked_at_ms: 0,
      last_event_ts_sec: Number.MAX_SAFE_INTEGER,
      event: "revoked",
      whop_membership_id: "",
      refunded_payment_ids: [],
    };
  }
}

async function handleWhopWebhook(
  request: Request,
  env: WorkerEnv,
  ctx?: ExecutionContext,
): Promise<Response> {
  if (request.method !== "POST") {
    return jsonResponse({ ok: false, error: "Method not allowed" }, 405, {
      Allow: "POST",
    });
  }
  if (!env.WHOP_WEBHOOK_SECRET) {
    console.error(
      JSON.stringify({
        message: "whop webhook rejected: secret unconfigured",
      }),
    );
    return jsonResponse(
      { ok: false, error: "Webhook signing secret is not configured" },
      503,
    );
  }

  const bodyRes = await readBoundedText(request, MAX_WEBHOOK_BYTES);
  if (!bodyRes.ok) {
    return jsonResponse({ ok: false, error: bodyRes.error }, bodyRes.status);
  }
  const rawBody = bodyRes.text;

  const stdId = request.headers.get("webhook-id");
  const stdTs = request.headers.get("webhook-timestamp");
  const stdSig = request.headers.get("webhook-signature");
  const legacySig =
    request.headers.get("X-Whop-Signature") ??
    request.headers.get("whop-signature");

  const hasStandardHeaders = Boolean(stdId && stdTs && stdSig);
  let validSig = false;
  if (hasStandardHeaders) {
    validSig = await verifyStandardWebhookSignature(
      rawBody,
      stdId,
      stdTs,
      stdSig,
      env.WHOP_WEBHOOK_SECRET,
    );
  } else if (env.ALLOW_LEGACY_WHOP_SIG === "true") {
    validSig = await verifyWhopSignature(
      rawBody,
      legacySig,
      env.WHOP_WEBHOOK_SECRET,
    );
  }

  if (!validSig) {
    console.error(
      JSON.stringify({
        message: "whop webhook rejected: invalid hmac signature",
        standard_headers: hasStandardHeaders,
      }),
    );
    return jsonResponse({ ok: false, error: "Invalid webhook signature" }, 401);
  }

  const trimmedStdId = stdId?.trim() || null;
  if (trimmedStdId && env.LICENSE_KV) {
    const seen = await env.LICENSE_KV.get(`webhook_seen:${trimmedStdId}`);
    if (seen !== null) {
      return jsonResponse({
        ok: true,
        idempotent: true,
        deduplicated: true,
        webhook_id: trimmedStdId,
      });
    }
  }

  const markWebhookSeen = async (): Promise<void> => {
    if (trimmedStdId && env.LICENSE_KV) {
      await env.LICENSE_KV.put(`webhook_seen:${trimmedStdId}`, "1", {
        expirationTtl: WEBHOOK_DEDUPE_TTL_SEC,
      });
    }
  };

  let parsed: Record<string, unknown>;
  try {
    const raw = JSON.parse(rawBody);
    parsed = asRecord(raw);
    if (Object.keys(parsed).length === 0) {
      return jsonResponse(
        { ok: false, error: "Empty webhook JSON body" },
        400,
      );
    }
  } catch {
    return jsonResponse(
      { ok: false, error: "Malformed webhook JSON body" },
      400,
    );
  }

  const eventType =
    readString(parsed, "action") ??
    readString(parsed, "event") ??
    readString(parsed, "type") ??
    "";
  const data =
    Object.keys(asRecord(parsed.data)).length > 0
      ? asRecord(parsed.data)
      : parsed;
  const membershipObj = asRecord(data.membership);
  const paymentObj = asRecord(data.payment);
  const paymentMembershipObj = asRecord(paymentObj.membership);
  const eventTsSec = resolveEventTimestampSec(stdTs, parsed, data);

  if (
    eventType === "membership.activated" ||
    eventType === "membership.went_valid" ||
    eventType === "payment.succeeded"
  ) {
    if (!env.AXIOM_GATE_LICENSE_PRIVKEY_HEX) {
      return jsonResponse(
        { ok: false, error: "License signing key is not configured" },
        503,
      );
    }

    const rawDataId = readString(data, "id");
    const whopMembershipId =
      readString(paymentMembershipObj, "id") ??
      readString(membershipObj, "id") ??
      readString(data, "membership_id") ??
      readString(paymentObj, "membership_id") ??
      (rawDataId?.startsWith("mem_") ? rawDataId : null);

    const paymentId =
      readString(paymentObj, "id") ??
      readString(data, "payment_id") ??
      (eventType === "payment.succeeded" &&
      rawDataId &&
      rawDataId !== whopMembershipId
        ? rawDataId
        : rawDataId?.startsWith("pay_")
          ? rawDataId
          : null);

    const productObj = asRecord(data.product);
    const planObj = asRecord(data.plan);
    const productCandidates = [
      readString(data, "product_id"),
      readString(productObj, "id"),
      readString(data, "plan_id"),
      readString(planObj, "id"),
      readString(data, "variant_id"),
    ].filter((val): val is string => val !== null);
    const productId = productCandidates[0] ?? null;
    const tier = resolveProductTier(productCandidates, env);
    if (!tier) {
      const ignoredSet = new Set(
        (env.WHOP_IGNORED_PRODUCTS ?? "")
          .split(",")
          .map((s) => s.trim())
          .filter(Boolean),
      );
      if (productCandidates.some((cid) => ignoredSet.has(cid))) {
        await markWebhookSeen();
        return jsonResponse({
          ok: true,
          ignored: true,
          reason: "sibling_product_ignored",
          product_id: productId,
        });
      }
      return jsonResponse(
        { ok: false, error: `Unmapped Whop product_id: ${productId ?? "none"}` },
        400,
      );
    }

    if (!whopMembershipId) {
      return jsonResponse(
        { ok: false, error: "Missing membership_id in webhook payload" },
        400,
      );
    }

    const userObj = asRecord(data.user);
    const memberObj = asRecord(data.member);
    const email =
      readString(data, "email") ??
      readString(userObj, "email") ??
      readString(memberObj, "email") ??
      readString(data, "customer_email") ??
      readString(data, "holder_email");

    const membershipKey = `membership:${whopMembershipId}`;
    let expectedPubKey: string;
    if (env.AXIOM_GATE_LICENSE_PUBKEY_HEX?.trim()) {
      try {
        expectedPubKey = formatPublicKey(env.AXIOM_GATE_LICENSE_PUBKEY_HEX);
      } catch {
        expectedPubKey = derivePublicKey(env.AXIOM_GATE_LICENSE_PRIVKEY_HEX);
      }
    } else {
      expectedPubKey = derivePublicKey(env.AXIOM_GATE_LICENSE_PRIVKEY_HEX);
    }

    const carriedRefundedPaymentIds = new Set<string>();
    let existingRecord: StoredLicenseRecord | null = null;
    let maxSeenTsSec = eventTsSec;

    if (env.LICENSE_KV) {
      const [existingRaw, revokedMembershipRaw, refundedPaymentRaw] =
        await Promise.all([
          env.LICENSE_KV.get(membershipKey),
          env.LICENSE_KV.get(`revoked_membership:${whopMembershipId}`),
          paymentId
            ? env.LICENSE_KV.get(`refunded_payment:${paymentId}`)
            : Promise.resolve(null),
        ]);

      if (existingRaw) {
        try {
          existingRecord = JSON.parse(existingRaw) as StoredLicenseRecord;
        } catch {
          existingRecord = null;
        }
      }

      const revokedMarker = parseRevocationMarker(revokedMembershipRaw);
      for (const pid of revokedMarker?.refunded_payment_ids ?? []) {
        carriedRefundedPaymentIds.add(pid);
      }
      for (const pid of existingRecord?.refunded_payment_ids ?? []) {
        carriedRefundedPaymentIds.add(pid);
      }

      const isCurrentlyRevoked =
        revokedMarker !== null ||
        existingRecord?.revoked === true ||
        refundedPaymentRaw !== null;

      if (isCurrentlyRevoked) {
        const revokedTsSec = Math.max(
          revokedMarker?.last_event_ts_sec ?? 0,
          existingRecord?.last_event_ts_sec ?? 0,
        );
        const paymentAlreadyRefunded =
          refundedPaymentRaw !== null ||
          (paymentId !== null && carriedRefundedPaymentIds.has(paymentId));
        const sameAsPriorPayment =
          paymentId !== null &&
          existingRecord?.last_payment_id !== undefined &&
          existingRecord?.last_payment_id !== null &&
          paymentId === existingRecord.last_payment_id;
        const staleOrOutOfOrder = eventTsSec <= revokedTsSec;

        // Fail closed: late retries, out-of-order deliveries, payment-less events,
        // or previously refunded payments MUST NEVER clear revocation or mint tokens.
        if (
          paymentAlreadyRefunded ||
          staleOrOutOfOrder ||
          !paymentId ||
          sameAsPriorPayment ||
          !email
        ) {
          if (paymentId) {
            await env.LICENSE_KV.put(`payment:${paymentId}`, whopMembershipId);
          }
          await markWebhookSeen();
          console.log(
            JSON.stringify({
              message: "blocked activation on revoked membership",
              event: eventType,
              whop_membership_id: whopMembershipId,
              payment_id: paymentId,
              payment_already_refunded: paymentAlreadyRefunded,
              stale_or_out_of_order: staleOrOutOfOrder,
            }),
          );
          return jsonResponse({
            ok: true,
            ignored: true,
            revoked: true,
            reason: "membership_revoked",
            whop_membership_id: whopMembershipId,
          });
        }

        // Legitimate strictly newer distinct non-refunded payment reactivates cleanly.
        const clears: Promise<void>[] = [
          env.LICENSE_KV.delete(`revoked_membership:${whopMembershipId}`),
        ];
        if (existingRecord?.license_id) {
          clears.push(
            env.LICENSE_KV.delete(`revoked:${existingRecord.license_id}`),
          );
        }
        await Promise.all(clears);
        maxSeenTsSec = Math.max(eventTsSec, revokedTsSec);
      } else if (
        existingRecord &&
        !existingRecord.revoked &&
        existingRecord.tier === tier &&
        existingRecord.public_key === expectedPubKey
      ) {
        const updates: Promise<void>[] = [];
        if (paymentId) {
          updates.push(
            env.LICENSE_KV.put(`payment:${paymentId}`, whopMembershipId),
          );
        }
        updates.push(markWebhookSeen());
        await Promise.all(updates);
        return jsonResponse({
          ok: true,
          idempotent: true,
          license_id: existingRecord.license_id,
          tier: existingRecord.tier,
          token: existingRecord.token,
          public_key: existingRecord.public_key,
        });
      }
    }

    if (!email) {
      if (eventType === "membership.activated") {
        const writes: Promise<void>[] = [markWebhookSeen()];
        if (paymentId && env.LICENSE_KV) {
          writes.push(
            env.LICENSE_KV.put(`payment:${paymentId}`, whopMembershipId),
          );
        }
        await Promise.all(writes);
        return jsonResponse({
          ok: true,
          deferred: true,
          reason: "awaiting_payment_succeeded_with_email",
          whop_membership_id: whopMembershipId,
        });
      }
      return jsonResponse(
        { ok: false, error: "Missing buyer email in webhook payload" },
        400,
      );
    }

    const issuedAtMs = Date.now();
    const rawExpiresAtMs = normalizeTimestampMs(
      data.expires_at_ms ??
        data.expires_at ??
        data.renewal_period_end ??
        membershipObj.renewal_period_end ??
        null,
    );
    const expiresAtMs =
      tier === "team_org"
        ? (rawExpiresAtMs ?? issuedAtMs + TEAM_ORG_DEFAULT_TTL_MS)
        : rawExpiresAtMs;
    const licenseId = `lic_${crypto.randomUUID().replace(/-/g, "").slice(0, 20)}`;
    const payload: LicensePayload = {
      version: 1,
      license_id: licenseId,
      tier,
      holder_email_hash: hashHolderEmail(email),
      issued_at_ms: issuedAtMs,
      expires_at_ms: expiresAtMs,
      whop_membership_id: whopMembershipId,
    };

    const minted = mintLicenseToken(payload, env.AXIOM_GATE_LICENSE_PRIVKEY_HEX);

    if (env.LICENSE_KV) {
      const record: StoredLicenseRecord = {
        license_id: licenseId,
        whop_membership_id: whopMembershipId,
        tier,
        token: minted.token,
        public_key: minted.publicKey,
        holder_email_hash: payload.holder_email_hash,
        issued_at_ms: payload.issued_at_ms,
        expires_at_ms: payload.expires_at_ms,
        revoked: false,
        last_event_ts_sec: maxSeenTsSec,
        last_payment_id: paymentId,
        refunded_payment_ids: Array.from(carriedRefundedPaymentIds),
      };
      const serialized = JSON.stringify(record);
      const kvWrites: Promise<void>[] = [
        env.LICENSE_KV.put(membershipKey, serialized),
        env.LICENSE_KV.put(`license:${licenseId}`, serialized),
      ];
      if (paymentId) {
        kvWrites.push(
          env.LICENSE_KV.put(`payment:${paymentId}`, whopMembershipId),
        );
      }
      kvWrites.push(markWebhookSeen());
      await Promise.all(kvWrites);
    }

    let emailDispatched = false;
    const resendApiKey = env.RESEND_API_KEY?.trim();
    const fromEmail = env.LICENSE_FROM_EMAIL?.trim();
    if (resendApiKey && fromEmail) {
      const emailTask = dispatchLicenseEmailViaResend(
        resendApiKey,
        fromEmail,
        email,
        tier,
        licenseId,
        whopMembershipId,
        minted.token,
        env.AXIOM_GATE_SITE_URL?.trim() || DEFAULT_SITE_URL,
      );
      if (ctx) {
        ctx.waitUntil(emailTask);
        emailDispatched = true;
      } else {
        emailDispatched = await emailTask;
      }
    } else if (resendApiKey && !fromEmail) {
      console.error(
        JSON.stringify({
          message:
            "resend skipped: RESEND_API_KEY set without LICENSE_FROM_EMAIL",
          license_id: licenseId,
        }),
      );
    }

    console.log(
      JSON.stringify({
        message: "license minted from whop webhook",
        event: eventType,
        tier,
        license_id: licenseId,
        email_dispatched: emailDispatched,
      }),
    );

    return jsonResponse({
      ok: true,
      idempotent: false,
      license_id: licenseId,
      tier,
      token: minted.token,
      public_key: minted.publicKey,
      email_dispatched: emailDispatched,
    });
  }

  if (
    eventType === "membership.deactivated" ||
    eventType === "membership.went_invalid" ||
    eventType === "membership.cancelled" ||
    eventType === "payment.refunded" ||
    eventType === "refund.created" ||
    eventType === "refund.updated"
  ) {
    const rawDataId = readString(data, "id");
    const refundPaymentId =
      readString(paymentObj, "id") ??
      readString(data, "payment_id") ??
      (rawDataId?.startsWith("pay_") ? rawDataId : null);

    let whopMembershipId =
      readString(paymentMembershipObj, "id") ??
      readString(membershipObj, "id") ??
      readString(data, "membership_id") ??
      readString(paymentObj, "membership_id");

    if (!whopMembershipId && refundPaymentId && env.LICENSE_KV) {
      whopMembershipId = await env.LICENSE_KV.get(`payment:${refundPaymentId}`);
    }

    // Only accept data.id when it is genuinely a Whop membership ID ("mem_..."),
    // never a refund ID ("rf_" / "ref_") or payment ID ("pay_").
    if (!whopMembershipId && rawDataId?.startsWith("mem_")) {
      whopMembershipId = rawDataId;
    }

    if (!whopMembershipId) {
      return jsonResponse(
        { ok: false, error: "Missing membership_id in revocation event" },
        400,
      );
    }

    let revokedLicenseId: string | null = null;
    const nowMs = Date.now();

    if (env.LICENSE_KV) {
      const membershipKey = `membership:${whopMembershipId}`;
      const [existingRaw, existingRevokedRaw] = await Promise.all([
        env.LICENSE_KV.get(membershipKey),
        env.LICENSE_KV.get(`revoked_membership:${whopMembershipId}`),
      ]);

      let existingRecord: StoredLicenseRecord | null = null;
      if (existingRaw) {
        try {
          existingRecord = JSON.parse(existingRaw) as StoredLicenseRecord;
        } catch {
          existingRecord = null;
        }
      }
      const existingRevoked = parseRevocationMarker(existingRevokedRaw);

      const refundedIds = new Set<string>([
        ...(existingRevoked?.refunded_payment_ids ?? []),
        ...(existingRecord?.refunded_payment_ids ?? []),
      ]);
      if (refundPaymentId) {
        refundedIds.add(refundPaymentId);
      } else if (existingRecord?.last_payment_id) {
        refundedIds.add(existingRecord.last_payment_id);
      }

      const maxEventTsSec = Math.max(
        eventTsSec,
        existingRevoked?.last_event_ts_sec ?? 0,
        existingRecord?.last_event_ts_sec ?? 0,
      );
      const refundedList = Array.from(refundedIds);

      const revocationMarkerObj: RevocationMarkerRecord = {
        revoked: true,
        revoked_at_ms: nowMs,
        last_event_ts_sec: maxEventTsSec,
        event: eventType,
        whop_membership_id: whopMembershipId,
        refunded_payment_ids: refundedList,
      };
      const revocationMarker = JSON.stringify(revocationMarkerObj);

      const writes: Promise<void>[] = [
        env.LICENSE_KV.put(
          `revoked_membership:${whopMembershipId}`,
          revocationMarker,
        ),
        markWebhookSeen(),
      ];

      if (refundPaymentId) {
        writes.push(
          env.LICENSE_KV.put(
            `refunded_payment:${refundPaymentId}`,
            whopMembershipId,
          ),
        );
      }

      if (existingRecord) {
        revokedLicenseId = existingRecord.license_id;
        const updated: StoredLicenseRecord = {
          ...existingRecord,
          revoked: true,
          revoked_at_ms: nowMs,
          last_event_ts_sec: maxEventTsSec,
          refunded_payment_ids: refundedList,
        };
        const serialized = JSON.stringify(updated);
        writes.push(
          env.LICENSE_KV.put(membershipKey, serialized),
          env.LICENSE_KV.put(`license:${existingRecord.license_id}`, serialized),
          env.LICENSE_KV.put(
            `revoked:${existingRecord.license_id}`,
            revocationMarker,
          ),
        );
      }
      await Promise.all(writes);
    }

    console.log(
      JSON.stringify({
        message: "license membership revoked",
        event: eventType,
        whop_membership_id: whopMembershipId,
        license_id: revokedLicenseId,
        refund_payment_id: refundPaymentId,
      }),
    );

    return jsonResponse({
      ok: true,
      revoked: true,
      whop_membership_id: whopMembershipId,
      license_id: revokedLicenseId,
    });
  }

  await markWebhookSeen();
  return jsonResponse({
    ok: true,
    ignored: true,
    event: eventType || "unknown",
  });
}

async function dispatchLicenseEmailViaResend(
  apiKey: string,
  fromEmail: string,
  toEmail: string,
  tier: LicenseTier,
  licenseId: string,
  membershipId: string,
  token: string,
  siteUrl: string,
): Promise<boolean> {
  try {
    const resp = await fetch("https://api.resend.com/emails", {
      method: "POST",
      headers: {
        Authorization: `Bearer ${apiKey}`,
        "Content-Type": "application/json",
      },
      signal: AbortSignal.timeout(RESEND_TIMEOUT_MS),
      body: JSON.stringify({
        from: fromEmail,
        to: [toEmail],
        subject: `Your AXIOM Gate ${tier} offline Ed25519 license key`,
        text: [
          `Thank you for purchasing AXIOM Gate (${tier}).`,
          "",
          `License ID: ${licenseId}`,
          `Whop Membership ID: ${membershipId}`,
          "",
          "Offline Ed25519 License Token (zero telemetry, works air-gapped):",
          token,
          "",
          "Activate in CLI:",
          `  axiom-gate pack verify-license --token "${token}"`,
          `  export AXIOM_GATE_LICENSE="${token}"`,
          "",
          `You can also re-claim this token anytime at ${siteUrl}/#licensing`,
          "Support: 2aghous94@gmail.com",
        ].join("\n"),
      }),
    });
    if (!resp.ok) {
      console.error(
        JSON.stringify({
          message: "resend license email rejected",
          status: resp.status,
          license_id: licenseId,
        }),
      );
      return false;
    }
    return true;
  } catch (err) {
    console.error(
      JSON.stringify({
        message: "resend license email failed",
        error: err instanceof Error ? err.message : String(err),
        license_id: licenseId,
      }),
    );
    return false;
  }
}

async function handleLicenseClaim(
  request: Request,
  env: WorkerEnv,
): Promise<Response> {
  if (request.method !== "POST") {
    return jsonResponse({ ok: false, error: "Method not allowed" }, 405, {
      Allow: "POST",
    });
  }
  if (!env.LICENSE_KV) {
    return jsonResponse(
      { ok: false, error: "License store is not configured" },
      503,
    );
  }

  const bodyRes = await readBoundedText(request, MAX_VERIFY_BYTES);
  if (!bodyRes.ok) {
    return jsonResponse({ ok: false, error: bodyRes.error }, bodyRes.status);
  }

  let parsed: Record<string, unknown>;
  try {
    parsed = asRecord(JSON.parse(bodyRes.text));
  } catch {
    return jsonResponse(
      { ok: false, error: "Malformed JSON request body" },
      400,
    );
  }

  const email = readString(parsed, "email");
  const rawMembershipId = readString(parsed, "membership_id");
  const rawPaymentId =
    readString(parsed, "payment_id") ?? readString(parsed, "payment");
  if (!email || (!rawMembershipId && !rawPaymentId)) {
    return jsonResponse(
      {
        ok: false,
        error: "Both email and membership_id (or payment_id) are required",
      },
      400,
    );
  }

  let membershipId = rawMembershipId;
  if (!membershipId && rawPaymentId) {
    membershipId = await env.LICENSE_KV.get(`payment:${rawPaymentId}`);
  }
  const notFound = () =>
    jsonResponse(
      {
        ok: false,
        error:
          "No active license found for that email and membership or payment ID",
      },
      404,
    );

  if (!membershipId) {
    return notFound();
  }

  const rawRecord = await env.LICENSE_KV.get(`membership:${membershipId}`);
  if (!rawRecord) {
    return notFound();
  }

  let record: StoredLicenseRecord;
  try {
    record = JSON.parse(rawRecord) as StoredLicenseRecord;
  } catch {
    return notFound();
  }

  const expectedHash = hashHolderEmail(email);
  const emailMatches = await constantTimeEqual(
    record.holder_email_hash,
    expectedHash,
  );
  if (!emailMatches || record.revoked) {
    return notFound();
  }

  const [revokedById, revokedByMembership] = await Promise.all([
    env.LICENSE_KV.get(`revoked:${record.license_id}`),
    env.LICENSE_KV.get(`revoked_membership:${record.whop_membership_id}`),
  ]);
  if (revokedById !== null || revokedByMembership !== null) {
    return notFound();
  }

  if (record.expires_at_ms !== null && Date.now() > record.expires_at_ms) {
    return jsonResponse({ ok: false, error: "License has expired" }, 410);
  }

  return jsonResponse({
    ok: true,
    license_id: record.license_id,
    whop_membership_id: record.whop_membership_id,
    tier: record.tier,
    token: record.token,
    public_key: record.public_key,
    issued_at_ms: record.issued_at_ms,
    expires_at_ms: record.expires_at_ms,
  });
}

async function handleLicenseVerify(
  request: Request,
  env: WorkerEnv,
): Promise<Response> {
  if (request.method !== "POST") {
    return jsonResponse(
      { valid: false, payload: null, error: "Method not allowed" },
      405,
      { Allow: "POST" },
    );
  }

  const bodyRes = await readBoundedText(request, MAX_VERIFY_BYTES);
  if (!bodyRes.ok) {
    return jsonResponse(
      { valid: false, payload: null, error: bodyRes.error },
      bodyRes.status,
    );
  }

  let parsed: Record<string, unknown>;
  try {
    parsed = asRecord(JSON.parse(bodyRes.text));
  } catch {
    return jsonResponse(
      { valid: false, payload: null, error: "Malformed JSON request body" },
      400,
    );
  }

  if (parsed.public_key !== undefined) {
    return jsonResponse(
      {
        valid: false,
        payload: null,
        error:
          "Caller-supplied public_key override is rejected; server verifies strictly against the configured production authority key",
      },
      400,
    );
  }

  const token = readString(parsed, "token");
  if (!token) {
    return jsonResponse(
      { valid: false, payload: null, error: "Missing token field" },
      400,
    );
  }

  let publicKey: string;
  if (env.AXIOM_GATE_LICENSE_PUBKEY_HEX?.trim()) {
    publicKey = env.AXIOM_GATE_LICENSE_PUBKEY_HEX.trim();
  } else if (env.AXIOM_GATE_LICENSE_PRIVKEY_HEX?.trim()) {
    try {
      publicKey = derivePublicKey(env.AXIOM_GATE_LICENSE_PRIVKEY_HEX);
    } catch {
      return jsonResponse(
        {
          valid: false,
          payload: null,
          error: "Server public key misconfigured",
        },
        500,
      );
    }
  } else {
    return jsonResponse(
      {
        valid: false,
        payload: null,
        error: "License authority public key is not configured",
      },
      503,
    );
  }

  const result = verifyLicenseToken(token, publicKey);
  if (!result.valid || !result.payload) {
    return jsonResponse({
      valid: false,
      revoked: false,
      expired: result.expired,
      payload: result.payload,
      public_key: result.public_key,
      error: result.error ?? "License verification failed",
    });
  }

  if (env.LICENSE_KV) {
    const [revokedById, revokedByMembership] = await Promise.all([
      env.LICENSE_KV.get(`revoked:${result.payload.license_id}`),
      env.LICENSE_KV.get(
        `revoked_membership:${result.payload.whop_membership_id}`,
      ),
    ]);
    if (revokedById !== null || revokedByMembership !== null) {
      return jsonResponse({
        valid: false,
        revoked: true,
        expired: false,
        payload: result.payload,
        public_key: result.public_key,
        error: "License has been revoked",
      });
    }
  }

  return jsonResponse({
    valid: true,
    revoked: false,
    expired: false,
    payload: result.payload,
    public_key: result.public_key,
  });
}

function handleGoogleSiteVerification(
  pathname: string,
  env: WorkerEnv,
): Response {
  const filename = pathname.slice(1);
  const configured = env.GOOGLE_SITE_VERIFICATION?.trim();
  if (!configured || !/^google[a-zA-Z0-9_-]{4,64}\.html$/.test(filename)) {
    return new Response("Not Found", {
      status: 404,
      headers: {
        "Content-Type": "text/plain; charset=utf-8",
        "Cache-Control": "no-store",
        "X-Content-Type-Options": "nosniff",
      },
    });
  }
  const expectedFilename = configured.endsWith(".html")
    ? configured
    : `${configured}.html`;
  if (filename !== expectedFilename) {
    return new Response("Not Found", {
      status: 404,
      headers: {
        "Content-Type": "text/plain; charset=utf-8",
        "Cache-Control": "no-store",
        "X-Content-Type-Options": "nosniff",
      },
    });
  }
  return new Response(`google-site-verification: ${filename}`, {
    status: 200,
    headers: {
      "Content-Type": "text/html; charset=utf-8",
      "Cache-Control": "public, max-age=3600",
      "X-Content-Type-Options": "nosniff",
    },
  });
}

export async function handleWorkerRequest(
  request: Request,
  env: WorkerEnv,
  ctx?: ExecutionContext,
): Promise<Response> {
  try {
    const url = new URL(request.url);
    const { pathname } = url;

    if (pathname === "/api/health") {
      if (request.method !== "GET" && request.method !== "HEAD") {
        return jsonResponse({ ok: false, error: "Method not allowed" }, 405, {
          Allow: "GET, HEAD",
        });
      }
      return jsonResponse({
        ok: true,
        service: "axiom-gate-site",
        protocol: "axiom-gate/v1",
      });
    }

    if (pathname === "/api/whop/webhook") {
      return await handleWhopWebhook(request, env, ctx);
    }

    if (pathname === "/api/license/verify") {
      return await handleLicenseVerify(request, env);
    }

    if (pathname === "/api/license/claim") {
      return await handleLicenseClaim(request, env);
    }

    if (pathname === "/api" || pathname.startsWith("/api/")) {
      return jsonResponse({ ok: false, error: "Not found" }, 404);
    }

    if (/^\/google[^/]*\.html$/.test(pathname)) {
      if (request.method !== "GET" && request.method !== "HEAD") {
        return new Response("Method Not Allowed", {
          status: 405,
          headers: { Allow: "GET, HEAD" },
        });
      }
      return handleGoogleSiteVerification(pathname, env);
    }

    if (env.ASSETS) {
      return await env.ASSETS.fetch(request);
    }

    return jsonResponse({ ok: false, error: "Not found" }, 404);
  } catch (err) {
    console.error(
      JSON.stringify({
        message: "unhandled worker error",
        error: err instanceof Error ? err.message : String(err),
      }),
    );
    return jsonResponse({ ok: false, error: "Internal server error" }, 500);
  }
}

export default {
  async fetch(
    request: Request,
    env: WorkerEnv,
    ctx: ExecutionContext,
  ): Promise<Response> {
    return handleWorkerRequest(request, env, ctx);
  },
} satisfies ExportedHandler<WorkerEnv>;
