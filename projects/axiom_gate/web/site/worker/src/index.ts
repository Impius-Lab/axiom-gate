import { bytesToHex } from "@noble/hashes/utils";
import {
  derivePublicKey,
  formatPublicKey,
  hashHolderEmail,
  isValidLicenseTier,
  mintLicenseToken,
  verifyLicenseToken,
  type LicensePayload,
  type LicenseTier,
} from "./license";

export interface KvBinding {
  get(key: string): Promise<string | null>;
  put(key: string, value: string): Promise<void>;
  delete(key: string): Promise<void>;
}

export interface AssetsBinding {
  fetch(request: Request): Promise<Response>;
}

export interface WorkerEnv {
  ASSETS?: AssetsBinding;
  LICENSE_KV?: KvBinding;
  WHOP_WEBHOOK_SECRET?: string;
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
}

const MAX_WEBHOOK_BYTES = 256 * 1024;
const MAX_VERIFY_BYTES = 16 * 1024;
const STANDARD_WEBHOOK_TOLERANCE_SEC = 300;
const TEAM_ORG_DEFAULT_TTL_MS = 365 * 24 * 60 * 60 * 1000;
const TEXT_ENCODER = new TextEncoder();

function jsonResponse(data: unknown, status = 200): Response {
  return new Response(JSON.stringify(data), {
    status,
    headers: {
      "Content-Type": "application/json; charset=utf-8",
      "Cache-Control": "no-store",
      "X-Content-Type-Options": "nosniff",
    },
  });
}

async function readBoundedText(
  request: Request,
  maxBytes: number,
): Promise<{ ok: true; text: string } | { ok: false; status: number; error: string }> {
  const contentLength = request.headers.get("content-length");
  if (contentLength !== null) {
    const parsedLen = Number(contentLength);
    if (Number.isFinite(parsedLen) && parsedLen > maxBytes) {
      return { ok: false, status: 413, error: "Payload too large" };
    }
  }
  const buf = new Uint8Array(await request.arrayBuffer());
  if (buf.byteLength > maxBytes) {
    return { ok: false, status: 413, error: "Payload too large" };
  }
  return { ok: true, text: new TextDecoder("utf-8").decode(buf) };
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
  const tsNum = Number(webhookTimestamp.trim());
  if (!Number.isFinite(tsNum) || !Number.isInteger(tsNum) || tsNum <= 0) {
    return false;
  }
  const nowSec = Math.floor(nowMs / 1000);
  if (Math.abs(nowSec - tsNum) > STANDARD_WEBHOOK_TOLERANCE_SEC) {
    return false;
  }
  const expectedB64 = await computeStandardWebhookSignatureBase64(
    webhookId.trim(),
    webhookTimestamp.trim(),
    rawBody,
    secret,
  );
  const entries = webhookSignature.trim().split(/\s+/);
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
  explicitTier: string | null,
  env: WorkerEnv,
): LicenseTier | null {
  const map: Array<[string | undefined, LicenseTier]> = [
    [env.WHOP_PRODUCT_PRO_ALL || "prod_axiom_gate_pro_all", "pro_all"],
    [env.WHOP_PRODUCT_TEAM_ORG || "prod_axiom_gate_team_org", "team_org"],
    [env.WHOP_PRODUCT_PRO_QUANT || "prod_axiom_gate_pro_quant", "pro_quant"],
    [env.WHOP_PRODUCT_PRO_GITHUB || "prod_axiom_gate_pro_github", "pro_github"],
    [env.WHOP_PRODUCT_PRO_CSV || "prod_axiom_gate_pro_csv", "pro_csv"],
  ];
  for (const candidate of productCandidates) {
    for (const [configuredId, tier] of map) {
      if (configuredId && candidate === configuredId) {
        return tier;
      }
    }
  }
  for (const candidate of productCandidates) {
    if (isValidLicenseTier(candidate)) {
      return candidate;
    }
  }
  if (explicitTier && isValidLicenseTier(explicitTier)) {
    return explicitTier;
  }
  return null;
}

function normalizeTimestampMs(value: unknown): number | null {
  if (value === null || value === undefined || value === "") {
    return null;
  }
  if (typeof value === "number" && Number.isFinite(value) && value >= 0) {
    // Convert Unix seconds (< 1e12) to milliseconds; leave ms intact.
    return value < 1_000_000_000_000 ? Math.trunc(value * 1000) : Math.trunc(value);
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

async function handleWhopWebhook(
  request: Request,
  env: WorkerEnv,
): Promise<Response> {
  if (request.method !== "POST") {
    return jsonResponse({ ok: false, error: "Method not allowed" }, 405);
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

  const validSig =
    stdId && stdTs && stdSig
      ? await verifyStandardWebhookSignature(
          rawBody,
          stdId,
          stdTs,
          stdSig,
          env.WHOP_WEBHOOK_SECRET,
        )
      : await verifyWhopSignature(rawBody, legacySig, env.WHOP_WEBHOOK_SECRET);

  if (!validSig) {
    console.error(
      JSON.stringify({
        message: "whop webhook rejected: invalid hmac signature",
      }),
    );
    return jsonResponse({ ok: false, error: "Invalid webhook signature" }, 401);
  }

  let parsed: Record<string, unknown>;
  try {
    const raw = JSON.parse(rawBody);
    parsed = asRecord(raw);
    if (Object.keys(parsed).length === 0) {
      return jsonResponse({ ok: false, error: "Empty webhook JSON body" }, 400);
    }
  } catch {
    return jsonResponse({ ok: false, error: "Malformed webhook JSON body" }, 400);
  }

  const eventType =
    readString(parsed, "action") ??
    readString(parsed, "event") ??
    readString(parsed, "type") ??
    "";
  const data = Object.keys(asRecord(parsed.data)).length > 0
    ? asRecord(parsed.data)
    : parsed;
  const membershipObj = asRecord(data.membership);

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
      readString(membershipObj, "id") ??
      readString(data, "membership_id") ??
      rawDataId;
    if (!whopMembershipId) {
      return jsonResponse(
        { ok: false, error: "Missing membership_id in webhook payload" },
        400,
      );
    }
    const paymentId =
      eventType === "payment.succeeded" && rawDataId && rawDataId !== whopMembershipId
        ? rawDataId
        : rawDataId?.startsWith("pay_")
          ? rawDataId
          : readString(data, "payment_id");

    const productObj = asRecord(data.product);
    const planObj = asRecord(data.plan);
    const metadataObj = asRecord(data.metadata);
    const productCandidates = [
      readString(data, "product_id"),
      readString(productObj, "id"),
      readString(data, "plan_id"),
      readString(planObj, "id"),
      readString(data, "variant_id"),
    ].filter((val): val is string => val !== null);
    const productId = productCandidates[0] ?? null;
    const explicitTier =
      readString(data, "tier") ?? readString(metadataObj, "tier");
    const tier = resolveProductTier(productCandidates, explicitTier, env);
    if (!tier) {
      const ignoredSet = new Set(
        (env.WHOP_IGNORED_PRODUCTS ?? "")
          .split(",")
          .map((s) => s.trim())
          .filter(Boolean),
      );
      if (productCandidates.some((cid) => ignoredSet.has(cid))) {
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

    if (env.LICENSE_KV) {
      const existingRaw = await env.LICENSE_KV.get(membershipKey);
      if (existingRaw) {
        try {
          const existing = JSON.parse(existingRaw) as StoredLicenseRecord;
          if (
            !existing.revoked &&
            existing.tier === tier &&
            existing.public_key === expectedPubKey
          ) {
            if (paymentId) {
              await env.LICENSE_KV.put(`payment:${paymentId}`, whopMembershipId);
            }
            return jsonResponse({
              ok: true,
              idempotent: true,
              license_id: existing.license_id,
              tier: existing.tier,
              token: existing.token,
              public_key: existing.public_key,
            });
          }
          // Reactivating a previously revoked membership clears stale revocation markers.
          if (existing.revoked && email) {
            await env.LICENSE_KV.delete(`revoked:${existing.license_id}`);
            await env.LICENSE_KV.delete(`revoked_membership:${whopMembershipId}`);
          }
        } catch {
          // Overwrite corrupted KV entry below when email is available.
        }
      }
    }

    if (!email) {
      // Whop v1 `membership.activated` webhooks intentionally omit buyer email
      // while the companion `payment.succeeded` event carries `data.user.email`.
      if (eventType === "membership.activated") {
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
      };
      const serialized = JSON.stringify(record);
      const kvWrites: Promise<void>[] = [
        env.LICENSE_KV.put(membershipKey, serialized),
        env.LICENSE_KV.put(`license:${licenseId}`, serialized),
      ];
      if (paymentId) {
        kvWrites.push(env.LICENSE_KV.put(`payment:${paymentId}`, whopMembershipId));
      }
      await Promise.all(kvWrites);
    }

    let emailDispatched = false;
    if (env.RESEND_API_KEY?.trim()) {
      emailDispatched = await dispatchLicenseEmailViaResend(
        env.RESEND_API_KEY.trim(),
        env.LICENSE_FROM_EMAIL?.trim() || "AXIOM Gate <licenses@axiom-gate.dev>",
        email,
        tier,
        licenseId,
        whopMembershipId,
        minted.token,
        env.AXIOM_GATE_SITE_URL?.trim() || "https://axiom-gate-site.weight-space-engineering.workers.dev",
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
    const whopMembershipId =
      readString(membershipObj, "id") ??
      readString(data, "membership_id") ??
      readString(data, "id");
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
      const existingRaw = await env.LICENSE_KV.get(membershipKey);
      const revocationMarker = JSON.stringify({
        revoked: true,
        revoked_at_ms: nowMs,
        event: eventType,
        whop_membership_id: whopMembershipId,
      });

      const writes: Promise<void>[] = [
        env.LICENSE_KV.put(
          `revoked_membership:${whopMembershipId}`,
          revocationMarker,
        ),
      ];

      if (existingRaw) {
        try {
          const existing = JSON.parse(existingRaw) as StoredLicenseRecord;
          revokedLicenseId = existing.license_id;
          const updated: StoredLicenseRecord = {
            ...existing,
            revoked: true,
            revoked_at_ms: nowMs,
          };
          const serialized = JSON.stringify(updated);
          writes.push(
            env.LICENSE_KV.put(membershipKey, serialized),
            env.LICENSE_KV.put(`license:${existing.license_id}`, serialized),
            env.LICENSE_KV.put(`revoked:${existing.license_id}`, revocationMarker),
          );
        } catch {
          // Membership revocation marker is still persisted.
        }
      }
      await Promise.all(writes);
    }

    console.log(
      JSON.stringify({
        message: "license membership revoked",
        event: eventType,
        whop_membership_id: whopMembershipId,
        license_id: revokedLicenseId,
      }),
    );

    return jsonResponse({
      ok: true,
      revoked: true,
      whop_membership_id: whopMembershipId,
      license_id: revokedLicenseId,
    });
  }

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
          `  axiom gate pack verify-license --token "${token}"`,
          `  export AXIOM_GATE_LICENSE="${token}"`,
          "",
          `You can also re-claim this token anytime at ${siteUrl}/#licensing`,
        ].join("\n"),
      }),
    });
    return resp.ok;
  } catch {
    return false;
  }
}

async function handleLicenseClaim(
  request: Request,
  env: WorkerEnv,
): Promise<Response> {
  if (request.method !== "POST") {
    return jsonResponse({ ok: false, error: "Method not allowed" }, 405);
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
    return jsonResponse({ ok: false, error: "Malformed JSON request body" }, 400);
  }

  const email = readString(parsed, "email");
  const rawMembershipId = readString(parsed, "membership_id");
  const rawPaymentId = readString(parsed, "payment_id") ?? readString(parsed, "payment");
  if (!email || (!rawMembershipId && !rawPaymentId)) {
    return jsonResponse(
      { ok: false, error: "Both email and membership_id (or payment_id) are required" },
      400,
    );
  }

  let membershipId = rawMembershipId;
  if (!membershipId && rawPaymentId) {
    membershipId = await env.LICENSE_KV.get(`payment:${rawPaymentId}`);
  }
  const notFound = () =>
    jsonResponse(
      { ok: false, error: "No active license found for that email and membership or payment ID" },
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
  const emailMatches = await constantTimeEqual(record.holder_email_hash, expectedHash);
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
    return jsonResponse({ valid: false, payload: null, error: "Method not allowed" }, 405);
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

  const token = readString(parsed, "token");
  if (!token) {
    return jsonResponse(
      { valid: false, payload: null, error: "Missing token field" },
      400,
    );
  }

  let publicKey = readString(parsed, "public_key");
  if (!publicKey) {
    if (env.AXIOM_GATE_LICENSE_PUBKEY_HEX?.trim()) {
      publicKey = env.AXIOM_GATE_LICENSE_PUBKEY_HEX.trim();
    } else if (env.AXIOM_GATE_LICENSE_PRIVKEY_HEX?.trim()) {
      try {
        publicKey = derivePublicKey(env.AXIOM_GATE_LICENSE_PRIVKEY_HEX);
      } catch {
        return jsonResponse(
          { valid: false, payload: null, error: "Server public key misconfigured" },
          500,
        );
      }
    } else {
      return jsonResponse(
        { valid: false, payload: null, error: "No public_key provided or configured" },
        400,
      );
    }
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
  if (!/^google[a-zA-Z0-9_-]{4,64}\.html$/.test(filename)) {
    return new Response("Not Found", {
      status: 404,
      headers: { "Content-Type": "text/plain; charset=utf-8" },
    });
  }
  const configured = env.GOOGLE_SITE_VERIFICATION?.trim();
  if (configured) {
    const expectedFilename = configured.endsWith(".html")
      ? configured
      : `${configured}.html`;
    if (filename !== expectedFilename) {
      return new Response("Not Found", {
        status: 404,
        headers: { "Content-Type": "text/plain; charset=utf-8" },
      });
    }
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
): Promise<Response> {
  try {
    const url = new URL(request.url);
    const { pathname } = url;

    if (pathname === "/api/health") {
      if (request.method !== "GET" && request.method !== "HEAD") {
        return jsonResponse({ ok: false, error: "Method not allowed" }, 405);
      }
      return jsonResponse({
        ok: true,
        service: "axiom-gate-site",
        protocol: "axiom-gate/v1",
      });
    }

    if (pathname === "/api/whop/webhook") {
      return await handleWhopWebhook(request, env);
    }

    if (pathname === "/api/license/verify") {
      return await handleLicenseVerify(request, env);
    }

    if (pathname === "/api/license/claim") {
      return await handleLicenseClaim(request, env);
    }

    if (/^\/google[^/]*\.html$/.test(pathname)) {
      if (request.method !== "GET" && request.method !== "HEAD") {
        return new Response("Method Not Allowed", { status: 405 });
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
  async fetch(request: Request, env: WorkerEnv): Promise<Response> {
    return handleWorkerRequest(request, env);
  },
};
