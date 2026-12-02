import { describe, expect, it } from "vitest";
import { blake3 } from "@noble/hashes/blake3";
import { bytesToHex } from "@noble/hashes/utils";
import worker, {
  computeStandardWebhookSignatureBase64,
  computeWhopHmacHex,
  type KvBinding,
  type KvPutOptions,
  type WorkerEnv,
} from "../src/index";
import {
  base64UrlDecode,
  base64UrlEncode,
  canonicalizeLicensePayload,
  derivePublicKey,
  hashHolderEmail,
  mintLicenseToken,
  verifyLicenseToken,
  type LicensePayload,
} from "../src/license";

class MemoryKv implements KvBinding {
  public readonly store = new Map<string, string>();
  public readonly ttls = new Map<string, number | undefined>();
  public getCalls: string[] = [];

  async get(key: string): Promise<string | null> {
    this.getCalls.push(key);
    return this.store.get(key) ?? null;
  }

  async put(
    key: string,
    value: string,
    options?: KvPutOptions,
  ): Promise<void> {
    this.store.set(key, value);
    this.ttls.set(key, options?.expirationTtl);
  }

  async delete(key: string): Promise<void> {
    this.store.delete(key);
    this.ttls.delete(key);
  }
}

function makeMockCtx(): {
  ctx: ExecutionContext;
  waitForAll: () => Promise<void>;
  count: () => number;
} {
  const tasks: Promise<unknown>[] = [];
  const ctx = {
    waitUntil(promise: Promise<unknown>) {
      tasks.push(promise);
    },
    passThroughOnException() {},
    props: {},
  } as unknown as ExecutionContext;
  return {
    ctx,
    waitForAll: async () => {
      await Promise.all(tasks);
    },
    count: () => tasks.length,
  };
}

async function signStdHeaders(
  msgId: string,
  tsSec: number,
  body: string,
  secret: string,
): Promise<Record<string, string>> {
  const ts = String(tsSec);
  const sig = await computeStandardWebhookSignatureBase64(
    msgId,
    ts,
    body,
    secret,
  );
  return {
    "Content-Type": "application/json",
    "webhook-id": msgId,
    "webhook-timestamp": ts,
    "webhook-signature": `v1,${sig}`,
  };
}

const GOLDEN_PRIVKEY_HEX = "42".repeat(32);
// Cross-language golden vector matched against Rust crates/axiom-gate-cli tests
const GOLDEN_EMAIL = "pro-buyer@axiom-gate.dev";
const GOLDEN_ISSUED_AT_MS = 1767225600000; // 2026-01-01T00:00:00.000Z
const GOLDEN_EXPECTED_PUBKEY =
  "ed25519:2152f8d19b791d24453242e15f2eab6cb7cffa7b6a5ed30097960e069881db12";
const GOLDEN_EXPECTED_EMAIL_HASH =
  "blake3:cf8615e6c1f8eb2a13563c1d9e0b0c9cdd03a49ffe00432accc19958aa24a6f6";
const GOLDEN_EXPECTED_SIG_HEX =
  "d1cfad708c827438a14c0772b685863eaad44f2408673e21895006a46234e8140bb9dd6a38f597decf278f7faab1952b7664eb6a7c805352e4a293c0a1eb8700";
const GOLDEN_EXPECTED_TOKEN =
  "GATE-PRO-V1.eyJleHBpcmVzX2F0X21zIjpudWxsLCJob2xkZXJfZW1haWxfaGFzaCI6ImJsYWtlMzpjZjg2MTVlNmMxZjhlYjJhMTM1NjNjMWQ5ZTBiMGM5Y2RkMDNhNDlmZmUwMDQzMmFjY2MxOTk1OGFhMjRhNmY2IiwiaXNzdWVkX2F0X21zIjoxNzY3MjI1NjAwMDAwLCJsaWNlbnNlX2lkIjoibGljX2dvbGRlbl92MV8wMDAxIiwidGllciI6InByb19hbGwiLCJ2ZXJzaW9uIjoxLCJ3aG9wX21lbWJlcnNoaXBfaWQiOiJtZW1fd2hvcF9nb2xkZW5fMDAwMSJ9.0c-tcIyCdDihTAdytoWGPqrUTyQIZz4hiVAGpGI06BQLud1qOPWX3s8nj3-qsZUrdmTranyAU1LkopPAoeuHAA";

describe("AXIOM Gate Ed25519 License Codec & Cross-Language Golden Vector", () => {
  it("matches official BLAKE3-256 test vector and ASCII-only email normalization", () => {
    const emptyDigest = bytesToHex(blake3(new Uint8Array(0)));
    expect(emptyDigest).toBe(
      "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
    );

    const h1 = hashHolderEmail("  PRO-Buyer@AXIOM-Gate.Dev  ");
    const h2 = hashHolderEmail(GOLDEN_EMAIL);
    expect(h1).toBe(GOLDEN_EXPECTED_EMAIL_HASH);
    expect(h2).toBe(GOLDEN_EXPECTED_EMAIL_HASH);

    // Non-ASCII uppercase characters are NOT lowercased (exact parity with Rust to_ascii_lowercase)
    const unicodeEmail = "Üser@Example.COM";
    const expectedAscii = `blake3:${bytesToHex(
      blake3(new TextEncoder().encode("Üser@example.com")),
    )}`;
    expect(hashHolderEmail(unicodeEmail)).toBe(expectedAscii);
  });

  it("matches RFC 8032 Ed25519 public key derivation and deterministic golden token for [0x42; 32]", () => {
    const pubKey = derivePublicKey(GOLDEN_PRIVKEY_HEX);
    expect(pubKey).toBe(GOLDEN_EXPECTED_PUBKEY);

    const payload: LicensePayload = {
      version: 1,
      license_id: "lic_golden_v1_0001",
      tier: "pro_all",
      holder_email_hash: hashHolderEmail(GOLDEN_EMAIL),
      issued_at_ms: GOLDEN_ISSUED_AT_MS,
      expires_at_ms: null,
      whop_membership_id: "mem_whop_golden_0001",
    };

    const minted = mintLicenseToken(payload, GOLDEN_PRIVKEY_HEX);
    const expectedCanonical = `{"expires_at_ms":null,"holder_email_hash":"${GOLDEN_EXPECTED_EMAIL_HASH}","issued_at_ms":1767225600000,"license_id":"lic_golden_v1_0001","tier":"pro_all","version":1,"whop_membership_id":"mem_whop_golden_0001"}`;

    expect(minted.canonicalJson).toBe(expectedCanonical);
    expect(minted.publicKey).toBe(GOLDEN_EXPECTED_PUBKEY);
    expect(minted.signatureHex).toBe(GOLDEN_EXPECTED_SIG_HEX);
    expect(minted.token).toBe(GOLDEN_EXPECTED_TOKEN);
    expect(minted.token.includes("=")).toBe(false);
    expect(minted.token.includes("+")).toBe(false);
    expect(minted.token.includes("/")).toBe(false);

    const verified = verifyLicenseToken(
      GOLDEN_EXPECTED_TOKEN,
      GOLDEN_EXPECTED_PUBKEY,
      GOLDEN_ISSUED_AT_MS + 60_000,
    );
    expect(verified.valid).toBe(true);
    expect(verified.expired).toBe(false);
    expect(verified.payload).toEqual(payload);
    expect(verified.public_key).toBe(GOLDEN_EXPECTED_PUBKEY);
  });

  it("rejects tampered payloads (returning payload: null), small-order keys/R, expires_at_ms <= issued_at_ms, non-canonical JSON, and expired tokens", () => {
    const pubKey = derivePublicKey(GOLDEN_PRIVKEY_HEX);
    const otherPubKey = derivePublicKey("11".repeat(32));
    const payload: LicensePayload = {
      version: 1,
      license_id: "lic_exp_001",
      tier: "pro_quant",
      holder_email_hash: hashHolderEmail("quant@desk.io"),
      issued_at_ms: 1700000000000,
      expires_at_ms: 1700003600000,
      whop_membership_id: "mem_quant_001",
    };
    const minted = mintLicenseToken(payload, GOLDEN_PRIVKEY_HEX);

    // Valid before expiry
    expect(verifyLicenseToken(minted.token, pubKey, 1700001000000).valid).toBe(
      true,
    );

    // Expired after expires_at_ms
    const expiredRes = verifyLicenseToken(minted.token, pubKey, 1700003600001);
    expect(expiredRes.valid).toBe(false);
    expect(expiredRes.expired).toBe(true);

    // Wrong public key -> payload MUST be null on invalid signature
    const wrongKeyRes = verifyLicenseToken(
      minted.token,
      otherPubKey,
      1700001000000,
    );
    expect(wrongKeyRes.valid).toBe(false);
    expect(wrongKeyRes.expired).toBe(false);
    expect(wrongKeyRes.payload).toBeNull();

    // Small-order identity public key (0x01 || 0x00*31) rejected
    const smallOrderPubHex = `01${"00".repeat(31)}`;
    const smallOrderKeyRes = verifyLicenseToken(
      minted.token,
      `ed25519:${smallOrderPubHex}`,
      1700001000000,
    );
    expect(smallOrderKeyRes.valid).toBe(false);
    expect(smallOrderKeyRes.payload).toBeNull();

    // Small-order R point in signature rejected
    const parts = minted.token.split(".");
    const smallOrderRSig = new Uint8Array(64);
    smallOrderRSig[0] = 0x01; // identity point R, S=0
    const smallOrderToken = `${parts[0]}.${parts[1]}.${base64UrlEncode(smallOrderRSig)}`;
    const smallOrderRRes = verifyLicenseToken(
      smallOrderToken,
      pubKey,
      1700001000000,
    );
    expect(smallOrderRRes.valid).toBe(false);
    expect(smallOrderRRes.payload).toBeNull();

    // expires_at_ms <= issued_at_ms rejected
    expect(() =>
      mintLicenseToken(
        {
          ...payload,
          expires_at_ms: payload.issued_at_ms,
        },
        GOLDEN_PRIVKEY_HEX,
      ),
    ).toThrow(/greater than issued_at_ms/);

    // Tampered 1 character in payload segment -> payload MUST be null
    const mutatedPayloadBytes = base64UrlDecode(parts[1]);
    mutatedPayloadBytes[mutatedPayloadBytes.length - 2] ^= 0x01;
    const tamperedToken = `${parts[0]}.${base64UrlEncode(mutatedPayloadBytes)}.${parts[2]}`;
    const tamperedRes = verifyLicenseToken(tamperedToken, pubKey, 1700001000000);
    expect(tamperedRes.valid).toBe(false);
    expect(tamperedRes.payload).toBeNull();

    // Non-canonical JSON (key order swapped) rejected
    const nonCanonicalJson = JSON.stringify({
      version: 1,
      tier: "pro_quant",
      license_id: "lic_exp_001",
      holder_email_hash: payload.holder_email_hash,
      issued_at_ms: 1700000000000,
      expires_at_ms: 1700003600000,
      whop_membership_id: "mem_quant_001",
    });
    expect(nonCanonicalJson).not.toBe(canonicalizeLicensePayload(payload));
    const nonCanonToken = `GATE-PRO-V1.${base64UrlEncode(new TextEncoder().encode(nonCanonicalJson))}.${parts[2]}`;
    const nonCanonRes = verifyLicenseToken(nonCanonToken, pubKey, 1700001000000);
    expect(nonCanonRes.valid).toBe(false);
    expect(nonCanonRes.error).toContain("canonical");
  });
});

describe("AXIOM Gate Cloudflare Worker Routes", () => {
  function makeEnv(
    kv: MemoryKv = new MemoryKv(),
    overrides: Partial<WorkerEnv> = {},
  ): WorkerEnv {
    return {
      LICENSE_KV: kv,
      WHOP_WEBHOOK_SECRET: "ws_test_whop_standard_secret_2026_raw_utf8",
      AXIOM_GATE_LICENSE_PRIVKEY_HEX: GOLDEN_PRIVKEY_HEX,
      AXIOM_GATE_LICENSE_PUBKEY_HEX: derivePublicKey(GOLDEN_PRIVKEY_HEX),
      WHOP_PRODUCT_PRO_ALL: "prod_pro_all",
      WHOP_PRODUCT_TEAM_ORG: "prod_team_org",
      WHOP_PRODUCT_PRO_QUANT: "prod_pro_quant",
      WHOP_PRODUCT_PRO_GITHUB: "prod_pro_github",
      WHOP_PRODUCT_PRO_CSV: "prod_pro_csv",
      ASSETS: {
        async fetch(req: Request) {
          return new Response(`ASSET:${new URL(req.url).pathname}`, {
            status: 200,
          });
        },
      },
      ...overrides,
    };
  }

  it("serves GET /api/health with security headers, returns Allow header on 405, and returns JSON 404 on unknown /api/* routes", async () => {
    const { ctx } = makeMockCtx();
    const env = makeEnv();

    const res = await worker.fetch(
      new Request("https://gate.example.com/api/health"),
      env,
      ctx,
    );
    expect(res.status).toBe(200);
    expect(res.headers.get("Strict-Transport-Security")).toContain("max-age=");
    expect(res.headers.get("Content-Security-Policy")).toBe(
      "default-src 'none'; frame-ancestors 'none'",
    );
    expect(res.headers.get("X-Frame-Options")).toBe("DENY");
    expect(res.headers.get("X-Content-Type-Options")).toBe("nosniff");
    expect(res.headers.get("Referrer-Policy")).toBe("no-referrer");
    expect(await res.json()).toEqual({
      ok: true,
      service: "axiom-gate-site",
      protocol: "axiom-gate/v1",
    });

    const badMethod = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "GET",
      }),
      env,
      ctx,
    );
    expect(badMethod.status).toBe(405);
    expect(badMethod.headers.get("Allow")).toBe("POST");

    const unknownApi = await worker.fetch(
      new Request("https://gate.example.com/api/nonexistent"),
      env,
      ctx,
    );
    expect(unknownApi.status).toBe(404);
    expect(unknownApi.headers.get("Content-Type")).toContain(
      "application/json",
    );
    expect(await unknownApi.json()).toEqual({ ok: false, error: "Not found" });
  });

  it("fails closed (404) on /google*.html when GOOGLE_SITE_VERIFICATION is empty or unset (AG-12)", async () => {
    const { ctx } = makeMockCtx();
    const unsetEnv = makeEnv();
    const emptyEnv = makeEnv(new MemoryKv(), { GOOGLE_SITE_VERIFICATION: "" });
    const whitespaceEnv = makeEnv(new MemoryKv(), {
      GOOGLE_SITE_VERIFICATION: "   ",
    });

    for (const env of [unsetEnv, emptyEnv, whitespaceEnv]) {
      const res = await worker.fetch(
        new Request("https://gate.example.com/google1a2b3c4d5e6f7890.html"),
        env,
        ctx,
      );
      expect(res.status).toBe(404);
    }

    const restrictedEnv = makeEnv(new MemoryKv(), {
      GOOGLE_SITE_VERIFICATION: "google9988776655443322.html",
    });
    const wrongFile = await worker.fetch(
      new Request("https://gate.example.com/google1a2b3c4d5e6f7890.html"),
      restrictedEnv,
      ctx,
    );
    expect(wrongFile.status).toBe(404);

    const rightFile = await worker.fetch(
      new Request("https://gate.example.com/google9988776655443322.html"),
      restrictedEnv,
      ctx,
    );
    expect(rightFile.status).toBe(200);
    expect(await rightFile.text()).toBe(
      "google-site-verification: google9988776655443322.html",
    );
  });

  it("rejects legacy X-Whop-Signature by default, validates timestamp regex and signature count <= 8, and rejects invalid UTF-8 / oversized bodies", async () => {
    const { ctx } = makeMockCtx();
    const env = makeEnv();
    const rawBody = JSON.stringify({
      type: "payment.succeeded",
      data: {
        id: "pay_legacy_001",
        membership: { id: "mem_legacy_001" },
        product: { id: "prod_pro_all" },
        user: { email: "dev@company.com" },
      },
    });
    const legacySig = await computeWhopHmacHex(
      rawBody,
      env.WHOP_WEBHOOK_SECRET!,
    );

    // 1. Legacy signature MUST be rejected by default (401)
    const rejectedLegacy = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: {
          "Content-Type": "application/json",
          "X-Whop-Signature": legacySig,
        },
        body: rawBody,
      }),
      env,
      ctx,
    );
    expect(rejectedLegacy.status).toBe(401);

    // 2. Non-digit timestamp ("1700000000.0" or hex) rejected with 401
    const badTs = `${Math.floor(Date.now() / 1000)}.0`;
    const badTsSig = await computeStandardWebhookSignatureBase64(
      "msg_bad_ts",
      badTs,
      rawBody,
      env.WHOP_WEBHOOK_SECRET!,
    );
    const badTsRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: {
          "Content-Type": "application/json",
          "webhook-id": "msg_bad_ts",
          "webhook-timestamp": badTs,
          "webhook-signature": `v1,${badTsSig}`,
        },
        body: rawBody,
      }),
      env,
      ctx,
    );
    expect(badTsRes.status).toBe(401);

    // 3. > 8 signature parts rejected with 401
    const nowSec = String(Math.floor(Date.now() / 1000));
    const goodSig = await computeStandardWebhookSignatureBase64(
      "msg_many_sigs",
      nowSec,
      rawBody,
      env.WHOP_WEBHOOK_SECRET!,
    );
    const nineParts = Array.from({ length: 8 }, () => "v1,AAAA==").concat(
      `v1,${goodSig}`,
    );
    const tooManySigsRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: {
          "Content-Type": "application/json",
          "webhook-id": "msg_many_sigs",
          "webhook-timestamp": nowSec,
          "webhook-signature": nineParts.join(" "),
        },
        body: rawBody,
      }),
      env,
      ctx,
    );
    expect(tooManySigsRes.status).toBe(401);

    // 4. Invalid UTF-8 bytes rejected with 400 (fatal TextDecoder)
    const invalidUtf8 = new Uint8Array([0xff, 0xfe, 0xfd]);
    const badUtf8Res = await worker.fetch(
      new Request("https://gate.example.com/api/license/verify", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: invalidUtf8,
      }),
      env,
      ctx,
    );
    expect(badUtf8Res.status).toBe(400);

    // 5. Streaming oversized payload rejected with 413
    const hugeStream = new ReadableStream<Uint8Array>({
      start(controller) {
        controller.enqueue(new Uint8Array(10 * 1024).fill(0x61));
        controller.enqueue(new Uint8Array(10 * 1024).fill(0x62));
        controller.close();
      },
    });
    const tooLargeRes = await worker.fetch(
      new Request("https://gate.example.com/api/license/verify", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: hugeStream,
        // @ts-expect-error Node fetch requires duplex on streaming Request bodies
        duplex: "half",
      }),
      env,
      ctx,
    );
    expect(tooLargeRes.status).toBe(413);

    // 6. Legacy fallback works ONLY when ALLOW_LEGACY_WHOP_SIG === "true"
    const legacyAllowedEnv = makeEnv(new MemoryKv(), {
      ALLOW_LEGACY_WHOP_SIG: "true",
    });
    const allowedLegacy = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: {
          "Content-Type": "application/json",
          "X-Whop-Signature": legacySig,
        },
        body: rawBody,
      }),
      legacyAllowedEnv,
      ctx,
    );
    expect(allowedLegacy.status).toBe(200);
  });

  it("rejects caller-supplied public_key override on /api/license/verify and avoids KV lookups on invalid tokens (AG-30)", async () => {
    const kv = new MemoryKv();
    const env = makeEnv(kv);
    const { ctx } = makeMockCtx();

    // Attacker supplies their own public_key -> MUST be rejected with 400 and 0 KV reads
    const overrideRes = await worker.fetch(
      new Request("https://gate.example.com/api/license/verify", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({
          token: GOLDEN_EXPECTED_TOKEN,
          public_key: GOLDEN_EXPECTED_PUBKEY,
        }),
      }),
      env,
      ctx,
    );
    expect(overrideRes.status).toBe(400);
    expect(kv.getCalls.length).toBe(0);

    // Invalid signature token -> MUST return valid: false, payload: null, and 0 KV reads
    const parts = GOLDEN_EXPECTED_TOKEN.split(".");
    const forgedToken = `${parts[0]}.${parts[1]}.${base64UrlEncode(new Uint8Array(64).fill(7))}`;
    const invalidRes = await worker.fetch(
      new Request("https://gate.example.com/api/license/verify", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ token: forgedToken }),
      }),
      env,
      ctx,
    );
    expect(invalidRes.status).toBe(200);
    const invalidJson = (await invalidRes.json()) as {
      valid: boolean;
      payload: unknown;
    };
    expect(invalidJson.valid).toBe(false);
    expect(invalidJson.payload).toBeNull();
    expect(kv.getCalls.length).toBe(0);

    // Valid token signed by configured production authority key succeeds
    const okRes = await worker.fetch(
      new Request("https://gate.example.com/api/license/verify", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ token: GOLDEN_EXPECTED_TOKEN }),
      }),
      env,
      ctx,
    );
    expect(okRes.status).toBe(200);
    const okJson = (await okRes.json()) as {
      valid: boolean;
      payload: LicensePayload;
    };
    expect(okJson.valid).toBe(true);
    expect(okJson.payload.license_id).toBe("lic_golden_v1_0001");
  });

  it("rejects unmapped product IDs even when metadata.tier is supplied (AG-30)", async () => {
    const env = makeEnv();
    const { ctx } = makeMockCtx();
    const nowSec = Math.floor(Date.now() / 1000);
    const body = JSON.stringify({
      type: "payment.succeeded",
      data: {
        id: "pay_unmapped_01",
        membership: { id: "mem_unmapped_01" },
        product: { id: "prod_does_not_exist" },
        metadata: { tier: "pro_all" },
        user: { email: "buyer@example.com" },
      },
    });
    const headers = await signStdHeaders(
      "msg_unmapped_01",
      nowSec,
      body,
      env.WHOP_WEBHOOK_SECRET!,
    );
    const res = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers,
        body,
      }),
      env,
      ctx,
    );
    expect(res.status).toBe(400);
  });

  it("revokes authentic Whop v1 nested data.payment.membership.id refunds, falls back to payment KV lookup, and rejects orphan rf_ IDs (AG-09)", async () => {
    const kv = new MemoryKv();
    const env = makeEnv(kv);
    const { ctx } = makeMockCtx();
    const nowSec = Math.floor(Date.now() / 1000);

    // 1. Mint license via payment.succeeded
    const payBody = JSON.stringify({
      type: "payment.succeeded",
      api_version: "v1",
      data: {
        id: "pay_v1_nested_001",
        membership: { id: "mem_v1_nested_001" },
        product: { id: "prod_pro_all" },
        user: { email: "buyer@nested.example" },
      },
    });
    const mintRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: await signStdHeaders(
          "msg_mint_nested_001",
          nowSec,
          payBody,
          env.WHOP_WEBHOOK_SECRET!,
        ),
        body: payBody,
      }),
      env,
      ctx,
    );
    expect(mintRes.status).toBe(200);
    const minted = (await mintRes.json()) as {
      token: string;
      license_id: string;
    };

    // 2. Authentic Whop v1 refund.created: data.id is "rf_...", membership nested at data.payment.membership.id
    const refundBody = JSON.stringify({
      id: "msg_refund_nested_001",
      type: "refund.created",
      api_version: "v1",
      data: {
        id: "rf_whop_998877",
        payment: {
          id: "pay_v1_nested_001",
          membership: { id: "mem_v1_nested_001" },
        },
      },
    });
    const refundRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: await signStdHeaders(
          "msg_refund_nested_001",
          nowSec + 5,
          refundBody,
          env.WHOP_WEBHOOK_SECRET!,
        ),
        body: refundBody,
      }),
      env,
      ctx,
    );
    expect(refundRes.status).toBe(200);
    const refundJson = (await refundRes.json()) as {
      ok: boolean;
      revoked: boolean;
      whop_membership_id: string;
      license_id: string;
    };
    expect(refundJson.ok).toBe(true);
    expect(refundJson.revoked).toBe(true);
    expect(refundJson.whop_membership_id).toBe("mem_v1_nested_001");
    expect(refundJson.license_id).toBe(minted.license_id);
    // MUST NEVER pollute KV with revoked_membership:rf_...
    expect(kv.store.has("revoked_membership:rf_whop_998877")).toBe(false);
    expect(kv.store.has("revoked_membership:mem_v1_nested_001")).toBe(true);

    // 3. Verify & Claim MUST both reject the refunded license
    const verifyRes = await worker.fetch(
      new Request("https://gate.example.com/api/license/verify", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ token: minted.token }),
      }),
      env,
      ctx,
    );
    const verifyJson = (await verifyRes.json()) as {
      valid: boolean;
      revoked: boolean;
    };
    expect(verifyJson.valid).toBe(false);
    expect(verifyJson.revoked).toBe(true);

    const claimRes = await worker.fetch(
      new Request("https://gate.example.com/api/license/claim", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({
          email: "buyer@nested.example",
          payment_id: "pay_v1_nested_001",
        }),
      }),
      env,
      ctx,
    );
    expect(claimRes.status).toBe(404);

    // 4. Fallback via payment:${paymentId} when refund payload only has data.payment.id
    const payBody2 = JSON.stringify({
      type: "payment.succeeded",
      data: {
        id: "pay_lookup_002",
        membership: { id: "mem_lookup_002" },
        product: { id: "prod_pro_csv" },
        user: { email: "csv@lookup.example" },
      },
    });
    const mint2 = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: await signStdHeaders(
          "msg_mint_lookup_002",
          nowSec,
          payBody2,
          env.WHOP_WEBHOOK_SECRET!,
        ),
        body: payBody2,
      }),
      env,
      ctx,
    );
    const minted2 = (await mint2.json()) as { token: string };

    const refundLookupBody = JSON.stringify({
      type: "refund.updated",
      data: {
        id: "rf_lookup_002",
        payment: { id: "pay_lookup_002" },
      },
    });
    const refundLookupRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: await signStdHeaders(
          "msg_refund_lookup_002",
          nowSec + 5,
          refundLookupBody,
          env.WHOP_WEBHOOK_SECRET!,
        ),
        body: refundLookupBody,
      }),
      env,
      ctx,
    );
    expect(refundLookupRes.status).toBe(200);
    const verify2 = (await (
      await worker.fetch(
        new Request("https://gate.example.com/api/license/verify", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({ token: minted2.token }),
        }),
        env,
        ctx,
      )
    ).json()) as { valid: boolean; revoked: boolean };
    expect(verify2.valid).toBe(false);
    expect(verify2.revoked).toBe(true);

    // 5. Orphan rf_ refund with unknown payment MUST fail with 400 (never write revoked_membership:rf_...)
    const orphanRefundBody = JSON.stringify({
      type: "refund.created",
      data: { id: "rf_orphan_999" },
    });
    const orphanRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: await signStdHeaders(
          "msg_orphan_999",
          nowSec + 6,
          orphanRefundBody,
          env.WHOP_WEBHOOK_SECRET!,
        ),
        body: orphanRefundBody,
      }),
      env,
      ctx,
    );
    expect(orphanRes.status).toBe(400);
    expect(kv.store.has("revoked_membership:rf_orphan_999")).toBe(false);
  });

  it("deduplicates webhook-id replays (TTL 86400s), blocks out-of-order refund-before-payment minting, blocks late retries, and allows legitimate newer distinct renewal (AG-13)", async () => {
    const kv = new MemoryKv();
    const env = makeEnv(kv);
    const { ctx } = makeMockCtx();
    const nowSec = Math.floor(Date.now() / 1000);

    // 1. Out-of-order refund.created arrives BEFORE payment.succeeded
    const earlyRefundBody = JSON.stringify({
      type: "refund.created",
      data: {
        id: "rf_ooo_001",
        payment: {
          id: "pay_ooo_001",
          membership: { id: "mem_ooo_001" },
        },
      },
    });
    const earlyRefundRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: await signStdHeaders(
          "msg_ooo_refund",
          nowSec,
          earlyRefundBody,
          env.WHOP_WEBHOOK_SECRET!,
        ),
        body: earlyRefundBody,
      }),
      env,
      ctx,
    );
    expect(earlyRefundRes.status).toBe(200);
    expect(kv.ttls.get("webhook_seen:msg_ooo_refund")).toBe(86_400);

    // 2. Duplicate replay of exact same webhook-id is deduplicated immediately
    const replayRefundRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: await signStdHeaders(
          "msg_ooo_refund",
          nowSec,
          earlyRefundBody,
          env.WHOP_WEBHOOK_SECRET!,
        ),
        body: earlyRefundBody,
      }),
      env,
      ctx,
    );
    expect(replayRefundRes.status).toBe(200);
    const replayJson = (await replayRefundRes.json()) as {
      ok: boolean;
      deduplicated: boolean;
    };
    expect(replayJson.ok).toBe(true);
    expect(replayJson.deduplicated).toBe(true);

    // 3. Delayed payment.succeeded for the ALREADY refunded payment MUST NOT mint or clear revocation
    const delayedPayBody = JSON.stringify({
      type: "payment.succeeded",
      data: {
        id: "pay_ooo_001",
        membership: { id: "mem_ooo_001" },
        product: { id: "prod_pro_all" },
        user: { email: "ooo@example.com" },
      },
    });
    const delayedPayRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: await signStdHeaders(
          "msg_ooo_pay_late",
          nowSec + 10,
          delayedPayBody,
          env.WHOP_WEBHOOK_SECRET!,
        ),
        body: delayedPayBody,
      }),
      env,
      ctx,
    );
    expect(delayedPayRes.status).toBe(200);
    const delayedJson = (await delayedPayRes.json()) as {
      ok: boolean;
      revoked?: boolean;
      token?: string;
    };
    expect(delayedJson.revoked).toBe(true);
    expect(delayedJson.token).toBeUndefined();
    expect(kv.store.has("revoked_membership:mem_ooo_001")).toBe(true);

    // 4. Stale timestamp retry with a new payment ID (ts <= revoked ts) MUST ALSO stay blocked
    const staleNewPayBody = JSON.stringify({
      type: "payment.succeeded",
      data: {
        id: "pay_ooo_stale_002",
        membership: { id: "mem_ooo_001" },
        product: { id: "prod_pro_all" },
        user: { email: "ooo@example.com" },
      },
    });
    const staleRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: await signStdHeaders(
          "msg_ooo_stale_pay",
          nowSec - 5,
          staleNewPayBody,
          env.WHOP_WEBHOOK_SECRET!,
        ),
        body: staleNewPayBody,
      }),
      env,
      ctx,
    );
    expect(staleRes.status).toBe(200);
    const staleJson = (await staleRes.json()) as {
      revoked?: boolean;
      token?: string;
    };
    expect(staleJson.revoked).toBe(true);
    expect(staleJson.token).toBeUndefined();

    // 5. Strictly newer, distinct non-refunded payment DOES reactivate cleanly
    const freshPayBody = JSON.stringify({
      type: "payment.succeeded",
      data: {
        id: "pay_ooo_fresh_003",
        membership: { id: "mem_ooo_001" },
        product: { id: "prod_pro_all" },
        user: { email: "ooo@example.com" },
      },
    });
    const freshRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: await signStdHeaders(
          "msg_ooo_fresh_pay",
          nowSec + 20,
          freshPayBody,
          env.WHOP_WEBHOOK_SECRET!,
        ),
        body: freshPayBody,
      }),
      env,
      ctx,
    );
    expect(freshRes.status).toBe(200);
    const freshJson = (await freshRes.json()) as {
      ok: boolean;
      token: string;
    };
    expect(freshJson.ok).toBe(true);
    expect(freshJson.token.startsWith("GATE-PRO-V1.")).toBe(true);
    expect(kv.store.has("revoked_membership:mem_ooo_001")).toBe(false);
  });

  it("offloads Resend email via ctx.waitUntil with axiom-gate CLI command, handles all tiers, claim by payment/membership, and email-less membership.activated", async () => {
    const kv = new MemoryKv();
    const sentEmails: Array<{
      url: string;
      auth: string | null;
      body: Record<string, unknown>;
    }> = [];
    const origFetch = globalThis.fetch;
    globalThis.fetch = (async (input: RequestInfo | URL, init?: RequestInit) => {
      const url =
        typeof input === "string"
          ? input
          : input instanceof URL
            ? input.toString()
            : input.url;
      const hdrs = new Headers(init?.headers);
      sentEmails.push({
        url,
        auth: hdrs.get("Authorization"),
        body: JSON.parse(String(init?.body ?? "{}")) as Record<string, unknown>,
      });
      return new Response(JSON.stringify({ id: "email_resend_001" }), {
        status: 200,
      });
    }) as typeof fetch;

    try {
      const env = makeEnv(kv, {
        RESEND_API_KEY: "re_test_axiom_gate_key",
        LICENSE_FROM_EMAIL: "AXIOM Gate <noreply@verified-sender.example>",
        WHOP_IGNORED_PRODUCTS: "prod_by0dkdsvWEVja",
      });
      const mockCtx = makeMockCtx();
      const nowSec = Math.floor(Date.now() / 1000);

      // 1. Sibling ignored product -> 200 ignored
      const siblingBody = JSON.stringify({
        type: "payment.succeeded",
        data: {
          id: "pay_sibling_001",
          product_id: "prod_by0dkdsvWEVja",
          email: "reader@wse.example",
        },
      });
      const siblingRes = await worker.fetch(
        new Request("https://gate.example.com/api/whop/webhook", {
          method: "POST",
          headers: await signStdHeaders(
            "msg_sibling_001",
            nowSec,
            siblingBody,
            env.WHOP_WEBHOOK_SECRET!,
          ),
          body: siblingBody,
        }),
        env,
        mockCtx.ctx,
      );
      expect(siblingRes.status).toBe(200);
      expect((await siblingRes.json()) as Record<string, unknown>).toMatchObject(
        { ok: true, ignored: true },
      );

      // 2. Email-less membership.activated before payment -> 200 deferred
      const actBody = JSON.stringify({
        type: "membership.activated",
        data: {
          id: "mem_std_55555",
          product: { id: "prod_pro_all" },
        },
      });
      const actRes = await worker.fetch(
        new Request("https://gate.example.com/api/whop/webhook", {
          method: "POST",
          headers: await signStdHeaders(
            "msg_act_early_55555",
            nowSec,
            actBody,
            env.WHOP_WEBHOOK_SECRET!,
          ),
          body: actBody,
        }),
        env,
        mockCtx.ctx,
      );
      expect(actRes.status).toBe(200);
      expect((await actRes.json()) as Record<string, unknown>).toMatchObject({
        ok: true,
        deferred: true,
      });

      // 3. payment.succeeded mints token and schedules Resend email via ctx.waitUntil
      const payBody = JSON.stringify({
        type: "payment.succeeded",
        api_version: "v1",
        data: {
          id: "pay_whop_98765",
          membership: { id: "mem_std_55555", status: "active" },
          product: { id: "prod_pro_all" },
          user: { email: "QuantDesk@Example.com" },
        },
      });
      const mintRes = await worker.fetch(
        new Request("https://gate.example.com/api/whop/webhook", {
          method: "POST",
          headers: await signStdHeaders(
            "msg_pay_55555",
            nowSec + 1,
            payBody,
            env.WHOP_WEBHOOK_SECRET!,
          ),
          body: payBody,
        }),
        env,
        mockCtx.ctx,
      );
      expect(mintRes.status).toBe(200);
      const mintJson = (await mintRes.json()) as {
        ok: boolean;
        token: string;
        email_dispatched: boolean;
      };
      expect(mintJson.ok).toBe(true);
      expect(mintJson.email_dispatched).toBe(true);
      expect(mockCtx.count()).toBe(1);
      await mockCtx.waitForAll();
      expect(sentEmails.length).toBe(1);
      expect(sentEmails[0].url).toBe("https://api.resend.com/emails");
      expect(String(sentEmails[0].body.text)).toContain(
        "axiom-gate pack verify-license",
      );
      expect(String(sentEmails[0].body.text)).not.toContain("axiom gate ");

      // 4. Late membership.activated with a new webhook-id returns idempotent token
      const lateActRes = await worker.fetch(
        new Request("https://gate.example.com/api/whop/webhook", {
          method: "POST",
          headers: await signStdHeaders(
            "msg_act_late_55555",
            nowSec + 2,
            actBody,
            env.WHOP_WEBHOOK_SECRET!,
          ),
          body: actBody,
        }),
        env,
        mockCtx.ctx,
      );
      expect(lateActRes.status).toBe(200);
      expect((await lateActRes.json()) as Record<string, unknown>).toMatchObject(
        { ok: true, idempotent: true, token: mintJson.token },
      );

      // 5. Claim by payment_id and membership_id works; wrong email fails with 404
      const claimPay = await worker.fetch(
        new Request("https://gate.example.com/api/license/claim", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({
            email: "quantdesk@example.com",
            payment_id: "pay_whop_98765",
          }),
        }),
        env,
        mockCtx.ctx,
      );
      expect(claimPay.status).toBe(200);
      expect((await claimPay.json()) as Record<string, unknown>).toMatchObject({
        ok: true,
        token: mintJson.token,
        whop_membership_id: "mem_std_55555",
      });

      const wrongEmail = await worker.fetch(
        new Request("https://gate.example.com/api/license/claim", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({
            email: "attacker@evil.io",
            membership_id: "mem_std_55555",
          }),
        }),
        env,
        mockCtx.ctx,
      );
      expect(wrongEmail.status).toBe(404);

      // 6. Annual team_org gets 365-day expiry; static routes fall back to ASSETS
      const teamBody = JSON.stringify({
        type: "payment.succeeded",
        data: {
          id: "pay_team_001",
          membership: { id: "mem_team_001" },
          product: { id: "prod_team_org" },
          user: { email: "ops@team.example" },
        },
      });
      const teamRes = await worker.fetch(
        new Request("https://gate.example.com/api/whop/webhook", {
          method: "POST",
          headers: await signStdHeaders(
            "msg_team_001",
            nowSec + 3,
            teamBody,
            env.WHOP_WEBHOOK_SECRET!,
          ),
          body: teamBody,
        }),
        env,
        mockCtx.ctx,
      );
      expect(teamRes.status).toBe(200);
      const teamJson = (await teamRes.json()) as {
        tier: string;
        token: string;
      };
      expect(teamJson.tier).toBe("team_org");
      const decodedTeam = verifyLicenseToken(
        teamJson.token,
        derivePublicKey(GOLDEN_PRIVKEY_HEX),
      );
      expect(decodedTeam.valid).toBe(true);
      expect(
        (decodedTeam.payload!.expires_at_ms as number) -
          decodedTeam.payload!.issued_at_ms,
      ).toBe(365 * 24 * 60 * 60 * 1000);

      const staticRes = await worker.fetch(
        new Request("https://gate.example.com/index.html"),
        env,
        mockCtx.ctx,
      );
      expect(staticRes.status).toBe(200);
      expect(await staticRes.text()).toBe("ASSET:/index.html");
    } finally {
      globalThis.fetch = origFetch;
    }
  });
});
