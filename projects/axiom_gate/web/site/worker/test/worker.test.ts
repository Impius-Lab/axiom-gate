import { describe, expect, it } from "vitest";
import { blake3 } from "@noble/hashes/blake3";
import { bytesToHex } from "@noble/hashes/utils";
import worker, {
  computeStandardWebhookSignatureBase64,
  computeWhopHmacHex,
  type KvBinding,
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
  async get(key: string): Promise<string | null> {
    return this.store.get(key) ?? null;
  }
  async put(key: string, value: string): Promise<void> {
    this.store.set(key, value);
  }
  async delete(key: string): Promise<void> {
    this.store.delete(key);
  }
}

const GOLDEN_PRIVKEY_HEX = "42".repeat(32);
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
  it("matches official BLAKE3-256 test vector and normalizes holder email", () => {
    // Official BLAKE3 empty-input digest (matches Rust blake3::hash(b""))
    const emptyDigest = bytesToHex(blake3(new Uint8Array(0)));
    expect(emptyDigest).toBe(
      "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262",
    );

    const h1 = hashHolderEmail("  PRO-Buyer@AXIOM-Gate.Dev  ");
    const h2 = hashHolderEmail(GOLDEN_EMAIL);
    expect(h1).toBe(GOLDEN_EXPECTED_EMAIL_HASH);
    expect(h2).toBe(GOLDEN_EXPECTED_EMAIL_HASH);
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
    const expectedCanonical =
      `{"expires_at_ms":null,"holder_email_hash":"${GOLDEN_EXPECTED_EMAIL_HASH}","issued_at_ms":1767225600000,"license_id":"lic_golden_v1_0001","tier":"pro_all","version":1,"whop_membership_id":"mem_whop_golden_0001"}`;

    expect(minted.canonicalJson).toBe(expectedCanonical);
    expect(minted.publicKey).toBe(GOLDEN_EXPECTED_PUBKEY);
    expect(minted.signatureHex).toBe(GOLDEN_EXPECTED_SIG_HEX);
    expect(minted.token).toBe(GOLDEN_EXPECTED_TOKEN);
    expect(minted.token.includes("=")).toBe(false);
    expect(minted.token.includes("+")).toBe(false);
    expect(minted.token.includes("/")).toBe(false);

    // Verify minted token matches exact cross-language deterministic output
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

  it("rejects tampered payloads, non-canonical JSON, wrong keys, and expired tokens", () => {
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

    // Wrong public key
    const wrongKeyRes = verifyLicenseToken(
      minted.token,
      otherPubKey,
      1700001000000,
    );
    expect(wrongKeyRes.valid).toBe(false);
    expect(wrongKeyRes.expired).toBe(false);

    // Tampered 1 character in payload segment
    const parts = minted.token.split(".");
    const mutatedPayloadBytes = base64UrlDecode(parts[1]);
    mutatedPayloadBytes[mutatedPayloadBytes.length - 2] ^= 0x01;
    const tamperedToken = `${parts[0]}.${base64UrlEncode(mutatedPayloadBytes)}.${parts[2]}`;
    const tamperedRes = verifyLicenseToken(tamperedToken, pubKey, 1700001000000);
    expect(tamperedRes.valid).toBe(false);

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
  function makeEnv(kv: MemoryKv = new MemoryKv()): WorkerEnv {
    return {
      LICENSE_KV: kv,
      WHOP_WEBHOOK_SECRET: "whsec_test_axiom_gate_secret_2026",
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
    };
  }

  it("serves GET /api/health with axiom-gate/v1 protocol", async () => {
    const res = await worker.fetch(
      new Request("https://gate.example.com/api/health"),
      makeEnv(),
    );
    expect(res.status).toBe(200);
    const body = (await res.json()) as Record<string, unknown>;
    expect(body).toEqual({
      ok: true,
      service: "axiom-gate-site",
      protocol: "axiom-gate/v1",
    });
  });

  it("serves /google*.html directly with HTTP 200 and no 307 redirect", async () => {
    const env = makeEnv();
    const res = await worker.fetch(
      new Request("https://gate.example.com/google1a2b3c4d5e6f7890.html"),
      env,
    );
    expect(res.status).toBe(200);
    expect(await res.text()).toBe(
      "google-site-verification: google1a2b3c4d5e6f7890.html",
    );

    const restrictedEnv: WorkerEnv = {
      ...env,
      GOOGLE_SITE_VERIFICATION: "google9988776655443322.html",
    };
    const wrongFile = await worker.fetch(
      new Request("https://gate.example.com/google1a2b3c4d5e6f7890.html"),
      restrictedEnv,
    );
    expect(wrongFile.status).toBe(404);

    const rightFile = await worker.fetch(
      new Request("https://gate.example.com/google9988776655443322.html"),
      restrictedEnv,
    );
    expect(rightFile.status).toBe(200);
    expect(await rightFile.text()).toBe(
      "google-site-verification: google9988776655443322.html",
    );
  });

  it("rejects missing or invalid Whop HMAC signatures with HTTP 401", async () => {
    const env = makeEnv();
    const rawBody = JSON.stringify({
      action: "membership.went_valid",
      data: {
        id: "mem_123",
        product_id: "prod_pro_all",
        email: "dev@company.com",
      },
    });

    const missingSig = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        body: rawBody,
      }),
      env,
    );
    expect(missingSig.status).toBe(401);

    const badSig = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: {
          "Content-Type": "application/json",
          "X-Whop-Signature": "00".repeat(32),
        },
        body: rawBody,
      }),
      env,
    );
    expect(badSig.status).toBe(401);
  });

  it("mints idempotently on membership.went_valid, verifies via /api/license/verify, and revokes on membership.went_invalid", async () => {
    const kv = new MemoryKv();
    const env = makeEnv(kv);

    const validEvent = JSON.stringify({
      action: "membership.went_valid",
      data: {
        id: "mem_live_9001",
        product_id: "prod_pro_all",
        email: "Buyer@Enterprise.io",
      },
    });
    const validSig = await computeWhopHmacHex(
      validEvent,
      env.WHOP_WEBHOOK_SECRET!,
    );

    // 1. First webhook mints a fresh license
    const mintRes1 = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: {
          "Content-Type": "application/json",
          "X-Whop-Signature": validSig,
        },
        body: validEvent,
      }),
      env,
    );
    expect(mintRes1.status).toBe(200);
    const mintJson1 = (await mintRes1.json()) as {
      ok: boolean;
      idempotent: boolean;
      license_id: string;
      tier: string;
      token: string;
      public_key: string;
    };
    expect(mintJson1.ok).toBe(true);
    expect(mintJson1.idempotent).toBe(false);
    expect(mintJson1.tier).toBe("pro_all");
    expect(mintJson1.token.startsWith("GATE-PRO-V1.")).toBe(true);
    expect(mintJson1.public_key).toBe(derivePublicKey(GOLDEN_PRIVKEY_HEX));

    // 2. Duplicate replay returns identical license_id and token (idempotent)
    const mintRes2 = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: {
          "Content-Type": "application/json",
          "whop-signature": `sha256=${validSig}`,
        },
        body: validEvent,
      }),
      env,
    );
    expect(mintRes2.status).toBe(200);
    const mintJson2 = (await mintRes2.json()) as typeof mintJson1;
    expect(mintJson2.idempotent).toBe(true);
    expect(mintJson2.license_id).toBe(mintJson1.license_id);
    expect(mintJson2.token).toBe(mintJson1.token);

    // 3. Stateless + KV verification accepts active token
    const verifyActive = await worker.fetch(
      new Request("https://gate.example.com/api/license/verify", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ token: mintJson1.token }),
      }),
      env,
    );
    expect(verifyActive.status).toBe(200);
    const verifyActiveJson = (await verifyActive.json()) as {
      valid: boolean;
      revoked: boolean;
      payload: LicensePayload;
    };
    expect(verifyActiveJson.valid).toBe(true);
    expect(verifyActiveJson.revoked).toBe(false);
    expect(verifyActiveJson.payload.holder_email_hash).toBe(
      hashHolderEmail("buyer@enterprise.io"),
    );

    // 4. membership.went_invalid revokes the membership in KV
    const revokeEvent = JSON.stringify({
      action: "membership.went_invalid",
      data: { id: "mem_live_9001" },
    });
    const revokeSig = await computeWhopHmacHex(
      revokeEvent,
      env.WHOP_WEBHOOK_SECRET!,
    );
    const revokeRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: {
          "Content-Type": "application/json",
          "X-Whop-Signature": revokeSig,
        },
        body: revokeEvent,
      }),
      env,
    );
    expect(revokeRes.status).toBe(200);
    const revokeJson = (await revokeRes.json()) as {
      ok: boolean;
      revoked: boolean;
      license_id: string;
    };
    expect(revokeJson.ok).toBe(true);
    expect(revokeJson.revoked).toBe(true);
    expect(revokeJson.license_id).toBe(mintJson1.license_id);

    // 5. Subsequent /api/license/verify rejects the revoked token
    const verifyRevoked = await worker.fetch(
      new Request("https://gate.example.com/api/license/verify", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ token: mintJson1.token }),
      }),
      env,
    );
    const verifyRevokedJson = (await verifyRevoked.json()) as {
      valid: boolean;
      revoked: boolean;
      error?: string;
    };
    expect(verifyRevokedJson.valid).toBe(false);
    expect(verifyRevokedJson.revoked).toBe(true);
    expect(verifyRevokedJson.error).toContain("revoked");
  });

  it("handles payment.succeeded for all 4 tiers and falls back to ASSETS on static routes", async () => {
    const env = makeEnv();
    const cases: Array<[string, string]> = [
      ["prod_pro_all", "pro_all"],
      ["prod_pro_quant", "pro_quant"],
      ["prod_pro_github", "pro_github"],
      ["prod_pro_csv", "pro_csv"],
    ];

    for (const [productId, expectedTier] of cases) {
      const body = JSON.stringify({
        event: "payment.succeeded",
        data: {
          membership_id: `mem_${expectedTier}`,
          product_id: productId,
          user: { email: `${expectedTier}@acme.org` },
        },
      });
      const sig = await computeWhopHmacHex(body, env.WHOP_WEBHOOK_SECRET!);
      const res = await worker.fetch(
        new Request("https://gate.example.com/api/whop/webhook", {
          method: "POST",
          headers: { "X-Whop-Signature": sig },
          body,
        }),
        env,
      );
      expect(res.status).toBe(200);
      const json = (await res.json()) as { tier: string; token: string };
      expect(json.tier).toBe(expectedTier);
      expect(verifyLicenseToken(json.token, derivePublicKey(GOLDEN_PRIVKEY_HEX)).valid).toBe(true);
    }

    const staticRes = await worker.fetch(
      new Request("https://gate.example.com/index.html"),
      env,
    );
    expect(staticRes.status).toBe(200);
    expect(await staticRes.text()).toBe("ASSET:/index.html");
  });

  it("rejects unknown product IDs and supports explicit public_key override + reactivation", async () => {
    const kv = new MemoryKv();
    const env = makeEnv(kv);

    const unknownBody = JSON.stringify({
      action: "membership.went_valid",
      data: {
        id: "mem_unknown_01",
        product_id: "prod_does_not_exist",
        email: "nobody@example.com",
      },
    });
    const unknownSig = await computeWhopHmacHex(
      unknownBody,
      env.WHOP_WEBHOOK_SECRET!,
    );
    const unknownRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: { "X-Whop-Signature": unknownSig },
        body: unknownBody,
      }),
      env,
    );
    expect(unknownRes.status).toBe(400);

    // Verify golden token with explicit public_key override against an env without default pubkey
    const verifyRes = await worker.fetch(
      new Request("https://gate.example.com/api/license/verify", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({
          token: GOLDEN_EXPECTED_TOKEN,
          public_key: GOLDEN_EXPECTED_PUBKEY,
        }),
      }),
      {},
    );
    expect(verifyRes.status).toBe(200);
    const verifyJson = (await verifyRes.json()) as {
      valid: boolean;
      payload: LicensePayload;
    };
    expect(verifyJson.valid).toBe(true);
    expect(verifyJson.payload.license_id).toBe("lic_golden_v1_0001");
  });

  it("verifies Whop Standard Webhooks (ws_ raw UTF-8 secret, v1,<base64>, replay check), supports /api/license/claim by membership_id and payment_id, and triggers Resend email hook", async () => {
    const kv = new MemoryKv();
    const sentEmails: Array<{ url: string; auth: string | null; body: Record<string, unknown> }> = [];
    const origFetch = globalThis.fetch;
    globalThis.fetch = (async (input: RequestInfo | URL, init?: RequestInit) => {
      const url = typeof input === "string" ? input : input instanceof URL ? input.toString() : input.url;
      const hdrs = new Headers(init?.headers);
      sentEmails.push({
        url,
        auth: hdrs.get("Authorization"),
        body: JSON.parse(String(init?.body ?? "{}")) as Record<string, unknown>,
      });
      return new Response(JSON.stringify({ id: "email_resend_001" }), { status: 200 });
    }) as typeof fetch;

    try {
      const stdSecret = "ws_test_whop_standard_secret_2026_raw_utf8";
      const env: WorkerEnv = {
        ...makeEnv(kv),
        WHOP_WEBHOOK_SECRET: stdSecret,
        RESEND_API_KEY: "re_test_axiom_gate_key",
        LICENSE_FROM_EMAIL: "AXIOM Gate <licenses@axiom-gate.dev>",
      };

      const nowSec = String(Math.floor(Date.now() / 1000));
      const msgId = "msg_std_whop_001";
      const payBody = JSON.stringify({
        id: msgId,
        type: "payment.succeeded",
        api_version: "v1",
        data: {
          id: "pay_whop_98765",
          membership: { id: "mem_std_55555", status: "active" },
          product: { id: "prod_pro_all" },
          user: { email: "QuantDesk@Example.com" },
        },
      });
      const b64Sig = await computeStandardWebhookSignatureBase64(
        msgId,
        nowSec,
        payBody,
        stdSecret,
      );

      // 1. Stale timestamp (> 300s old) MUST be rejected with 401
      const staleTs = String(Math.floor(Date.now() / 1000) - 600);
      const staleSig = await computeStandardWebhookSignatureBase64(
        msgId,
        staleTs,
        payBody,
        stdSecret,
      );
      const staleRes = await worker.fetch(
        new Request("https://gate.example.com/api/whop/webhook", {
          method: "POST",
          headers: {
            "Content-Type": "application/json",
            "webhook-id": msgId,
            "webhook-timestamp": staleTs,
            "webhook-signature": `v1,${staleSig}`,
          },
          body: payBody,
        }),
        env,
      );
      expect(staleRes.status).toBe(401);

      // 2. Valid Standard Webhook mints token, indexes payment_id -> membership_id, and sends Resend email
      const mintRes = await worker.fetch(
        new Request("https://gate.example.com/api/whop/webhook", {
          method: "POST",
          headers: {
            "Content-Type": "application/json",
            "webhook-id": msgId,
            "webhook-timestamp": nowSec,
            "webhook-signature": `v1,invalidSig== v1,${b64Sig}`,
          },
          body: payBody,
        }),
        env,
      );
      expect(mintRes.status).toBe(200);
      const mintJson = (await mintRes.json()) as {
        ok: boolean;
        token: string;
        license_id: string;
        email_dispatched: boolean;
      };
      expect(mintJson.ok).toBe(true);
      expect(mintJson.email_dispatched).toBe(true);
      expect(sentEmails.length).toBe(1);
      expect(sentEmails[0].url).toBe("https://api.resend.com/emails");
      expect(sentEmails[0].auth).toBe("Bearer re_test_axiom_gate_key");
      expect(sentEmails[0].body.to).toEqual(["QuantDesk@Example.com"]);

      // 3. Buyer claims via POST /api/license/claim using Whop redirect payment_id + case-insensitive email
      const claimByPay = await worker.fetch(
        new Request("https://gate.example.com/api/license/claim", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({
            email: "quantdesk@example.com",
            payment_id: "pay_whop_98765",
          }),
        }),
        env,
      );
      expect(claimByPay.status).toBe(200);
      const claimPayJson = (await claimByPay.json()) as {
        ok: boolean;
        token: string;
        whop_membership_id: string;
      };
      expect(claimPayJson.ok).toBe(true);
      expect(claimPayJson.token).toBe(mintJson.token);
      expect(claimPayJson.whop_membership_id).toBe("mem_std_55555");

      // 4. Buyer also claims using membership_id directly
      const claimByMem = await worker.fetch(
        new Request("https://gate.example.com/api/license/claim", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({
            email: "quantdesk@example.com",
            membership_id: "mem_std_55555",
          }),
        }),
        env,
      );
      expect(claimByMem.status).toBe(200);

      // 5. Wrong email MUST fail closed with generic 404 (no enumeration oracle)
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
      );
      expect(wrongEmail.status).toBe(404);

      // 6. Whop v1 membership.deactivated revokes membership and blocks future /api/license/claim
      const deactBody = JSON.stringify({
        id: "msg_std_whop_002",
        type: "membership.deactivated",
        api_version: "v1",
        data: { id: "mem_std_55555", status: "expired" },
      });
      const deactSig = await computeStandardWebhookSignatureBase64(
        "msg_std_whop_002",
        nowSec,
        deactBody,
        stdSecret,
      );
      const deactRes = await worker.fetch(
        new Request("https://gate.example.com/api/whop/webhook", {
          method: "POST",
          headers: {
            "Content-Type": "application/json",
            "webhook-id": "msg_std_whop_002",
            "webhook-timestamp": nowSec,
            "webhook-signature": `v1,${deactSig}`,
          },
          body: deactBody,
        }),
        env,
      );
      expect(deactRes.status).toBe(200);

      const claimAfterRevoke = await worker.fetch(
        new Request("https://gate.example.com/api/license/claim", {
          method: "POST",
          headers: { "Content-Type": "application/json" },
          body: JSON.stringify({
            email: "quantdesk@example.com",
            membership_id: "mem_std_55555",
          }),
        }),
        env,
      );
      expect(claimAfterRevoke.status).toBe(404);
    } finally {
      globalThis.fetch = origFetch;
    }
  });

  it("mints annual team_org tokens with default 365-day expiry, supports /api/license/claim and /api/license/verify, and preserves perpetual null expiry for pro_*", async () => {
    const kv = new MemoryKv();
    const rawHexPubKey = derivePublicKey(GOLDEN_PRIVKEY_HEX).replace(
      /^ed25519:/,
      "",
    );
    const env: WorkerEnv = {
      ...makeEnv(kv),
      // Verify bare 64-hex AXIOM_GATE_LICENSE_PUBKEY_HEX (production wrangler.jsonc format)
      AXIOM_GATE_LICENSE_PUBKEY_HEX: rawHexPubKey,
    };

    // 1. Mint team_org via WHOP_PRODUCT_TEAM_ORG with renewal_period_end omitted
    const teamEvent = JSON.stringify({
      action: "payment.succeeded",
      data: {
        id: "pay_team_org_001",
        membership: { id: "mem_team_org_001" },
        product: { id: "prod_team_org" },
        user: { email: "SecOps@AcmeCorp.dev" },
      },
    });
    const teamSig = await computeWhopHmacHex(teamEvent, env.WHOP_WEBHOOK_SECRET!);
    const mintRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: {
          "Content-Type": "application/json",
          "X-Whop-Signature": teamSig,
        },
        body: teamEvent,
      }),
      env,
    );
    expect(mintRes.status).toBe(200);
    const mintJson = (await mintRes.json()) as {
      ok: boolean;
      idempotent: boolean;
      tier: string;
      token: string;
      license_id: string;
    };
    expect(mintJson.ok).toBe(true);
    expect(mintJson.idempotent).toBe(false);
    expect(mintJson.tier).toBe("team_org");

    // 2. Idempotent replay with bare 64-hex AXIOM_GATE_LICENSE_PUBKEY_HEX returns identical token
    const replayRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: {
          "Content-Type": "application/json",
          "X-Whop-Signature": teamSig,
        },
        body: teamEvent,
      }),
      env,
    );
    expect(replayRes.status).toBe(200);
    const replayJson = (await replayRes.json()) as typeof mintJson;
    expect(replayJson.idempotent).toBe(true);
    expect(replayJson.token).toBe(mintJson.token);

    // 3. /api/license/verify validates team_org token and confirms 365-day expires_at_ms
    const verifyRes = await worker.fetch(
      new Request("https://gate.example.com/api/license/verify", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ token: mintJson.token }),
      }),
      env,
    );
    expect(verifyRes.status).toBe(200);
    const verifyJson = (await verifyRes.json()) as {
      valid: boolean;
      revoked: boolean;
      payload: LicensePayload;
    };
    expect(verifyJson.valid).toBe(true);
    expect(verifyJson.revoked).toBe(false);
    expect(verifyJson.payload.tier).toBe("team_org");
    expect(verifyJson.payload.expires_at_ms).not.toBeNull();
    const ttlMs =
      (verifyJson.payload.expires_at_ms as number) -
      verifyJson.payload.issued_at_ms;
    expect(ttlMs).toBe(365 * 24 * 60 * 60 * 1000);

    // 4. /api/license/claim retrieves the team_org token by payment_id + email
    const claimRes = await worker.fetch(
      new Request("https://gate.example.com/api/license/claim", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({
          email: "secops@acmecorp.dev",
          payment_id: "pay_team_org_001",
        }),
      }),
      env,
    );
    expect(claimRes.status).toBe(200);
    const claimJson = (await claimRes.json()) as {
      ok: boolean;
      tier: string;
      token: string;
      expires_at_ms: number | null;
    };
    expect(claimJson.ok).toBe(true);
    expect(claimJson.tier).toBe("team_org");
    expect(claimJson.token).toBe(mintJson.token);
    expect(claimJson.expires_at_ms).toBe(verifyJson.payload.expires_at_ms);

    // 5. Also supports "team_org" plan_id token directly + confirms pro_all keeps expires_at_ms === null
    const planEvent = JSON.stringify({
      action: "membership.activated",
      data: {
        id: "mem_team_plan_token",
        plan_id: "team_org",
        email: "ops@team.dev",
      },
    });
    const planSig = await computeWhopHmacHex(planEvent, env.WHOP_WEBHOOK_SECRET!);
    const planRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: { "X-Whop-Signature": planSig },
        body: planEvent,
      }),
      env,
    );
    expect(planRes.status).toBe(200);
    const planJson = (await planRes.json()) as { tier: string; token: string };
    expect(planJson.tier).toBe("team_org");
    const planDecoded = verifyLicenseToken(
      planJson.token,
      derivePublicKey(GOLDEN_PRIVKEY_HEX),
    );
    expect(planDecoded.valid).toBe(true);
    expect(planDecoded.payload?.expires_at_ms).not.toBeNull();

    const perpEvent = JSON.stringify({
      action: "membership.activated",
      data: {
        id: "mem_ind_perp_001",
        product_id: "prod_pro_all",
        email: "solo@dev.io",
      },
    });
    const perpSig = await computeWhopHmacHex(perpEvent, env.WHOP_WEBHOOK_SECRET!);
    const perpRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: { "X-Whop-Signature": perpSig },
        body: perpEvent,
      }),
      env,
    );
    expect(perpRes.status).toBe(200);
    const perpJson = (await perpRes.json()) as { tier: string; token: string };
    const perpDecoded = verifyLicenseToken(
      perpJson.token,
      derivePublicKey(GOLDEN_PRIVKEY_HEX),
    );
    expect(perpDecoded.valid).toBe(true);
    expect(perpDecoded.payload?.expires_at_ms).toBeNull();
  });

  it("ignores explicitly configured sibling Whop products with HTTP 200 and revokes on v1 refund.created", async () => {
    const kv = new MemoryKv();
    const env: WorkerEnv = {
      ...makeEnv(kv),
      WHOP_IGNORED_PRODUCTS: "prod_by0dkdsvWEVja",
    };

    const siblingBody = JSON.stringify({
      action: "payment.succeeded",
      data: {
        id: "pay_sibling_001",
        product_id: "prod_by0dkdsvWEVja",
        email: "reader@wse.example",
      },
    });
    const siblingSig = await computeWhopHmacHex(siblingBody, env.WHOP_WEBHOOK_SECRET!);
    const siblingRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: { "X-Whop-Signature": siblingSig },
        body: siblingBody,
      }),
      env,
    );
    expect(siblingRes.status).toBe(200);
    const siblingJson = (await siblingRes.json()) as { ok: boolean; ignored: boolean };
    expect(siblingJson.ok).toBe(true);
    expect(siblingJson.ignored).toBe(true);

    // Mint then revoke via Whop v1 refund.created
    const mintBody = JSON.stringify({
      action: "payment.succeeded",
      data: {
        id: "pay_v1_refund_001",
        membership: { id: "mem_v1_refund_001" },
        product: { id: "prod_pro_all" },
        user: { email: "buyer@v1refund.dev" },
      },
    });
    const mintSig = await computeWhopHmacHex(mintBody, env.WHOP_WEBHOOK_SECRET!);
    const mintRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: { "X-Whop-Signature": mintSig },
        body: mintBody,
      }),
      env,
    );
    expect(mintRes.status).toBe(200);
    const minted = (await mintRes.json()) as { token: string };

    const refundBody = JSON.stringify({
      type: "refund.created",
      data: {
        id: "rf_001",
        membership: { id: "mem_v1_refund_001" },
      },
    });
    const refundSig = await computeWhopHmacHex(refundBody, env.WHOP_WEBHOOK_SECRET!);
    const refundRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: { "X-Whop-Signature": refundSig },
        body: refundBody,
      }),
      env,
    );
    expect(refundRes.status).toBe(200);

    const verifyRes = await worker.fetch(
      new Request("https://gate.example.com/api/license/verify", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify({ token: minted.token }),
      }),
      env,
    );
    const verifyJson = (await verifyRes.json()) as { valid: boolean; revoked: boolean };
    expect(verifyJson.valid).toBe(false);
    expect(verifyJson.revoked).toBe(true);
  });

  it("handles email-less Whop v1 membership.activated both before and after payment.succeeded with HTTP 200", async () => {
    const kv = new MemoryKv();
    const env = makeEnv(kv);

    // 1. membership.activated arrives BEFORE payment.succeeded without buyer email -> 200 deferred
    const actBody = JSON.stringify({
      type: "membership.activated",
      data: {
        id: "mem_v1_no_email_001",
        product: { id: "prod_pro_all" },
      },
    });
    const actSig = await computeWhopHmacHex(actBody, env.WHOP_WEBHOOK_SECRET!);
    const earlyRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: { "X-Whop-Signature": actSig },
        body: actBody,
      }),
      env,
    );
    expect(earlyRes.status).toBe(200);
    const earlyJson = (await earlyRes.json()) as { ok: boolean; deferred: boolean };
    expect(earlyJson.ok).toBe(true);
    expect(earlyJson.deferred).toBe(true);

    // 2. payment.succeeded arrives with buyer email -> mints token
    const payBody = JSON.stringify({
      type: "payment.succeeded",
      data: {
        id: "pay_v1_no_email_001",
        membership: { id: "mem_v1_no_email_001" },
        product: { id: "prod_pro_all" },
        user: { email: "buyer@v1order.dev" },
      },
    });
    const paySig = await computeWhopHmacHex(payBody, env.WHOP_WEBHOOK_SECRET!);
    const payRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: { "X-Whop-Signature": paySig },
        body: payBody,
      }),
      env,
    );
    expect(payRes.status).toBe(200);
    const payJson = (await payRes.json()) as { token: string; license_id: string };

    // 3. membership.activated replay arrives AFTER payment.succeeded without email -> 200 idempotent!
    const lateRes = await worker.fetch(
      new Request("https://gate.example.com/api/whop/webhook", {
        method: "POST",
        headers: { "X-Whop-Signature": actSig },
        body: actBody,
      }),
      env,
    );
    expect(lateRes.status).toBe(200);
    const lateJson = (await lateRes.json()) as {
      ok: boolean;
      idempotent: boolean;
      token: string;
    };
    expect(lateJson.ok).toBe(true);
    expect(lateJson.idempotent).toBe(true);
    expect(lateJson.token).toBe(payJson.token);
  });
});
