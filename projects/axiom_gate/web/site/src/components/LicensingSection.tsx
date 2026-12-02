import { useEffect, useState } from "react";
import {
  ENTERPRISE_OFFER,
  OPEN_CORE_MODEL_LABEL,
  PRO_OFFERS,
} from "../data/siteData";
import {
  derivePublicKey,
  hashHolderEmail,
  mintLicenseToken,
  verifyLicenseToken,
  type LicenseVerifyResult,
} from "../../worker/src/license";

// Compiled-in production Ed25519 license authority public key (matches wrangler.jsonc & Rust CLI)
const PRODUCTION_LICENSE_PUBKEY =
  "ed25519:70308151048772ebc5d471c99b973bb3b81395184c1d744850c77eabb638f4b3";

// Deterministic public demo signing seed used ONLY when the visitor explicitly loads a sample token.
const SAMPLE_DEMO_PRIVKEY_HEX = "42".repeat(32);
const SAMPLE_DEMO_PUBKEY = derivePublicKey(SAMPLE_DEMO_PRIVKEY_HEX);

const SAMPLE_VALID_TOKEN = mintLicenseToken(
  {
    version: 1,
    license_id: "lic_demo_sample_0001",
    tier: "pro_all",
    holder_email_hash: hashHolderEmail("demo-buyer@example.com"),
    issued_at_ms: 1767225600000,
    expires_at_ms: null,
    whop_membership_id: "mem_whop_demo_0001",
  },
  SAMPLE_DEMO_PRIVKEY_HEX,
).token;

const SAMPLE_EXPIRED_TOKEN = mintLicenseToken(
  {
    version: 1,
    license_id: "lic_expired_demo_0002",
    tier: "pro_quant",
    holder_email_hash: hashHolderEmail("desk@quant.example"),
    issued_at_ms: 1700000000000,
    expires_at_ms: 1700003600000,
    whop_membership_id: "mem_whop_expired_0002",
  },
  SAMPLE_DEMO_PRIVKEY_HEX,
).token;

const SAMPLE_TAMPERED_TOKEN = (() => {
  const parts = SAMPLE_VALID_TOKEN.split(".");
  const last = parts[2];
  const flipped = (last.endsWith("A") ? "B" : "A") + last.slice(1);
  return `${parts[0]}.${parts[1]}.${flipped}`;
})();

export function LicensingSection() {
  const defaultPubKey =
    import.meta.env.VITE_AXIOM_GATE_LICENSE_PUBKEY?.trim() ||
    PRODUCTION_LICENSE_PUBKEY;

  const individualOffers = PRO_OFFERS.filter(
    (offer) => offer.billingModel === "individual_perpetual",
  );
  const teamOrgOffer = PRO_OFFERS.find((offer) => offer.tier === "team_org");

  const [tokenInput, setTokenInput] = useState<string>("");
  const [pubKeyInput, setPubKeyInput] = useState<string>(defaultPubKey);
  const [verifyResult, setVerifyResult] = useState<LicenseVerifyResult | null>(
    null,
  );
  const [verifyMs, setVerifyMs] = useState<number>(0);

  const [claimEmail, setClaimEmail] = useState<string>("");
  const [claimRefId, setClaimRefId] = useState<string>(() => {
    if (typeof window === "undefined") return "";
    const params = new URLSearchParams(window.location.search);
    return (
      params.get("membership_id") ||
      params.get("payment") ||
      params.get("payment_id") ||
      ""
    );
  });

  // Scrub Whop checkout redirect identifiers from browser URL history & Referrer immediately
  useEffect(() => {
    if (typeof window === "undefined") return;
    const url = new URL(window.location.href);
    const sensitiveParams = ["payment", "payment_id", "membership_id"];
    let dirty = false;
    for (const key of sensitiveParams) {
      if (url.searchParams.has(key)) {
        url.searchParams.delete(key);
        dirty = true;
      }
    }
    if (dirty) {
      const cleaned = `${url.pathname}${url.search}${url.hash}`;
      window.history.replaceState(null, "", cleaned);
    }
  }, []);

  const [claimBusy, setClaimBusy] = useState<boolean>(false);
  const [claimStatus, setClaimStatus] = useState<{
    ok: boolean;
    message: string;
    token?: string;
    tier?: string;
  } | null>(null);

  async function handleClaimLicense(evt: React.FormEvent) {
    evt.preventDefault();
    const email = claimEmail.trim();
    const refId = claimRefId.trim();
    if (!email || !refId) {
      setClaimStatus({
        ok: false,
        message:
          "Enter both your checkout email and Whop membership or payment ID.",
      });
      return;
    }
    setClaimBusy(true);
    setClaimStatus(null);
    try {
      const payload = refId.startsWith("pay_")
        ? { email, payment_id: refId }
        : { email, membership_id: refId };
      const resp = await fetch("/api/license/claim", {
        method: "POST",
        headers: { "Content-Type": "application/json" },
        body: JSON.stringify(payload),
      });
      const json = (await resp.json()) as {
        ok?: boolean;
        token?: string;
        tier?: string;
        public_key?: string;
        error?: string;
      };
      if (!resp.ok || !json.ok || !json.token) {
        setClaimStatus({
          ok: false,
          message:
            json.error ||
            "No active license found for that email and Whop ID.",
        });
      } else {
        setClaimStatus({
          ok: true,
          message: `Retrieved verified ${json.tier ?? "pro"} offline Ed25519 license token.`,
          token: json.token,
          tier: json.tier,
        });
        setTokenInput(json.token);
        const keyToUse = json.public_key || defaultPubKey;
        setPubKeyInput(keyToUse);
        runOfflineVerification(json.token, keyToUse);
      }
    } catch {
      setClaimStatus({
        ok: false,
        message:
          "Could not reach /api/license/claim. Verify your connection and retry.",
      });
    } finally {
      setClaimBusy(false);
    }
  }

  function runOfflineVerification(token: string, pubKey: string) {
    const t0 = performance.now();
    const res = verifyLicenseToken(token, pubKey);
    const elapsed = Number(Math.max(0.01, performance.now() - t0).toFixed(3));
    setVerifyResult(res);
    setVerifyMs(elapsed);
  }

  function handleLoadSample(kind: "valid" | "expired" | "tampered") {
    const nextToken =
      kind === "valid"
        ? SAMPLE_VALID_TOKEN
        : kind === "expired"
          ? SAMPLE_EXPIRED_TOKEN
          : SAMPLE_TAMPERED_TOKEN;
    setTokenInput(nextToken);
    setPubKeyInput(SAMPLE_DEMO_PUBKEY);
    runOfflineVerification(nextToken, SAMPLE_DEMO_PUBKEY);
  }

  function handleResetProductionKey() {
    setPubKeyInput(defaultPubKey);
    if (tokenInput.trim()) {
      runOfflineVerification(tokenInput, defaultPubKey);
    } else {
      setVerifyResult(null);
    }
  }

  const usingDemoKey = pubKeyInput.trim() === SAMPLE_DEMO_PUBKEY;

  return (
    <section id="licensing" className="chalk-section reveal-section">
      <h2 className="section-heading section-heading--light">
        Open-source core forever, offline Ed25519 Pro and Team licenses
      </h2>
      <p className="section-intro section-intro--light">
        <strong>{OPEN_CORE_MODEL_LABEL}.</strong> Run the CLI, frozen TCB, MCP
        server, SDKs, Local Gate Studio, HTML/JSON <code>audit export</code>,
        and all four Core tools free forever. Commercial Pro Packs unlock via
        signed <code>GATE-PRO-V1</code> tokens minted automatically on Whop
        checkout with zero phone-home telemetry at runtime.
      </p>

      <div className="mit-pledge-strip" role="note">
        <p className="mit-pledge-title">MIT Forever Core Pledge</p>
        <p className="mit-pledge-copy">
          The Core firewall engine, <code>1,764</code>-line frozen{" "}
          <code>axiom-tcb</code>, MCP server, SDKs, HTML/JSON{" "}
          <code>audit export</code>, and 4 Core packs stay permanently{" "}
          <strong>MIT / Apache-2.0</strong>: zero relicensing bait-and-switch,
          zero runtime telemetry, and a 14-day technical-failure refund
          guarantee on all commercial packs.
        </p>
      </div>

      {/* Primary Core vs Individual Perpetual Ledger */}
      <div className="pricing-columns">
        <div className="pricing-col">
          <h3 className="chalk-subheading">Open-Source Core</h3>
          <p className="price-figure tabular">$0</p>
          <p className="price-cadence">
            MIT OR Apache-2.0 (Permanent). No account, no license key, no
            telemetry.
          </p>
          <ul className="chalk-list">
            <li>
              <code>axiom-gate</code> native Rust CLI and frozen 1,764-line TCB
            </li>
            <li>MCP stdio and authenticated localhost Streamable HTTP server</li>
            <li>
              Python and TypeScript SDKs with OpenAI, Anthropic, and Vercel
              adapters
            </li>
            <li>
              Local Gate Studio console, 10-vector zero-Z3 Attack Arena, and
              signed HTML/JSON <code>audit export</code>
            </li>
            <li>
              4 Core tools: <code>secret_safe_reader</code>,{" "}
              <code>capped_refund_guard</code>,{" "}
              <code>allowlisted_webhook_sender</code>,{" "}
              <code>jailed_report_writer</code>
            </li>
          </ul>
          <pre className="code-obsidian" style={{ marginTop: "1.25rem" }}>
            <code>axiom-gate arena --json</code>
          </pre>
        </div>

        <div className="pricing-col pricing-col--bordered">
          <h3 className="chalk-subheading">
            Individual Perpetual Pro Packs (1 Developer, v1.x)
          </h3>
          <p className="price-cadence">
            One-time end-user purchase via Whop. Instant offline-verifiable
            Ed25519 token (<code>expires_at_ms: null</code>) issued via
            Cloudflare Worker webhook.
          </p>

          <div className="pro-offer-list">
            {individualOffers.map((offer) => (
              <div key={offer.tier} className="pro-offer-row">
                <div>
                  <p className="pro-offer-title">
                    {offer.name}
                    <span className="pro-offer-price mono tabular">
                      {offer.priceLabel}
                    </span>
                  </p>
                  <p className="pro-offer-desc">{offer.summary}</p>
                  <p className="pro-offer-cadence">{offer.cadence}</p>
                  {!offer.checkoutUrl && (
                    <p className="preview-note mono">
                      Preview mode: set {offer.envKey} at build time to enable
                      live Whop checkout.
                    </p>
                  )}
                </div>

                <div>
                  {offer.checkoutUrl ? (
                    <a
                      href={offer.checkoutUrl}
                      target="_blank"
                      rel="noopener noreferrer"
                      className="btn-chalk-primary"
                    >
                      Buy on Whop
                    </a>
                  ) : (
                    <span className="chalk-status-cell chalk-status-cell--amber">
                      PREVIEW MODE
                    </span>
                  )}
                </div>
              </div>
            ))}
          </div>
        </div>
      </div>

      {/* Team / Org Annual ($299/yr) + Enterprise Custom */}
      <div className="pricing-columns pricing-columns--team">
        {teamOrgOffer && (
          <div className="pricing-col">
            <h3 className="chalk-subheading">{teamOrgOffer.name}</h3>
            <p className="price-figure tabular">{teamOrgOffer.priceLabel}</p>
            <p className="price-cadence">{teamOrgOffer.cadence}</p>
            <p className="chalk-copy">{teamOrgOffer.summary}</p>
            <ul className="chalk-list">
              {teamOrgOffer.includes.map((item) => (
                <li key={item}>{item}</li>
              ))}
            </ul>
            <div style={{ marginTop: "1.25rem" }}>
              {teamOrgOffer.checkoutUrl ? (
                <a
                  href={teamOrgOffer.checkoutUrl}
                  target="_blank"
                  rel="noopener noreferrer"
                  className="btn-chalk-primary"
                >
                  Subscribe on Whop ({teamOrgOffer.priceLabel})
                </a>
              ) : (
                <div>
                  <span className="chalk-status-cell chalk-status-cell--amber">
                    PREVIEW MODE
                  </span>
                  <p className="preview-note mono">
                    Preview mode: set {teamOrgOffer.envKey} at build time to
                    enable live Whop checkout.
                  </p>
                </div>
              )}
            </div>
          </div>
        )}

        <div className="pricing-col pricing-col--bordered">
          <h3 className="chalk-subheading">{ENTERPRISE_OFFER.name}</h3>
          <p className="price-figure">{ENTERPRISE_OFFER.priceLabel}</p>
          <p className="price-cadence">{ENTERPRISE_OFFER.cadence}</p>
          <p className="chalk-copy">{ENTERPRISE_OFFER.summary}</p>
          <ul className="chalk-list">
            {ENTERPRISE_OFFER.includes.map((item) => (
              <li key={item}>{item}</li>
            ))}
          </ul>
          <div style={{ marginTop: "1.25rem" }}>
            <a
              href={ENTERPRISE_OFFER.mailtoHref}
              className="btn-chalk-secondary"
            >
              Contact {ENTERPRISE_OFFER.contactEmail}
            </a>
          </div>
        </div>
      </div>

      {/* Interactive Offline Ed25519 Token Verifier */}
      <div
        className="chalk-tool-block"
        aria-label="Live GATE-PRO-V1 license verifier"
      >
        <div className="chalk-tool-header">
          <div>
            <h3 className="chalk-subheading" style={{ margin: 0 }}>
              Live offline GATE-PRO-V1 license verifier
            </h3>
            <p className="chalk-copy" style={{ marginTop: "0.35rem" }}>
              Defaults to the compiled-in production Ed25519 authority key and
              runs the exact strict RFC 8785 JCS, BLAKE3-256, and RFC 8032
              Ed25519 verification logic shared by our Cloudflare Worker and
              Rust <code>axiom-gate pack verify-license</code>.
            </p>
          </div>

          <div
            className="chalk-segmented"
            role="group"
            aria-label="Load demo sample license tokens"
          >
            <button
              type="button"
              className="chalk-seg-option"
              aria-selected={tokenInput === SAMPLE_VALID_TOKEN}
              onClick={() => handleLoadSample("valid")}
            >
              Valid demo
            </button>
            <button
              type="button"
              className="chalk-seg-option"
              aria-selected={tokenInput === SAMPLE_EXPIRED_TOKEN}
              onClick={() => handleLoadSample("expired")}
            >
              Expired demo
            </button>
            <button
              type="button"
              className="chalk-seg-option"
              aria-selected={tokenInput === SAMPLE_TAMPERED_TOKEN}
              onClick={() => handleLoadSample("tampered")}
            >
              Tampered demo
            </button>
          </div>
        </div>

        <div className="chalk-form-grid">
          <div>
            <label htmlFor="license-token-input" className="chalk-field-label">
              License token (
              <code>GATE-PRO-V1.&lt;payload_b64url&gt;.&lt;sig_b64url&gt;</code>)
            </label>
            <textarea
              id="license-token-input"
              className="chalk-textarea mono"
              placeholder="Paste your production GATE-PRO-V1 token here, or click a demo sample above"
              value={tokenInput}
              onChange={(e) => setTokenInput(e.target.value)}
              spellCheck={false}
            />
          </div>

          <div>
            <label htmlFor="license-pubkey-input" className="chalk-field-label">
              Signing public key (<code>ed25519:&lt;64_lower_hex&gt;</code>)
            </label>
            <input
              id="license-pubkey-input"
              type="text"
              className="chalk-input mono"
              value={pubKeyInput}
              onChange={(e) => setPubKeyInput(e.target.value)}
              spellCheck={false}
            />
            {usingDemoKey && (
              <p className="preview-note mono">
                Demo test key loaded for sample tokens.{" "}
                <button
                  type="button"
                  className="btn-inline-reset-chalk"
                  onClick={handleResetProductionKey}
                >
                  Reset to production authority key
                </button>
              </p>
            )}
          </div>

          <div className="chalk-action-row">
            <button
              type="button"
              className="btn-chalk-verify"
              onClick={() => runOfflineVerification(tokenInput, pubKeyInput)}
            >
              Verify license token offline
            </button>
            <span className="mono chalk-muted-meta">
              Zero network calls: verified locally via strict @noble/ed25519
              (zip215: false)
            </span>
          </div>
        </div>

        {verifyResult && (
          <div
            className={`chalk-result-box ${
              verifyResult.valid ? "is-valid" : "is-invalid"
            }`}
            role="status"
            aria-live="polite"
          >
            <div className="chalk-result-head">
              <strong>
                {verifyResult.valid
                  ? `Valid offline license (${verifyResult.payload?.tier})`
                  : (verifyResult.error ?? "License token rejected")}
              </strong>
              <span
                className={`chalk-status-cell ${
                  verifyResult.valid
                    ? "chalk-status-cell--emerald"
                    : "chalk-status-cell--vermilion"
                }`}
              >
                {verifyResult.valid
                  ? "VERIFIED"
                  : verifyResult.expired
                    ? "EXPIRED"
                    : "INVALID"}
              </span>
            </div>

            {verifyResult.payload && (
              <ul className="chalk-result-list mono tabular">
                <li>license_id: {verifyResult.payload.license_id}</li>
                <li>tier: {verifyResult.payload.tier}</li>
                <li>
                  holder_email_hash: {verifyResult.payload.holder_email_hash}
                </li>
                <li>
                  issued_at_ms: {verifyResult.payload.issued_at_ms} (
                  {new Date(verifyResult.payload.issued_at_ms).toISOString()})
                </li>
                <li>
                  expires_at_ms:{" "}
                  {verifyResult.payload.expires_at_ms === null
                    ? "null (perpetual)"
                    : `${verifyResult.payload.expires_at_ms} (${new Date(
                        verifyResult.payload.expires_at_ms,
                      ).toISOString()})`}
                </li>
                <li>
                  whop_membership_id: {verifyResult.payload.whop_membership_id}
                </li>
                <li>Verified in browser: {verifyMs} ms</li>
              </ul>
            )}
          </div>
        )}
      </div>

      {/* Live /api/license/claim Form */}
      <div
        className="chalk-tool-block"
        aria-label="Claim purchased Pro license"
      >
        <h3 className="chalk-subheading" style={{ margin: 0 }}>
          Already purchased on Whop? Claim your offline license key
        </h3>
        <p className="chalk-copy" style={{ marginTop: "0.35rem" }}>
          Enter your checkout email and Whop membership ID (<code>mem_...</code>
          ) or payment ID (<code>pay_...</code>) to retrieve your signed{" "}
          <code>GATE-PRO-V1</code> token directly from our Cloudflare Worker.
        </p>

        <form className="chalk-form-grid" onSubmit={handleClaimLicense}>
          <div className="chalk-form-two-col">
            <div>
              <label htmlFor="claim-email-input" className="chalk-field-label">
                Checkout email
              </label>
              <input
                id="claim-email-input"
                type="email"
                className="chalk-input"
                placeholder="you@company.com"
                value={claimEmail}
                onChange={(e) => setClaimEmail(e.target.value)}
              />
            </div>

            <div>
              <label htmlFor="claim-ref-input" className="chalk-field-label">
                Whop Membership ID (<code>mem_...</code>) or Payment ID (
                <code>pay_...</code>)
              </label>
              <input
                id="claim-ref-input"
                type="text"
                className="chalk-input mono"
                placeholder="mem_xxxxxxxx or pay_xxxxxxxx"
                value={claimRefId}
                onChange={(e) => setClaimRefId(e.target.value)}
              />
            </div>
          </div>

          <div className="chalk-action-row">
            <button
              type="submit"
              className="btn-chalk-primary"
              disabled={claimBusy}
            >
              {claimBusy
                ? "Retrieving token..."
                : "Retrieve offline license key"}
            </button>
          </div>
        </form>

        {claimStatus && (
          <div
            className={`chalk-result-box ${
              claimStatus.ok ? "is-valid" : "is-invalid"
            }`}
            role="status"
            aria-live="polite"
          >
            <strong>{claimStatus.message}</strong>
            {claimStatus.token && (
              <pre className="code-obsidian" style={{ marginTop: "0.75rem" }}>
                <code>{`export AXIOM_GATE_LICENSE="${claimStatus.token}"\naxiom-gate pack verify-license --token "$AXIOM_GATE_LICENSE"`}</code>
              </pre>
            )}
          </div>
        )}
      </div>
    </section>
  );
}
