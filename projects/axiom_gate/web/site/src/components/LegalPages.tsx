export type LegalPageId = "terms" | "privacy" | "refunds";

interface LegalPagesProps {
  page: LegalPageId;
  onNavigateLegal: (page: LegalPageId) => void;
  onBackHome: () => void;
}

const LEGAL_TABS: Array<{ id: LegalPageId; label: string; path: string }> = [
  { id: "terms", label: "Terms of Service", path: "/terms" },
  { id: "privacy", label: "Privacy Policy", path: "/privacy" },
  { id: "refunds", label: "Refund Policy", path: "/refunds" },
];

const SITE_ORIGIN =
  "https://axiom-gate-site.weight-space-engineering.workers.dev";

export function LegalPages({
  page,
  onNavigateLegal,
  onBackHome,
}: LegalPagesProps) {
  return (
    <section
      className="chalk-section legal-shell"
      aria-label="Legal documentation"
    >
      <div className="legal-nav-bar">
        <button
          type="button"
          className="btn-chalk-secondary"
          onClick={onBackHome}
        >
          &larr; Back to AXIOM Gate
        </button>

        <nav className="chalk-segmented" aria-label="Legal document navigation">
          {LEGAL_TABS.map((tab) => (
            <a
              key={tab.id}
              href={tab.path}
              aria-current={page === tab.id ? "page" : undefined}
              className="chalk-seg-option"
              style={{ textDecoration: "none" }}
              onClick={(e) => {
                if (
                  !e.metaKey &&
                  !e.ctrlKey &&
                  !e.shiftKey &&
                  !e.altKey &&
                  e.button === 0
                ) {
                  e.preventDefault();
                  onNavigateLegal(tab.id);
                }
              }}
            >
              {tab.label}
            </a>
          ))}
        </nav>
      </div>

      {page === "terms" && (
        <article className="legal-doc">
          <h1 className="section-heading section-heading--light">
            Terms of Service
          </h1>
          <p className="price-cadence mono">
            Effective Date: December 2026 · Publisher: Houssem Aguentil
            (Impius-Lab), Independent Auto-Entrepreneur, Algiers, Algeria
          </p>

          <h2 className="chalk-subheading">Publisher and scope</h2>
          <p>
            AXIOM Gate (&ldquo;Software&rdquo;) and{" "}
            <code>{SITE_ORIGIN}</code> are published and operated by{" "}
            <strong>Houssem Aguentil (Impius-Lab)</strong>, Independent
            Auto-Entrepreneur based in Algiers, Algeria (contact:{" "}
            <a href="mailto:2aghous94@gmail.com">2aghous94@gmail.com</a>). By
            downloading, installing, or purchasing a commercial license for
            AXIOM Gate, you agree to these Terms.
          </p>

          <h2 className="chalk-subheading">
            Open-Core licensing and MIT Forever Core Pledge
          </h2>
          <ul className="chalk-list">
            <li>
              <strong>Open-Source Core (Permanent, MIT OR Apache-2.0):</strong>{" "}
              The AXIOM Gate CLI, frozen <code>axiom-tcb</code> proof checker
              (1,764 code LoC), MCP server, Python and TypeScript SDKs, Local
              Gate Studio, HTML/JSON <code>audit export</code>, and the 4 Core
              tool packs are permanently licensed under{" "}
              <strong>MIT OR Apache-2.0</strong> at your option. The Core will
              never be relicensed to a restrictive source-available license.
            </li>
            <li>
              <strong>
                Individual Perpetual Pro Pack License (1 Developer, One-Time
                Sale):
              </strong>{" "}
              Source-available commercial Pro Packs (<code>pro_github</code>{" "}
              $49, <code>pro_csv</code> $49, <code>pro_quant</code> $79, or{" "}
              <code>pro_all</code> $129 one-time) grant one (1) named individual
              developer a perpetual, non-exclusive, non-transferable license to
              use the delivered v1.x Pro Pack software offline via a signed{" "}
              <code>GATE-PRO-V1</code> Ed25519 token. Each Individual
              Perpetual Pro Pack purchase is structured as a one-time end-user
              sale of a copyrighted software article under{" "}
              <strong>IRS TD 10022 / Treas. Reg. &sect; 1.861-18</strong>{" "}
              (perpetual copy for end-user execution; no resale, sublicensing,
              or public redistribution of commercial pack sources or binaries).
            </li>
            <li>
              <strong>Team / Org Annual License ($299/yr):</strong> Covers
              commercial use of all 3 Pro Packs for up to ten (10) developers
              within a single legal organization plus shared CI/CD runners.
              Issued as an annual offline-verifiable <code>team_org</code>{" "}
              Ed25519 token valid for 365 days per billing cycle.
            </li>
            <li>
              <strong>Enterprise Agreements:</strong> Custom Z3-verified{" "}
              <code>.axiom</code> tool packs, deployments exceeding 10 seats,
              invoicing, and bilateral MSAs are governed by separate written
              agreements (
              <a href="mailto:2aghous94@gmail.com">2aghous94@gmail.com</a>).
            </li>
          </ul>

          <h2 className="chalk-subheading">
            Checkout, tax fulfillment, and delivery
          </h2>
          <p>
            Commercial checkouts, payment processing, invoicing, and applicable
            sales tax or VAT handling are fulfilled via <strong>Whop</strong>.
            Upon completed payment, our Cloudflare Worker mints and delivers
            your signed offline Ed25519 license token automatically, and you may
            re-claim an active token anytime via{" "}
            <code>/api/license/claim</code>.
          </p>

          <h2 className="chalk-subheading">
            Security boundaries, disclaimer of warranty, and limitation of
            liability
          </h2>
          <p>
            AXIOM Gate enforces deterministic Wasm sandboxing, route-pinned host
            credential brokering, and sign-time Z3-verified contracts within the
            documented trust boundary (see{" "}
            <a
              href="https://github.com/Impius-Lab/axiom-gate/blob/main/SECURITY.md"
              target="_blank"
              rel="noopener noreferrer"
            >
              SECURITY.md
            </a>{" "}
            and Honest Non-Goals). THE SOFTWARE IS PROVIDED &ldquo;AS IS&rdquo;,
            WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
            MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE, OR
            NON-INFRINGEMENT.
          </p>
          <p>
            TO THE MAXIMUM EXTENT PERMITTED BY APPLICABLE LAW, IN NO EVENT SHALL
            HOUSSEM AGUENTIL (IMPIUS-LAB) BE LIABLE FOR ANY INDIRECT,
            INCIDENTAL, SPECIAL, CONSEQUENTIAL, OR TRADING/FINANCIAL LOSSES, AND
            AGGREGATE LIABILITY ARISING OUT OF OR RELATING TO THE SOFTWARE OR
            THESE TERMS SHALL NOT EXCEED THE TOTAL LICENSE FEES ACTUALLY PAID BY
            YOU IN THE TWELVE (12) MONTHS PRECEDING THE CLAIM (OR $0 FOR FREE
            OPEN-SOURCE CORE USERS).
          </p>
        </article>
      )}

      {page === "privacy" && (
        <article className="legal-doc">
          <h1 className="section-heading section-heading--light">
            Privacy Policy
          </h1>
          <p className="price-cadence mono">
            Effective Date: December 2026 · Zero Runtime Telemetry · Contact:
            2aghous94@gmail.com
          </p>

          <h2 className="chalk-subheading">
            Zero runtime telemetry across all software artifacts
          </h2>
          <p>
            The AXIOM Gate CLI, <code>wasmi</code> Wasm sandbox, frozen{" "}
            <code>axiom-tcb</code> proof checker, Python and TypeScript SDKs,
            Local Gate Studio, and offline <code>GATE-PRO-V1</code> license
            verification perform <strong>zero telemetry</strong>, zero analytics
            beacons, zero crash uploads, and zero phone-home license checks. All
            policy verification, tool execution, secret brokering, and audit
            ledger verification run 100% locally and air-gap-ready.
          </p>

          <h2 className="chalk-subheading">
            Cookie-less website analytics (zero consent popup)
          </h2>
          <p>
            <code>{SITE_ORIGIN}</code> uses strictly cookie-less{" "}
            <strong>Cloudflare Web Analytics</strong> to measure aggregate page
            views and performance. We set zero tracking cookies, store zero
            cross-site identifiers, run zero advertising pixels, and never sell
            or share visitor profiles.
          </p>

          <h2 className="chalk-subheading">
            Minimal license fulfillment storage (<code>LICENSE_KV</code>)
          </h2>
          <p>
            When you purchase a Pro or Team/Org license via Whop, our Cloudflare
            Worker webhook receives the checkout event and persists only the
            minimum cryptographic metadata required for offline key retrieval
            and revocation checks inside Cloudflare <code>LICENSE_KV</code>:
          </p>
          <ul className="chalk-list">
            <li>
              <code>holder_email_hash</code>: irreversible{" "}
              <code>blake3(email.trim().to_ascii_lowercase())</code> digest (no
              raw email address is stored in <code>LICENSE_KV</code>)
            </li>
            <li>
              <code>whop_membership_id</code>, <code>license_id</code>,{" "}
              <code>tier</code>, issuance/expiration timestamps, revocation
              state, and the signed <code>GATE-PRO-V1</code> token
            </li>
            <li>
              <strong>Zero Payment Card Storage:</strong> Raw payment card and
              billing credentials are handled exclusively by Whop and never
              touch our Cloudflare Workers or KV storage.
            </li>
          </ul>
          <p>
            Your raw email address is processed transiently in Worker memory
            solely to compute <code>blake3(email)</code> and, when configured,
            dispatch your single transactional license delivery email via
            Resend.
          </p>

          <h2 className="chalk-subheading">Sub-processors</h2>
          <ul className="chalk-list">
            <li>
              <strong>Cloudflare, Inc.:</strong> Website hosting, Workers API
              runtime, <code>LICENSE_KV</code> storage, and cookie-less Web
              Analytics.
            </li>
            <li>
              <strong>Whop, Inc.:</strong> Checkout, payment processing, managed
              tax/VAT fulfillment, and membership lifecycle webhooks.
            </li>
            <li>
              <strong>Resend, Inc.:</strong> Optional transactional email
              delivery of purchased offline Ed25519 license tokens.
            </li>
          </ul>

          <h2 className="chalk-subheading">
            Data subject rights (GDPR / CCPA) and deletion requests
          </h2>
          <p>
            You may request access to, correction of, or deletion of your
            license fulfillment record at any time by emailing{" "}
            <a href="mailto:2aghous94@gmail.com">2aghous94@gmail.com</a> with
            your Whop membership ID (<code>mem_...</code>), payment ID (
            <code>pay_...</code>), or checkout email. Note that deleting a
            fulfillment record disables future online re-claiming via{" "}
            <code>/api/license/claim</code>; keep a local backup of any active
            offline token you wish to retain.
          </p>
        </article>
      )}

      {page === "refunds" && (
        <article className="legal-doc">
          <h1 className="section-heading section-heading--light">
            Refund Policy
          </h1>
          <p className="price-cadence mono">
            Effective Date: December 2026 · 14-Day Technical-Failure Refund
            Guarantee
          </p>

          <h2 className="chalk-subheading">
            14-day technical-failure refund guarantee
          </h2>
          <p>
            We stand behind every commercial Pro Pack and Team/Org license with
            a straightforward{" "}
            <strong>14-day technical-failure refund guarantee</strong>. If your
            signed offline <code>GATE-PRO-V1</code> license token or any
            purchased Pro Pack fails its documented cryptographic verification (
            <code>axiom-gate pack verify-license</code>) or documented execution
            behavior on a supported{" "}
            <strong>
              Linux (x86_64), macOS (arm64/x86_64), or Windows (x86_64)
            </strong>{" "}
            environment, and we cannot resolve the defect promptly, we will
            issue a <strong>100% full refund</strong> directly through Whop.
          </p>
          <p>
            Please contact us directly before opening a bank chargeback or card
            dispute: we handle valid refund requests quickly and transparently.
          </p>

          <h2 className="chalk-subheading">
            Instant digital delivery notice (EU / UK buyers)
          </h2>
          <p>
            Because commercial Pro Packs and signed offline Ed25519 license
            tokens are non-tangible digital goods delivered immediately upon
            checkout completion, buyers in the EU and UK acknowledge that
            immediate digital delivery begins right after purchase. This
            acknowledgment never limits our 14-day technical-failure refund
            guarantee or your mandatory statutory rights regarding defective
            digital content.
          </p>

          <h2 className="chalk-subheading">How to request a refund</h2>
          <ul className="chalk-list">
            <li>
              Email{" "}
              <a href="mailto:2aghous94@gmail.com">2aghous94@gmail.com</a>{" "}
              within <strong>14 calendar days</strong> of purchase.
            </li>
            <li>
              Include your <strong>Whop payment ID</strong> (
              <code>pay_...</code>) or <strong>membership ID</strong> (
              <code>mem_...</code>), your operating system and{" "}
              <code>axiom-gate --version</code>, and the error output or
              diagnostic code observed.
            </li>
            <li>
              Once processed, Whop refunds the original payment method and the
              associated membership is deactivated and marked revoked in our
              online license verification index (and your commercial right to
              use the refunded Pro Pack terminates).
            </li>
          </ul>
        </article>
      )}
    </section>
  );
}
