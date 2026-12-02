import { useEffect, useState } from "react";
import { activateLicense } from "../lib/api";
import { formatTierLabel, formatTimestamp } from "../lib/format";
import type { LicenseStatusResponse } from "../types/studio";

interface LicensePanelProps {
  license: LicenseStatusResponse | null;
  loading: boolean;
  onRefreshAll: () => Promise<void>;
  onNotify: (tone: "seal" | "stamp" | "amber", title: string, detail?: string) => void;
  compact?: boolean;
}

export function LicensePanel({
  license,
  loading,
  onRefreshAll,
  onNotify,
  compact = false,
}: LicensePanelProps) {
  const [token, setToken] = useState("");
  const [showCustomPubkey, setShowCustomPubkey] = useState(false);
  const [pubkey, setPubkey] = useState("");
  const [submitting, setSubmitting] = useState(false);
  const [error, setError] = useState<string | null>(null);

  async function handleSubmit(e: React.FormEvent) {
    e.preventDefault();
    const cleaned = token.trim();
    if (!cleaned) {
      setError("Paste a signed GATE-PRO-V1... license token first.");
      return;
    }
    setSubmitting(true);
    setError(null);
    const res = await activateLicense(
      cleaned,
      showCustomPubkey ? pubkey : undefined,
    );
    setSubmitting(false);

    if (!res.ok) {
      setError(res.error);
      onNotify("stamp", "License activation rejected", res.error);
      return;
    }

    setToken("");
    onNotify(
      "seal",
      "Offline Pro license activated",
      `Tier unlocked: ${formatTierLabel(res.data.tier)}`,
    );
    await onRefreshAll();
  }

  return (
    <div className={compact ? "license-inline-card" : ""}>
      <div
        style={{
          display: "flex",
          flexWrap: "wrap",
          alignItems: "center",
          justifyContent: "space-between",
          gap: "0.55rem 1rem",
          marginBottom: "0.85rem",
        }}
      >
        <div>
          <h3 className="panel-heading" style={{ margin: 0 }}>
            Offline Ed25519 Pro License
          </h3>
          <p className="muted-note" style={{ marginTop: "0.18rem" }}>
            Free Core tools run with zero license. Pro packs (Quant Risk Guard,
            GitHub DevOps Guard, CSV PII Reader) verify offline with zero phone-home.
          </p>
        </div>

        <span
          className={`stamp ${
            license?.licensed ? "stamp--seal" : "stamp--amber"
          }`}
        >
          {loading
            ? "CHECKING"
            : license?.licensed
              ? `ACTIVE: ${formatTierLabel(license.tier)}`
              : "CORE FREE"}
        </span>
      </div>

      {license && (
        <table className="kv-table" style={{ marginBottom: "0.9rem" }}>
          <tbody>
            <tr>
              <th>Current Tier</th>
              <td>{formatTierLabel(license.tier)}</td>
            </tr>
            <tr>
              <th>License ID</th>
              <td>{license.license_id || "None installed"}</td>
            </tr>
            <tr>
              <th>Expiry</th>
              <td>
                {license.licensed
                  ? license.expires_at_ms
                    ? formatTimestamp(license.expires_at_ms)
                    : "Perpetual / Lifetime"
                  : "Not applicable"}
              </td>
            </tr>
            {license.error && (
              <tr>
                <th>Status Note</th>
                <td style={{ color: "#B83227" }}>{license.error}</td>
              </tr>
            )}
          </tbody>
        </table>
      )}

      <form onSubmit={handleSubmit}>
        <div className="field-group" style={{ marginBottom: "0.65rem" }}>
          <label className="field-label" htmlFor="license-token-input">
            Offline License Token (GATE-PRO-V1...)
          </label>
          <textarea
            id="license-token-input"
            className="textarea"
            rows={2}
            placeholder="GATE-PRO-V1.<base64url_jcs_payload>.<base64url_ed25519_sig>"
            value={token}
            onChange={(e) => setToken(e.target.value)}
            disabled={submitting}
          />
        </div>

        <div style={{ marginBottom: "0.7rem" }}>
          <label className="checkbox-row">
            <input
              type="checkbox"
              checked={showCustomPubkey}
              onChange={(e) => setShowCustomPubkey(e.target.checked)}
            />
            <span>Specify custom enterprise Ed25519 verifying key (optional)</span>
          </label>
        </div>

        {showCustomPubkey && (
          <div className="field-group" style={{ marginBottom: "0.7rem" }}>
            <label className="field-label" htmlFor="license-pubkey-input">
              Verifying Public Key (ed25519:&lt;hex&gt;)
            </label>
            <input
              id="license-pubkey-input"
              type="text"
              className="input"
              placeholder="ed25519:..."
              value={pubkey}
              onChange={(e) => setPubkey(e.target.value)}
              disabled={submitting}
            />
          </div>
        )}

        {error && (
          <div
            className="slip-error-callout"
            role="alert"
            style={{ marginBottom: "0.75rem" }}
          >
            {error}
          </div>
        )}

        <div style={{ display: "flex", justifyContent: "flex-end", gap: "0.5rem" }}>
          <button
            type="submit"
            className="btn btn--seal"
            disabled={submitting}
          >
            {submitting ? "Verifying Signature..." : "Activate Offline License"}
          </button>
        </div>
      </form>
    </div>
  );
}

interface LicenseModalProps {
  open: boolean;
  onClose: () => void;
  license: LicenseStatusResponse | null;
  loading: boolean;
  onRefreshAll: () => Promise<void>;
  onNotify: (tone: "seal" | "stamp" | "amber", title: string, detail?: string) => void;
}

export function LicenseModal({
  open,
  onClose,
  license,
  loading,
  onRefreshAll,
  onNotify,
}: LicenseModalProps) {
  useEffect(() => {
    if (!open) return;
    function handleKeyDown(e: KeyboardEvent) {
      if (e.key === "Escape") onClose();
    }
    window.addEventListener("keydown", handleKeyDown);
    return () => window.removeEventListener("keydown", handleKeyDown);
  }, [open, onClose]);

  if (!open) return null;

  return (
    <div
      className="modal-scrim"
      role="dialog"
      aria-modal="true"
      aria-labelledby="license-modal-title"
      onClick={(e) => {
        if (e.target === e.currentTarget) onClose();
      }}
    >
      <div className="modal-sheet">
        <div className="modal-header">
          <h2 id="license-modal-title" className="modal-title">
            Pro Pack Licensing
          </h2>
          <button
            type="button"
            className="btn btn--ghost btn--sm"
            onClick={onClose}
            aria-label="Close Pro License dialog"
          >
            Close
          </button>
        </div>
        <div className="modal-body">
          <LicensePanel
            license={license}
            loading={loading}
            onRefreshAll={onRefreshAll}
            onNotify={onNotify}
          />
        </div>
      </div>
    </div>
  );
}
