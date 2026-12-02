import { Fragment, useMemo, useState } from "react";
import { downloadAuditExport, verifyAuditLedger } from "../lib/api";
import { copyToClipboard, formatTimestamp, truncateHash } from "../lib/format";
import { parseLockNumber } from "../lib/locks";
import type { AuditReceipt, AuditVerifyResponse } from "../types/studio";

interface AuditLedgerViewProps {
  entries: AuditReceipt[];
  ledgerPath: string;
  loading: boolean;
  error: string | null;
  onRefresh: () => Promise<void>;
  onNotify: (tone: "seal" | "stamp" | "amber", title: string, detail?: string) => void;
}

type VerdictFilter = "all" | "ALLOWED" | "BLOCKED";

export function AuditLedgerView({
  entries,
  ledgerPath,
  loading,
  error,
  onRefresh,
  onNotify,
}: AuditLedgerViewProps) {
  const [verdictFilter, setVerdictFilter] = useState<VerdictFilter>("all");
  const [query, setQuery] = useState<string>("");
  const [verifying, setVerifying] = useState<boolean>(false);
  const [verifyResult, setVerifyResult] = useState<AuditVerifyResponse | null>(null);
  const [verifyError, setVerifyError] = useState<string | null>(null);
  const [exportingFormat, setExportingFormat] = useState<"html" | "json" | null>(
    null,
  );
  const [expandedSeq, setExpandedSeq] = useState<number | null>(null);

  const filteredEntries = useMemo(() => {
    const q = query.trim().toLowerCase();
    return [...entries]
      .sort((a, b) => b.seq - a.seq)
      .filter((entry) => {
        const verdict = entry.verdict.toUpperCase();
        if (verdictFilter !== "all" && verdict !== verdictFilter) return false;
        if (!q) return true;
        return (
          entry.tool_name.toLowerCase().includes(q) ||
          (entry.diagnostic_code ?? "").toLowerCase().includes(q) ||
          entry.receipt_hash.toLowerCase().includes(q) ||
          String(entry.seq).includes(q)
        );
      });
  }, [entries, verdictFilter, query]);

  async function handleVerifyChain() {
    setVerifying(true);
    setVerifyError(null);
    const res = await verifyAuditLedger();
    setVerifying(false);

    if (!res.ok) {
      setVerifyResult(null);
      setVerifyError(res.error);
      onNotify("stamp", "Chain verification request failed", res.error);
      return;
    }

    setVerifyResult(res.data);
    if (res.data.valid) {
      onNotify(
        "seal",
        "CHAIN INTACT",
        `${res.data.verified_entries}/${res.data.total_entries} receipts verified.`,
      );
    } else {
      onNotify(
        "stamp",
        "TAMPER DETECTED",
        res.data.first_error || "Hash chain or Ed25519 signature mismatch.",
      );
    }
  }

  async function handleExport(
    e: React.MouseEvent<HTMLAnchorElement>,
    format: "html" | "json",
  ) {
    e.preventDefault();
    setExportingFormat(format);
    const res = await downloadAuditExport(format);
    setExportingFormat(null);

    if (!res.ok) {
      onNotify("stamp", `Export ${format.toUpperCase()} failed`, res.error);
      return;
    }
    onNotify("seal", `Exported ${format.toUpperCase()} compliance report`, res.data.filename);
  }

  async function handleCopyHash(hash: string) {
    if (!hash) return;
    const ok = await copyToClipboard(hash);
    if (ok) {
      onNotify("seal", "Receipt hash copied", truncateHash(hash));
    }
  }

  return (
    <section aria-labelledby="audit-heading">
      <div className="view-header">
        <div>
          <h2 id="audit-heading" className="view-heading">
            Tamper-Evident Audit Ledger
          </h2>
          <p className="view-subtitle">
            Append-only BLAKE3 hash-chained, Ed25519-signed receipts persisted at{" "}
            <code>{ledgerPath || "audit_ledger.jsonl"}</code>. Verify full chain
            integrity or export signed compliance reports.
          </p>
        </div>

        <div className="view-actions">
          <button
            type="button"
            className="btn btn--seal"
            onClick={() => void handleVerifyChain()}
            disabled={verifying}
          >
            {verifying
              ? "Verifying Signatures..."
              : "Verify Hash Chain & Ed25519 Signatures"}
          </button>

          <a
            href="/api/audit/export?format=html"
            download="axiom-gate-compliance-report.html"
            className="btn btn--secondary"
            onClick={(e) => void handleExport(e, "html")}
          >
            {exportingFormat === "html" ? "Exporting..." : "Export HTML Report"}
          </a>

          <a
            href="/api/audit/export?format=json"
            download="axiom-gate-audit-bundle.json"
            className="btn btn--secondary"
            onClick={(e) => void handleExport(e, "json")}
          >
            {exportingFormat === "json" ? "Exporting..." : "Export JSON Bundle"}
          </a>

          <button
            type="button"
            className="btn btn--ghost"
            onClick={() => void onRefresh()}
            disabled={loading}
          >
            {loading ? "Refreshing..." : "Refresh"}
          </button>
        </div>
      </div>

      {verifyError && (
        <div
          className="slip-error-callout"
          role="alert"
          style={{ marginBottom: "1rem" }}
        >
          {verifyError}
        </div>
      )}

      {verifyResult && (
        <div
          className={`verify-banner ${
            verifyResult.valid
              ? "verify-banner--intact"
              : "verify-banner--tampered"
          }`}
          role="status"
          aria-live="polite"
        >
          <div>
            <div style={{ display: "flex", alignItems: "center", gap: "0.5rem" }}>
              <span
                className={`stamp ${
                  verifyResult.valid ? "stamp--seal" : "stamp--red"
                }`}
              >
                {verifyResult.valid ? "CHAIN INTACT" : "TAMPER DETECTED"}
              </span>
              <strong className="tabular">
                {verifyResult.verified_entries} / {verifyResult.total_entries}{" "}
                receipts cryptographically verified
              </strong>
            </div>

            {verifyResult.first_error && (
              <p
                className="mono"
                style={{ margin: "0.35rem 0 0", color: "#B83227", fontSize: "0.8rem" }}
              >
                First error: {verifyResult.first_error}
              </p>
            )}
          </div>

          {verifyResult.head_hash && (
            <button
              type="button"
              className="btn btn--secondary btn--sm mono"
              onClick={() => void handleCopyHash(verifyResult.head_hash ?? "")}
              title={verifyResult.head_hash}
            >
              Head: {truncateHash(verifyResult.head_hash, 14, 8)}
            </button>
          )}
        </div>
      )}

      <div className="filter-bar">
        <div className="segmented-tray" role="group" aria-label="Filter receipts by verdict">
          <button
            type="button"
            className="segmented-btn"
            aria-pressed={verdictFilter === "all"}
            onClick={() => setVerdictFilter("all")}
          >
            All ({entries.length})
          </button>
          <button
            type="button"
            className="segmented-btn"
            aria-pressed={verdictFilter === "ALLOWED"}
            onClick={() => setVerdictFilter("ALLOWED")}
          >
            Allowed (
            {entries.filter((e) => e.verdict.toUpperCase() === "ALLOWED").length})
          </button>
          <button
            type="button"
            className="segmented-btn"
            aria-pressed={verdictFilter === "BLOCKED"}
            onClick={() => setVerdictFilter("BLOCKED")}
          >
            Blocked (
            {entries.filter((e) => e.verdict.toUpperCase() === "BLOCKED").length})
          </button>
        </div>

        <div style={{ minWidth: "240px", flex: "0 1 320px" }}>
          <input
            type="search"
            className="input"
            placeholder="Search tool, diagnostic code, or hash..."
            aria-label="Search audit receipts"
            value={query}
            onChange={(e) => setQuery(e.target.value)}
          />
        </div>
      </div>

      {error && (
        <div
          className="slip-error-callout"
          role="alert"
          style={{ marginBottom: "1rem" }}
        >
          Unable to load audit entries: {error}
        </div>
      )}

      {loading && entries.length === 0 ? (
        <div className="empty-state">
          Loading audit ledger from <code>GET /api/audit/entries</code>...
        </div>
      ) : filteredEntries.length === 0 ? (
        <div className="empty-state">
          {entries.length === 0
            ? "No audit receipts recorded yet. Run a tool call or launch an Attack Arena probe to append signed receipts."
            : "No receipts match the active search filter."}
        </div>
      ) : (
        <div className="ledger-table-wrap">
          <table className="ledger-table tabular">
            <thead>
              <tr>
                <th>Seq</th>
                <th>Timestamp</th>
                <th>Tool</th>
                <th>Verdict</th>
                <th>Failed Lock</th>
                <th>Diagnostic</th>
                <th>TCB (us)</th>
                <th>Exec (ms)</th>
                <th>Receipt Hash</th>
                <th>JSON</th>
              </tr>
            </thead>
            <tbody>
              {filteredEntries.map((entry) => {
                const isBlocked = entry.verdict.toUpperCase() === "BLOCKED";
                const isAllowed = entry.verdict.toUpperCase() === "ALLOWED";
                const lockNum = parseLockNumber(entry.failed_lock);
                const isExpanded = expandedSeq === entry.seq;

                return (
                  <Fragment key={`${entry.seq}-${entry.receipt_hash}`}>
                    <tr>
                      <td className="mono">#{entry.seq}</td>
                      <td className="mono" style={{ whiteSpace: "nowrap" }}>
                        {formatTimestamp(entry.timestamp_ms, entry.timestamp)}
                      </td>
                      <td className="mono">{entry.tool_name}</td>
                      <td>
                        <span
                          className={`stamp ${
                            isBlocked
                              ? "stamp--red"
                              : isAllowed
                                ? "stamp--seal"
                                : "stamp--amber"
                          }`}
                        >
                          {entry.verdict}
                        </span>
                      </td>
                      <td className="mono">
                        {lockNum !== null
                          ? `Lock ${lockNum}`
                          : entry.failed_lock
                            ? String(entry.failed_lock)
                            : "-"}
                      </td>
                      <td className="mono">{entry.diagnostic_code || "-"}</td>
                      <td className="mono">
                        {typeof entry.tcb_verify_us === "number"
                          ? `${entry.tcb_verify_us}`
                          : "-"}
                      </td>
                      <td className="mono">
                        {typeof entry.exec_ms === "number"
                          ? entry.exec_ms.toFixed(2)
                          : "-"}
                      </td>
                      <td>
                        <button
                          type="button"
                          className="btn btn--ghost btn--sm mono"
                          title={entry.receipt_hash}
                          onClick={() => void handleCopyHash(entry.receipt_hash)}
                        >
                          {truncateHash(entry.receipt_hash, 12, 6)}
                        </button>
                      </td>
                      <td>
                        <button
                          type="button"
                          className="btn btn--secondary btn--sm"
                          onClick={() =>
                            setExpandedSeq(isExpanded ? null : entry.seq)
                          }
                        >
                          {isExpanded ? "Hide" : "Inspect"}
                        </button>
                      </td>
                    </tr>

                    {isExpanded && (
                      <tr className="receipt-detail-row">
                        <td colSpan={10}>
                          <pre className="code-ledger code-ledger--wrap">
                            <code>{JSON.stringify(entry, null, 2)}</code>
                          </pre>
                        </td>
                      </tr>
                    )}
                  </Fragment>
                );
              })}
            </tbody>
          </table>
        </div>
      )}
    </section>
  );
}
