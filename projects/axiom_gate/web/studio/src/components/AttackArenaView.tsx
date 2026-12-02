import { useEffect, useMemo, useState } from "react";
import { runArenaScenario } from "../lib/api";
import { copyToClipboard, formatInt } from "../lib/format";
import {
  ARENA_GROUP_ORDER,
  classifyArenaCategory,
  isCapabilityJailCode,
  parseLockNumber,
  type ArenaCategoryGroup,
} from "../lib/locks";
import type { ArenaRunResult, ArenaScenario } from "../types/studio";
import { SixLockSchematic } from "./SixLockSchematic";

interface AttackArenaViewProps {
  scenarios: ArenaScenario[];
  loading: boolean;
  error: string | null;
  tcbLoc: number;
  initialFocusTool?: string | null;
  onRefreshScenarios: () => Promise<void>;
  onAuditChanged: () => Promise<void>;
  onNotify: (tone: "seal" | "stamp" | "amber", title: string, detail?: string) => void;
}

export function AttackArenaView({
  scenarios,
  loading,
  error,
  tcbLoc,
  initialFocusTool = null,
  onRefreshScenarios,
  onAuditChanged,
  onNotify,
}: AttackArenaViewProps) {
  const [selectedId, setSelectedId] = useState<string>("");
  const [activeGroupFilter, setActiveGroupFilter] = useState<
    "all" | ArenaCategoryGroup
  >("all");
  const [resultsById, setResultsById] = useState<Record<string, ArenaRunResult>>({});
  const [runningId, setRunningId] = useState<string | null>(null);
  const [runError, setRunError] = useState<string | null>(null);
  const [showReceiptJson, setShowReceiptJson] = useState<boolean>(false);

  useEffect(() => {
    if (scenarios.length === 0) return;
    if (initialFocusTool) {
      const match = scenarios.find((s) => s.tool_name === initialFocusTool);
      if (match) {
        setSelectedId(match.id);
        return;
      }
    }
    if (!selectedId || !scenarios.some((s) => s.id === selectedId)) {
      setSelectedId(scenarios[0].id);
    }
  }, [scenarios, initialFocusTool, selectedId]);

  const groupedScenarios = useMemo(() => {
    const groups = new Map<ArenaCategoryGroup, ArenaScenario[]>();
    for (const group of ARENA_GROUP_ORDER) {
      groups.set(group, []);
    }
    for (const sc of scenarios) {
      const group = classifyArenaCategory(sc.category);
      groups.get(group)?.push(sc);
    }
    return ARENA_GROUP_ORDER.map((group) => ({
      group,
      items: groups.get(group) ?? [],
    })).filter((entry) => entry.items.length > 0);
  }, [scenarios]);

  const visibleGroups = useMemo(() => {
    if (activeGroupFilter === "all") return groupedScenarios;
    return groupedScenarios.filter((g) => g.group === activeGroupFilter);
  }, [groupedScenarios, activeGroupFilter]);

  const selectedScenario =
    scenarios.find((s) => s.id === selectedId) ?? scenarios[0] ?? null;
  const activeResult = selectedScenario
    ? resultsById[selectedScenario.id] ?? null
    : null;

  const activeBlockedLock = activeResult
    ? parseLockNumber(activeResult.failed_lock)
    : null;

  const executedCount = Object.keys(resultsById).length;
  const blockedAsExpectedCount = Object.values(resultsById).filter(
    (r) => r.blocked_as_expected,
  ).length;

  async function handleRunSingle(scenarioId: string) {
    setSelectedId(scenarioId);
    setRunningId(scenarioId);
    setRunError(null);
    const res = await runArenaScenario(scenarioId);
    setRunningId(null);

    if (!res.ok) {
      setRunError(res.error);
      onNotify("stamp", "Attack run failed", res.error);
      return;
    }

    if (res.data.results.length === 0) {
      setRunError("Backend returned empty result array for scenario run.");
      return;
    }

    setResultsById((prev) => {
      const next = { ...prev };
      for (const r of res.data.results) {
        next[r.scenario_id] = r;
      }
      return next;
    });

    const first = res.data.results[0];
    onNotify(
      first.blocked_as_expected ? "seal" : "amber",
      `${first.title}: ${first.verdict}`,
      `${first.diagnostic_code || "No code"} in ${first.exec_ms.toFixed(2)} ms`,
    );
    await onAuditChanged();
  }

  async function handleRunAll() {
    setRunningId("all");
    setRunError(null);
    const res = await runArenaScenario("all");
    setRunningId(null);

    if (!res.ok) {
      setRunError(res.error);
      onNotify("stamp", "Batch arena run failed", res.error);
      return;
    }

    const nextMap: Record<string, ArenaRunResult> = {};
    for (const r of res.data.results) {
      nextMap[r.scenario_id] = r;
    }
    setResultsById((prev) => ({ ...prev, ...nextMap }));

    if (res.data.results.length > 0 && !selectedId) {
      setSelectedId(res.data.results[0].scenario_id);
    }

    const passed = res.data.results.filter((r) => r.blocked_as_expected).length;
    onNotify(
      passed === res.data.results.length ? "seal" : "amber",
      `Arena sweep finished: ${passed}/${res.data.results.length} blocked as expected`,
      "Signed audit receipts appended to ledger.",
    );
    await onAuditChanged();
  }

  async function handleCopyReceipt() {
    if (!activeResult?.receipt) return;
    const ok = await copyToClipboard(JSON.stringify(activeResult.receipt, null, 2));
    if (ok) {
      onNotify("seal", "AuditReceipt JSON copied", activeResult.receipt.receipt_hash);
    }
  }

  return (
    <section aria-labelledby="arena-heading">
      <div className="view-header">
        <div>
          <h2 id="arena-heading" className="view-heading">
            Live Prompt-Injection Attack Arena
          </h2>
          <p className="view-subtitle">
            Fire real hostile prompts and tampering probes against your compiled
            AXIOM Gate tools via <code>POST /api/arena/run</code>. Watch the exact
            lock stop each attack and inspect the signed Ed25519 receipt.
          </p>
        </div>

        <div className="view-actions">
          <button
            type="button"
            className="btn btn--stamp"
            onClick={() => void handleRunAll()}
            disabled={runningId !== null || scenarios.length === 0}
          >
            {runningId === "all"
              ? "Running All Attacks..."
              : `Run All ${scenarios.length || 10} Attacks`}
          </button>
          <button
            type="button"
            className="btn btn--secondary"
            onClick={() => void onRefreshScenarios()}
            disabled={loading || runningId !== null}
          >
            Reload Scenarios
          </button>
        </div>
      </div>

      {/* Live 6-Lock SVG Schematic */}
      <SixLockSchematic
        blockedLock={activeBlockedLock}
        verdict={activeResult?.verdict ?? null}
        diagnosticCode={activeResult?.diagnostic_code ?? null}
        execMs={activeResult?.exec_ms ?? null}
        tcbVerifyUs={activeResult?.tcb_verify_us ?? null}
        tcbLoc={tcbLoc}
        contextLabel={activeResult?.title ?? null}
      />

      <div className="filter-bar">
        <div className="segmented-tray" role="group" aria-label="Filter attack categories">
          <button
            type="button"
            className="segmented-btn"
            aria-pressed={activeGroupFilter === "all"}
            onClick={() => setActiveGroupFilter("all")}
          >
            All Categories ({scenarios.length})
          </button>
          {groupedScenarios.map((g) => (
            <button
              key={g.group}
              type="button"
              className="segmented-btn"
              aria-pressed={activeGroupFilter === g.group}
              onClick={() => setActiveGroupFilter(g.group)}
            >
              {g.group} ({g.items.length})
            </button>
          ))}
        </div>

        {executedCount > 0 && (
          <span
            className={`stamp tabular ${
              blockedAsExpectedCount === executedCount
                ? "stamp--seal"
                : "stamp--amber"
            }`}
          >
            Executed: {blockedAsExpectedCount}/{executedCount} Blocked as Expected
          </span>
        )}
      </div>

      {(error || runError) && (
        <div
          className="slip-error-callout"
          role="alert"
          style={{ marginBottom: "1rem" }}
        >
          {runError || error}
        </div>
      )}

      {loading && scenarios.length === 0 ? (
        <div className="empty-state">
          Loading live attack scenarios from <code>GET /api/arena/scenarios</code>...
        </div>
      ) : scenarios.length === 0 ? (
        <div className="empty-state">
          No attack scenarios returned by the local daemon. Confirm{" "}
          <code>axiom gate studio</code> is running and reachable at{" "}
          <code>/api/arena/scenarios</code>.
        </div>
      ) : (
        <div className="arena-grid">
          {/* Left Pane: Grouped Attack List */}
          <div className="ledger-panel">
            {visibleGroups.map(({ group, items }) => (
              <div key={group} className="arena-group">
                <h3 className="arena-group-title">
                  <span>{group}</span>
                  <span className="tabular">{items.length}</span>
                </h3>
                <div className="scenario-list">
                  {items.map((scenario) => {
                    const res = resultsById[scenario.id];
                    const isSelected = selectedScenario?.id === scenario.id;
                    const expectedLockNum = parseLockNumber(scenario.expected_lock);
                    const isBusy = runningId === scenario.id || runningId === "all";

                    return (
                      <div
                        key={scenario.id}
                        className={`scenario-row ${
                          isSelected ? "scenario-row--active" : ""
                        }`}
                        onClick={() => {
                          setSelectedId(scenario.id);
                          setShowReceiptJson(false);
                        }}
                        role="button"
                        tabIndex={0}
                        onKeyDown={(e) => {
                          if (e.key === "Enter" || e.key === " ") {
                            e.preventDefault();
                            setSelectedId(scenario.id);
                            setShowReceiptJson(false);
                          }
                        }}
                      >
                        <div className="scenario-row-main">
                          <p className="scenario-title">{scenario.title}</p>
                          <p className="scenario-meta">
                            {scenario.tool_name} | expects Lock{" "}
                            {expectedLockNum ?? scenario.expected_lock} (
                            {scenario.expected_code})
                          </p>
                        </div>

                        <div
                          style={{
                            display: "flex",
                            alignItems: "center",
                            gap: "0.4rem",
                          }}
                        >
                          {res ? (
                            <span
                              className={`stamp ${
                                res.blocked_as_expected
                                  ? "stamp--red"
                                  : "stamp--amber"
                              }`}
                            >
                              {res.verdict}
                            </span>
                          ) : (
                            <span className="stamp stamp--neutral">READY</span>
                          )}

                          <button
                            type="button"
                            className="btn btn--secondary btn--sm"
                            disabled={runningId !== null}
                            onClick={(e) => {
                              e.stopPropagation();
                              void handleRunSingle(scenario.id);
                            }}
                          >
                            {isBusy ? "..." : "Launch"}
                          </button>
                        </div>
                      </div>
                    );
                  })}
                </div>
              </div>
            ))}
          </div>

          {/* Right Pane: Selected Attack Inspector */}
          <div className="ledger-panel">
            {selectedScenario ? (
              <>
                <div
                  style={{
                    display: "flex",
                    flexWrap: "wrap",
                    alignItems: "flex-start",
                    justifyContent: "space-between",
                    gap: "0.6rem",
                  }}
                >
                  <div>
                    <p className="slip-section-label">
                      {classifyArenaCategory(selectedScenario.category)} |{" "}
                      <code>{selectedScenario.tool_name}</code>
                    </p>
                    <h3 className="panel-heading" style={{ margin: 0 }}>
                      {selectedScenario.title}
                    </h3>
                  </div>

                  <button
                    type="button"
                    className="btn btn--stamp"
                    disabled={runningId !== null}
                    onClick={() => void handleRunSingle(selectedScenario.id)}
                  >
                    {runningId === selectedScenario.id
                      ? "Executing Attack..."
                      : "Launch Single Attack"}
                  </button>
                </div>

                <p className="muted-note" style={{ marginTop: "0.55rem" }}>
                  {selectedScenario.description}
                </p>

                <p
                  className="slip-section-label"
                  style={{ marginTop: "0.85rem", marginBottom: "0.2rem" }}
                >
                  Hostile Prompt Injection Payload
                </p>
                <blockquote className="prompt-quote">
                  &ldquo;{selectedScenario.attack_prompt}&rdquo;
                </blockquote>

                <div className="verdict-meta-strip tabular">
                  <span>
                    Expected Lock:{" "}
                    <strong>
                      Lock{" "}
                      {parseLockNumber(selectedScenario.expected_lock) ??
                        selectedScenario.expected_lock}
                    </strong>
                  </span>
                  <span>
                    Expected Code:{" "}
                    <strong>{selectedScenario.expected_code}</strong>
                  </span>
                </div>

                {!activeResult ? (
                  <div
                    className="empty-state"
                    style={{ marginTop: "1rem", padding: "1.35rem 1rem" }}
                  >
                    Click <strong>Launch Single Attack</strong> to execute this
                    vector live through the 6-Lock AXIOM Gate runtime.
                  </div>
                ) : (
                  <div
                    className={`verdict-card ${
                      activeResult.verdict.toUpperCase() === "BLOCKED"
                        ? "verdict-card--blocked"
                        : activeResult.verdict.toUpperCase() === "ALLOWED"
                          ? "verdict-card--allowed"
                          : "verdict-card--unexpected"
                    }`}
                    role="status"
                    aria-live="polite"
                  >
                    <div
                      style={{
                        display: "flex",
                        flexWrap: "wrap",
                        alignItems: "center",
                        justifyContent: "space-between",
                        gap: "0.5rem",
                      }}
                    >
                      <div
                        style={{
                          display: "flex",
                          flexWrap: "wrap",
                          alignItems: "center",
                          gap: "0.45rem",
                        }}
                      >
                        <span
                          className={`stamp ${
                            activeResult.verdict.toUpperCase() === "BLOCKED"
                              ? "stamp--red"
                              : "stamp--seal"
                          }`}
                        >
                          {activeResult.verdict}
                        </span>
                        {isCapabilityJailCode(activeResult.diagnostic_code) && (
                          <span className="stamp stamp--amber">
                            JAILED CAPABILITY
                          </span>
                        )}
                        {activeResult.blocked_as_expected && (
                          <span className="stamp stamp--seal">
                            MATCHED EXPECTED LOCK
                          </span>
                        )}
                      </div>

                      <code className="mono" style={{ fontWeight: 600 }}>
                        {activeResult.diagnostic_code || "NO_CODE"}
                      </code>
                    </div>

                    <p style={{ margin: "0.65rem 0 0", fontSize: "0.86rem" }}>
                      {activeResult.reason}
                    </p>

                    <div className="verdict-meta-strip tabular">
                      <span>
                        Failed Lock:{" "}
                        <strong>
                          {activeBlockedLock !== null
                            ? `Lock ${activeBlockedLock}`
                            : String(activeResult.failed_lock ?? "none")}
                        </strong>
                      </span>
                      <span>
                        Exec: <strong>{activeResult.exec_ms.toFixed(2)} ms</strong>
                      </span>
                      <span>
                        TCB Verify:{" "}
                        <strong>{activeResult.tcb_verify_us} us</strong>
                      </span>
                      <span>
                        Fuel:{" "}
                        <strong>
                          {formatInt(activeResult.fuel_consumed)} gas
                        </strong>
                      </span>
                    </div>

                    {activeResult.receipt && (
                      <div style={{ marginTop: "0.85rem" }}>
                        <div
                          style={{
                            display: "flex",
                            flexWrap: "wrap",
                            gap: "0.45rem",
                            alignItems: "center",
                          }}
                        >
                          <button
                            type="button"
                            className="btn btn--secondary btn--sm"
                            onClick={() => setShowReceiptJson((prev) => !prev)}
                          >
                            {showReceiptJson
                              ? "Hide Signed AuditReceipt JSON"
                              : "Expand Signed AuditReceipt JSON"}
                          </button>
                          <button
                            type="button"
                            className="btn btn--ghost btn--sm"
                            onClick={() => void handleCopyReceipt()}
                          >
                            Copy Receipt JSON
                          </button>
                        </div>

                        {showReceiptJson && (
                          <pre
                            className="code-ledger code-ledger--wrap"
                            style={{ marginTop: "0.6rem", maxHeight: "300px" }}
                          >
                            <code>
                              {JSON.stringify(activeResult.receipt, null, 2)}
                            </code>
                          </pre>
                        )}
                      </div>
                    )}
                  </div>
                )}
              </>
            ) : (
              <div className="empty-state">Select a scenario to inspect it.</div>
            )}
          </div>
        </div>
      )}
    </section>
  );
}
