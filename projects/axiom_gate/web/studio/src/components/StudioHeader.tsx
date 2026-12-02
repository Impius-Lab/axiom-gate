import type {
  HealthResponse,
  LicenseStatusResponse,
  StudioTabId,
} from "../types/studio";
import { formatInt, formatTierLabel } from "../lib/format";

interface StudioHeaderProps {
  activeTab: StudioTabId;
  onSelectTab: (tab: StudioTabId) => void;
  health: HealthResponse | null;
  healthStatus: "checking" | "online" | "offline";
  policyDir: string;
  toolCount: number;
  scenarioCount: number;
  auditCount: number;
  license: LicenseStatusResponse | null;
  onOpenMcpModal: () => void;
  onOpenLicenseModal: () => void;
}

const TABS: Array<{ id: StudioTabId; label: string }> = [
  { id: "vault", label: "Tool Vault" },
  { id: "composer", label: "Policy Composer" },
  { id: "arena", label: "Attack Arena" },
  { id: "audit", label: "Audit Ledger" },
];

export function StudioHeader({
  activeTab,
  onSelectTab,
  health,
  healthStatus,
  policyDir,
  toolCount,
  scenarioCount,
  auditCount,
  license,
  onOpenMcpModal,
  onOpenLicenseModal,
}: StudioHeaderProps) {
  function badgeCount(id: StudioTabId): number | null {
    if (id === "vault") return toolCount;
    if (id === "arena") return scenarioCount;
    if (id === "audit") return auditCount;
    return null;
  }

  return (
    <>
      <header className="studio-topbar">
        <div className="studio-topbar-inner">
          <div className="studio-brand">
            <span className="studio-seal-mark" aria-hidden="true">
              <svg width="18" height="18" viewBox="0 0 18 18" fill="none">
                <rect
                  x="2"
                  y="7"
                  width="14"
                  height="9"
                  rx="1"
                  stroke="#17191A"
                  strokeWidth="1.6"
                />
                <path
                  d="M5.5 7V4.8a3.5 3.5 0 0 1 7 0V7"
                  stroke="#14634A"
                  strokeWidth="1.6"
                />
                <circle cx="9" cy="11.5" r="1.4" fill="#17191A" />
              </svg>
            </span>
            <div>
              <h1 className="studio-wordmark">AXIOM Gate</h1>
            </div>
            <span className="studio-edition">Local Studio</span>
          </div>

          <nav
            className="studio-nav"
            role="tablist"
            aria-label="AXIOM Gate Studio views"
          >
            {TABS.map((tab) => {
              const count = badgeCount(tab.id);
              return (
                <button
                  key={tab.id}
                  type="button"
                  role="tab"
                  id={`tab-${tab.id}`}
                  aria-selected={activeTab === tab.id}
                  className="studio-tab"
                  onClick={() => onSelectTab(tab.id)}
                >
                  <span>{tab.label}</span>
                  {count !== null && (
                    <span className="tab-count tabular">{count}</span>
                  )}
                </button>
              );
            })}
          </nav>

          <div className="studio-header-actions">
            <button
              type="button"
              className="btn btn--secondary btn--sm"
              onClick={onOpenMcpModal}
            >
              MCP Setup
            </button>
            <button
              type="button"
              className="btn btn--secondary btn--sm"
              onClick={onOpenLicenseModal}
            >
              <span>License:</span>
              <span
                className="mono"
                style={{
                  color: license?.licensed ? "#14634A" : "#B46912",
                }}
              >
                {license?.licensed
                  ? formatTierLabel(license.tier)
                  : "CORE FREE"}
              </span>
            </button>
          </div>
        </div>
      </header>

      <div className="telemetry-strip" aria-label="Local daemon telemetry">
        <div className="telemetry-strip-inner tabular">
          <div className="telemetry-items">
            <span className="telemetry-item">
              <span
                className={`status-dot status-dot--${healthStatus}`}
                aria-hidden="true"
              />
              <span>Daemon:</span>
              <strong>
                {healthStatus === "online"
                  ? `${health?.service ?? "axiom-gate"} v${health?.version ?? "1.0.0"}`
                  : healthStatus === "checking"
                    ? "Connecting..."
                    : "Offline"}
              </strong>
            </span>

            <span className="telemetry-item">
              <span>Frozen TCB:</span>
              <strong>
                {health
                  ? `${formatInt(health.tcb_loc)} LoC${health.tcb_frozen ? " (FROZEN)" : ""}`
                  : "1,764 LoC"}
              </strong>
            </span>

            {policyDir && (
              <span className="telemetry-item">
                <span>Policy Dir:</span>
                <strong>{policyDir}</strong>
              </span>
            )}
          </div>

          <div className="telemetry-items">
            <span className="telemetry-item">
              <span>Endpoint:</span>
              <strong>127.0.0.1:8790</strong>
            </span>
          </div>
        </div>
      </div>
    </>
  );
}
