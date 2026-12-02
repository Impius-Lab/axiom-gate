import { useCallback, useEffect, useRef, useState } from "react";
import { AttackArenaView } from "./components/AttackArenaView";
import { AuditLedgerView } from "./components/AuditLedgerView";
import { LicenseModal } from "./components/LicensePanel";
import { McpSetupModal } from "./components/McpSetupModal";
import { PolicyComposerView } from "./components/PolicyComposerView";
import { StudioHeader } from "./components/StudioHeader";
import { ToastLane } from "./components/ToastLane";
import { ToolVaultView } from "./components/ToolVaultView";
import {
  fetchArenaScenarios,
  fetchAuditEntries,
  fetchHealth,
  fetchLicenseStatus,
  fetchTools,
} from "./lib/api";
import type {
  ArenaScenario,
  AuditReceipt,
  HealthResponse,
  LicenseStatusResponse,
  StudioTabId,
  ToastNotice,
  ToolSummary,
} from "./types/studio";

export function App() {
  const [activeTab, setActiveTab] = useState<StudioTabId>("vault");

  const [health, setHealth] = useState<HealthResponse | null>(null);
  const [healthStatus, setHealthStatus] = useState<
    "checking" | "online" | "offline"
  >("checking");
  const [healthError, setHealthError] = useState<string | null>(null);

  const [policyDir, setPolicyDir] = useState<string>("");
  const [tools, setTools] = useState<ToolSummary[]>([]);
  const [toolsLoading, setToolsLoading] = useState<boolean>(true);
  const [toolsError, setToolsError] = useState<string | null>(null);

  const [scenarios, setScenarios] = useState<ArenaScenario[]>([]);
  const [scenariosLoading, setScenariosLoading] = useState<boolean>(true);
  const [scenariosError, setScenariosError] = useState<string | null>(null);

  const [auditEntries, setAuditEntries] = useState<AuditReceipt[]>([]);
  const [ledgerPath, setLedgerPath] = useState<string>("");
  const [auditLoading, setAuditLoading] = useState<boolean>(true);
  const [auditError, setAuditError] = useState<string | null>(null);

  const [license, setLicense] = useState<LicenseStatusResponse | null>(null);
  const [licenseLoading, setLicenseLoading] = useState<boolean>(true);

  const [composerSeedTool, setComposerSeedTool] = useState<ToolSummary | null>(
    null,
  );
  const [arenaFocusTool, setArenaFocusTool] = useState<string | null>(null);

  const [mcpModalOpen, setMcpModalOpen] = useState<boolean>(false);
  const [licenseModalOpen, setLicenseModalOpen] = useState<boolean>(false);

  const [toasts, setToasts] = useState<ToastNotice[]>([]);
  const nextToastId = useRef<number>(1);

  const pushToast = useCallback(
    (tone: "seal" | "stamp" | "amber", title: string, detail?: string) => {
      const id = nextToastId.current++;
      setToasts((prev) => [...prev.slice(-3), { id, tone, title, detail }]);
      window.setTimeout(() => {
        setToasts((prev) => prev.filter((item) => item.id !== id));
      }, 4500);
    },
    [],
  );

  const dismissToast = useCallback((id: number) => {
    setToasts((prev) => prev.filter((item) => item.id !== id));
  }, []);

  const loadHealth = useCallback(async () => {
    setHealthStatus("checking");
    const res = await fetchHealth();
    if (res.ok) {
      setHealth(res.data);
      setHealthStatus("online");
      setHealthError(null);
      if (res.data.policy_dir) {
        setPolicyDir((prev) => prev || res.data.policy_dir || "");
      }
    } else {
      setHealth(null);
      setHealthStatus("offline");
      setHealthError(res.error);
    }
  }, []);

  const loadTools = useCallback(async () => {
    setToolsLoading(true);
    const res = await fetchTools();
    setToolsLoading(false);
    if (res.ok) {
      setTools(res.data.tools);
      if (res.data.policy_dir) {
        setPolicyDir(res.data.policy_dir);
      }
      setToolsError(null);
    } else {
      setToolsError(res.error);
    }
  }, []);

  const loadScenarios = useCallback(async () => {
    setScenariosLoading(true);
    const res = await fetchArenaScenarios();
    setScenariosLoading(false);
    if (res.ok) {
      setScenarios(res.data.scenarios);
      setScenariosError(null);
    } else {
      setScenariosError(res.error);
    }
  }, []);

  const loadAudit = useCallback(async () => {
    setAuditLoading(true);
    const res = await fetchAuditEntries();
    setAuditLoading(false);
    if (res.ok) {
      setAuditEntries(res.data.entries);
      setLedgerPath(res.data.ledger_path);
      setAuditError(null);
    } else {
      setAuditError(res.error);
    }
  }, []);

  const loadLicense = useCallback(async () => {
    setLicenseLoading(true);
    const res = await fetchLicenseStatus();
    setLicenseLoading(false);
    if (res.ok) {
      setLicense(res.data);
    } else {
      setLicense(null);
    }
  }, []);

  const refreshAll = useCallback(async () => {
    await Promise.all([
      loadHealth(),
      loadTools(),
      loadScenarios(),
      loadAudit(),
      loadLicense(),
    ]);
  }, [loadHealth, loadTools, loadScenarios, loadAudit, loadLicense]);

  useEffect(() => {
    void refreshAll();
  }, [refreshAll]);

  const handleSelectTab = useCallback(
    (tab: StudioTabId) => {
      setActiveTab(tab);
      if (tab === "audit") {
        void loadAudit();
      }
    },
    [loadAudit],
  );

  function handleEditInComposer(tool: ToolSummary) {
    setComposerSeedTool(tool);
    setActiveTab("composer");
  }

  function handleInspectInArena(toolName: string) {
    setArenaFocusTool(toolName);
    setActiveTab("arena");
  }

  return (
    <>
      <StudioHeader
        activeTab={activeTab}
        onSelectTab={handleSelectTab}
        health={health}
        healthStatus={healthStatus}
        policyDir={policyDir}
        toolCount={tools.length}
        scenarioCount={scenarios.length}
        auditCount={auditEntries.length}
        license={license}
        onOpenMcpModal={() => setMcpModalOpen(true)}
        onOpenLicenseModal={() => setLicenseModalOpen(true)}
      />

      <main className="studio-shell">
        {healthStatus === "offline" && healthError && (
          <div className="connection-banner" role="alert">
            <div>
              <p className="connection-banner-title">
                Local AXIOM Gate Studio daemon is unreachable
              </p>
              <p className="connection-banner-detail">{healthError}</p>
            </div>
            <button
              type="button"
              className="btn btn--secondary btn--sm"
              onClick={() => void refreshAll()}
            >
              Retry Connection
            </button>
          </div>
        )}

        {activeTab === "vault" && (
          <ToolVaultView
            tools={tools}
            policyDir={policyDir}
            loading={toolsLoading}
            error={toolsError}
            license={license}
            licenseLoading={licenseLoading}
            onRefreshAll={refreshAll}
            onOpenMcpModal={() => setMcpModalOpen(true)}
            onEditInComposer={handleEditInComposer}
            onInspectInArena={handleInspectInArena}
            onNotify={pushToast}
          />
        )}

        {activeTab === "composer" && (
          <PolicyComposerView
            tools={tools}
            initialTool={composerSeedTool}
            onToolSigned={loadTools}
            onNotify={pushToast}
          />
        )}

        {activeTab === "arena" && (
          <AttackArenaView
            scenarios={scenarios}
            loading={scenariosLoading}
            error={scenariosError}
            tcbLoc={health?.tcb_loc ?? 1764}
            initialFocusTool={arenaFocusTool}
            onRefreshScenarios={loadScenarios}
            onAuditChanged={loadAudit}
            onNotify={pushToast}
          />
        )}

        {activeTab === "audit" && (
          <AuditLedgerView
            entries={auditEntries}
            ledgerPath={ledgerPath}
            loading={auditLoading}
            error={auditError}
            onRefresh={loadAudit}
            onNotify={pushToast}
          />
        )}
      </main>

      <McpSetupModal
        open={mcpModalOpen}
        onClose={() => setMcpModalOpen(false)}
        onNotify={pushToast}
      />

      <LicenseModal
        open={licenseModalOpen}
        onClose={() => setLicenseModalOpen(false)}
        license={license}
        loading={licenseLoading}
        onRefreshAll={refreshAll}
        onNotify={pushToast}
      />

      <ToastLane toasts={toasts} onDismiss={dismissToast} />
    </>
  );
}
