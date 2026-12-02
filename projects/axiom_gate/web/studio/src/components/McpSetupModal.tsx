import { useEffect, useState } from "react";
import { fetchMcpConfig } from "../lib/api";
import { copyToClipboard } from "../lib/format";
import type { McpClientId } from "../types/studio";

interface McpSetupModalProps {
  open: boolean;
  onClose: () => void;
  onNotify: (tone: "seal" | "stamp" | "amber", title: string, detail?: string) => void;
}

const CLIENTS: Array<{ id: McpClientId; label: string; pathHint: string }> = [
  {
    id: "claude",
    label: "Claude Desktop",
    pathHint: "Save to claude_desktop_config.json and restart Claude Desktop.",
  },
  {
    id: "cursor",
    label: "Cursor",
    pathHint: "Save to .cursor/mcp.json in your workspace or global Cursor MCP config.",
  },
  {
    id: "vscode",
    label: "VS Code",
    pathHint: "Save to .vscode/mcp.json (Copilot / MCP extension).",
  },
  {
    id: "antigravity",
    label: "Antigravity",
    pathHint: "Add to your Antigravity MCP servers JSON configuration.",
  },
];

export function McpSetupModal({ open, onClose, onNotify }: McpSetupModalProps) {
  const [client, setClient] = useState<McpClientId>("claude");
  const [configJson, setConfigJson] = useState<string>("");
  const [serverPathHint, setServerPathHint] = useState<string | null>(null);
  const [loading, setLoading] = useState<boolean>(false);
  const [error, setError] = useState<string | null>(null);
  const [copied, setCopied] = useState<boolean>(false);

  useEffect(() => {
    if (!open) return;
    function handleKeyDown(e: KeyboardEvent) {
      if (e.key === "Escape") onClose();
    }
    window.addEventListener("keydown", handleKeyDown);
    return () => window.removeEventListener("keydown", handleKeyDown);
  }, [open, onClose]);

  useEffect(() => {
    if (!open) return;
    let cancelled = false;
    setLoading(true);
    setError(null);
    setCopied(false);

    fetchMcpConfig(client).then((res) => {
      if (cancelled) return;
      setLoading(false);
      if (res.ok) {
        setConfigJson(res.data.config_json);
        setServerPathHint(res.data.config_path_hint ?? null);
      } else {
        setConfigJson("");
        setServerPathHint(null);
        setError(res.error);
      }
    });

    return () => {
      cancelled = true;
    };
  }, [open, client]);

  if (!open) return null;

  const activeClient = CLIENTS.find((c) => c.id === client) ?? CLIENTS[0];

  async function handleCopy() {
    if (!configJson) return;
    const ok = await copyToClipboard(configJson);
    if (ok) {
      setCopied(true);
      onNotify("seal", "MCP configuration copied", `${activeClient.label} JSON copied to clipboard.`);
      window.setTimeout(() => setCopied(false), 1800);
    } else {
      onNotify("amber", "Clipboard unavailable", "Select and copy the JSON block manually.");
    }
  }

  return (
    <div
      className="modal-scrim"
      role="dialog"
      aria-modal="true"
      aria-labelledby="mcp-modal-title"
      onClick={(e) => {
        if (e.target === e.currentTarget) onClose();
      }}
    >
      <div className="modal-sheet">
        <div className="modal-header">
          <h2 id="mcp-modal-title" className="modal-title">
            MCP Client Setup Configuration
          </h2>
          <button
            type="button"
            className="btn btn--ghost btn--sm"
            onClick={onClose}
            aria-label="Close MCP Setup dialog"
          >
            Close
          </button>
        </div>

        <div className="modal-body">
          <p className="muted-note" style={{ marginBottom: "0.85rem" }}>
            Generated live from your local AXIOM Gate Studio daemon via{" "}
            <code>GET /api/mcp/config?client={client}</code>. Capability handles
            (<code>Cap&lt;...&gt;</code>) and host secret env vars stay hidden from
            the connected LLM.
          </p>

          <div
            className="segmented-tray"
            role="group"
            aria-label="Select MCP client"
            style={{ marginBottom: "0.85rem" }}
          >
            {CLIENTS.map((item) => (
              <button
                key={item.id}
                type="button"
                className="segmented-btn"
                aria-pressed={client === item.id}
                onClick={() => setClient(item.id)}
              >
                {item.label}
              </button>
            ))}
          </div>

          <p className="muted-note" style={{ marginBottom: "0.65rem" }}>
            {serverPathHint
              ? `Target config path: ${serverPathHint}`
              : activeClient.pathHint}
          </p>

          {loading ? (
            <div className="empty-state">
              Fetching live MCP configuration for {activeClient.label}...
            </div>
          ) : error ? (
            <div className="slip-error-callout" role="alert">
              {error}
            </div>
          ) : (
            <>
              <pre className="code-ledger" style={{ maxHeight: "340px" }}>
                <code>{configJson || "{}"}</code>
              </pre>
              <div
                style={{
                  marginTop: "0.85rem",
                  display: "flex",
                  justifyContent: "flex-end",
                  gap: "0.5rem",
                }}
              >
                <button
                  type="button"
                  className="btn btn--seal"
                  onClick={handleCopy}
                  disabled={!configJson}
                >
                  {copied ? "Copied JSON" : "Copy Configuration JSON"}
                </button>
              </div>
            </>
          )}
        </div>
      </div>
    </div>
  );
}
