import { useEffect, useMemo, useState } from "react";
import {
  WORKSPACE_TOOL_TEMPLATES,
  toolSummaryToDraft,
} from "../data/workspaceTools";
import { buildSignToolPayload, signToolPolicy } from "../lib/api";
import { copyToClipboard } from "../lib/format";
import type {
  AllowedHttpRoute,
  PolicyDraft,
  SecretBindingDraft,
  SignToolResponse,
  ToolSummary,
} from "../types/studio";

interface PolicyComposerViewProps {
  tools: ToolSummary[];
  initialTool: ToolSummary | null;
  onToolSigned: () => Promise<void>;
  onNotify: (tone: "seal" | "stamp" | "amber", title: string, detail?: string) => void;
}

const HTTP_METHODS = ["GET", "POST", "PUT", "PATCH", "DELETE"];

export function PolicyComposerView({
  tools,
  initialTool,
  onToolSigned,
  onNotify,
}: PolicyComposerViewProps) {
  const defaultTemplate = WORKSPACE_TOOL_TEMPLATES[3]; // capped_refund_guard
  const [selectedSource, setSelectedSource] = useState<string>(
    initialTool ? `live:${initialTool.tool_name}` : `tpl:${defaultTemplate.tool_name}`,
  );
  const [toolPath, setToolPath] = useState<string>(
    initialTool
      ? toolSummaryToDraft(initialTool).toolPath
      : defaultTemplate.tool_path,
  );
  const [keyPath, setKeyPath] = useState<string>("");
  const [draft, setDraft] = useState<PolicyDraft>(() =>
    initialTool
      ? toolSummaryToDraft(initialTool).draft
      : structuredClone(defaultTemplate.draft),
  );
  const [newDirInput, setNewDirInput] = useState<string>("");
  const [signing, setSigning] = useState<boolean>(false);
  const [signResult, setSignResult] = useState<SignToolResponse | null>(null);
  const [signError, setSignError] = useState<string | null>(null);

  useEffect(() => {
    if (!initialTool) return;
    const mapped = toolSummaryToDraft(initialTool);
    setSelectedSource(`live:${initialTool.tool_name}`);
    setToolPath(mapped.toolPath);
    setDraft(mapped.draft);
    setSignResult(null);
    setSignError(null);
  }, [initialTool]);

  function handleSelectSource(value: string) {
    setSelectedSource(value);
    setSignResult(null);
    setSignError(null);

    if (value.startsWith("live:")) {
      const name = value.slice(5);
      const found = tools.find((t) => t.tool_name === name);
      if (found) {
        const mapped = toolSummaryToDraft(found);
        setToolPath(mapped.toolPath);
        setDraft(mapped.draft);
      }
      return;
    }

    if (value.startsWith("tpl:")) {
      const name = value.slice(4);
      const tpl = WORKSPACE_TOOL_TEMPLATES.find((t) => t.tool_name === name);
      if (tpl) {
        setToolPath(tpl.tool_path);
        setDraft(structuredClone(tpl.draft));
      }
    }
  }

  function handleAddDir() {
    const cleaned = newDirInput.trim();
    if (!cleaned) return;
    if (draft.sandbox.allow_dirs.includes(cleaned)) {
      setNewDirInput("");
      return;
    }
    setDraft((prev) => ({
      ...prev,
      sandbox: {
        ...prev.sandbox,
        allow_dirs: [...prev.sandbox.allow_dirs, cleaned],
      },
    }));
    setNewDirInput("");
  }

  function handleRemoveDir(index: number) {
    setDraft((prev) => ({
      ...prev,
      sandbox: {
        ...prev.sandbox,
        allow_dirs: prev.sandbox.allow_dirs.filter((_, i) => i !== index),
      },
    }));
  }

  function handleAddRoute() {
    const nextRoute: AllowedHttpRoute = {
      scheme: "https",
      method: "POST",
      host_port: "api.example.com:443",
      path_prefix: "/v1/",
      max_request_bytes: 16384,
    };
    setDraft((prev) => ({
      ...prev,
      sandbox: {
        ...prev.sandbox,
        allow_routes: [...prev.sandbox.allow_routes, nextRoute],
      },
    }));
  }

  function handleUpdateRoute(
    index: number,
    patch: Partial<AllowedHttpRoute>,
  ) {
    setDraft((prev) => ({
      ...prev,
      sandbox: {
        ...prev.sandbox,
        allow_routes: prev.sandbox.allow_routes.map((route, i) =>
          i === index ? { ...route, ...patch } : route,
        ),
      },
    }));
  }

  function handleRemoveRoute(index: number) {
    setDraft((prev) => ({
      ...prev,
      sandbox: {
        ...prev.sandbox,
        allow_routes: prev.sandbox.allow_routes.filter((_, i) => i !== index),
      },
    }));
  }

  function handleAddSecretBinding() {
    const routeHint = draft.sandbox.allow_routes[0];
    const nextBinding: SecretBindingDraft = {
      scheme: routeHint?.scheme ?? "https",
      host_port: routeHint?.host_port ?? "api.example.com:443",
      path_prefix: routeHint?.path_prefix ?? "/v1/",
      header_name: "Authorization",
      env_var: "SERVICE_API_KEY",
      value_prefix: "Bearer ",
    };
    setDraft((prev) => ({
      ...prev,
      sandbox: {
        ...prev.sandbox,
        secret_bindings: [...prev.sandbox.secret_bindings, nextBinding],
      },
    }));
  }

  function handleUpdateSecretBinding(
    index: number,
    patch: Partial<SecretBindingDraft>,
  ) {
    setDraft((prev) => ({
      ...prev,
      sandbox: {
        ...prev.sandbox,
        secret_bindings: prev.sandbox.secret_bindings.map((binding, i) =>
          i === index ? { ...binding, ...patch } : binding,
        ),
      },
    }));
  }

  function handleRemoveSecretBinding(index: number) {
    setDraft((prev) => ({
      ...prev,
      sandbox: {
        ...prev.sandbox,
        secret_bindings: prev.sandbox.secret_bindings.filter((_, i) => i !== index),
      },
    }));
  }

  const canonicalPreviewPayload = useMemo(() => {
    return buildSignToolPayload({
      tool_path: toolPath,
      policy_draft: {
        ...draft,
        module_path: toolPath,
      },
      key_path: keyPath || undefined,
    });
  }, [toolPath, draft, keyPath]);

  const previewJson = useMemo(
    () => JSON.stringify(canonicalPreviewPayload.policy_draft, null, 2),
    [canonicalPreviewPayload],
  );

  async function handleSignPolicy() {
    if (!toolPath.trim() || !draft.tool_name.trim()) {
      setSignError("Both tool_name and tool_path (.axiom source) are required.");
      return;
    }
    setSigning(true);
    setSignError(null);
    setSignResult(null);

    const res = await signToolPolicy(canonicalPreviewPayload);
    setSigning(false);

    if (!res.ok) {
      setSignError(res.error);
      onNotify("stamp", "Z3 verification & signing failed", res.error);
      return;
    }

    setSignResult(res.data);
    onNotify(
      "seal",
      `Signed ${res.data.tool_name}`,
      `TCB ${res.data.tcb_status} in ${res.data.tcb_verify_us} us`,
    );
    await onToolSigned();
  }

  async function handleCopyDraft() {
    const ok = await copyToClipboard(previewJson);
    if (ok) {
      onNotify("seal", "Policy draft JSON copied", draft.tool_name);
    }
  }

  return (
    <section aria-labelledby="composer-heading">
      <div className="view-header">
        <div>
          <h2 id="composer-heading" className="view-heading">
            Policy Composer &amp; One-Click Z3 Signer
          </h2>
          <p className="view-subtitle">
            Configure folder jails, exact HTTPS route allowlists, SSRF private-IP
            blocking, rate limits, and zero-secret header bindings, then compile,
            verify in Z3 + frozen TCB, and sign with Ed25519 live.
          </p>
        </div>

        <div className="view-actions">
          <button
            type="button"
            className="btn btn--seal"
            onClick={() => void handleSignPolicy()}
            disabled={signing}
          >
            {signing ? "Compiling & Verifying in Z3..." : "Verify in Z3 & Sign"}
          </button>
        </div>
      </div>

      <div className="composer-grid">
        {/* Left Column: Visual Policy Controls */}
        <div className="composer-stack">
          <div className="ledger-panel">
            <h3 className="panel-heading">1. Tool Source &amp; Identity</h3>

            <div className="field-group" style={{ marginBottom: "0.75rem" }}>
              <label className="field-label" htmlFor="composer-source-select">
                Load Existing Tool or Workspace .axiom Default
              </label>
              <select
                id="composer-source-select"
                className="select"
                value={selectedSource}
                onChange={(e) => handleSelectSource(e.target.value)}
              >
                {tools.length > 0 && (
                  <optgroup label="Loaded Signed Policies (Live Daemon)">
                    {tools.map((tool) => (
                      <option key={`live:${tool.tool_name}`} value={`live:${tool.tool_name}`}>
                        {tool.tool_name} ({tool.pack_tier})
                      </option>
                    ))}
                  </optgroup>
                )}
                <optgroup label="7 Workspace .axiom Tool Defaults">
                  {WORKSPACE_TOOL_TEMPLATES.map((tpl) => (
                    <option key={`tpl:${tpl.tool_name}`} value={`tpl:${tpl.tool_name}`}>
                      {tpl.label}
                    </option>
                  ))}
                </optgroup>
              </select>
            </div>

            <div className="form-grid">
              <div className="field-group">
                <label className="field-label" htmlFor="composer-tool-name">
                  Tool Name
                </label>
                <input
                  id="composer-tool-name"
                  className="input"
                  value={draft.tool_name}
                  onChange={(e) =>
                    setDraft((prev) => ({ ...prev, tool_name: e.target.value }))
                  }
                />
              </div>

              <div className="field-group">
                <label className="field-label" htmlFor="composer-entry-fn">
                  Entry Function
                </label>
                <input
                  id="composer-entry-fn"
                  className="input"
                  value={draft.entry_function}
                  onChange={(e) =>
                    setDraft((prev) => ({
                      ...prev,
                      entry_function: e.target.value,
                    }))
                  }
                />
              </div>

              <div className="field-group">
                <label className="field-label" htmlFor="composer-tool-path">
                  AXIOM Module Path (.axiom)
                </label>
                <input
                  id="composer-tool-path"
                  className="input"
                  value={toolPath}
                  onChange={(e) => setToolPath(e.target.value)}
                />
              </div>

              <div className="field-group">
                <label className="field-label" htmlFor="composer-pack-tier">
                  Pack Tier
                </label>
                <select
                  id="composer-pack-tier"
                  className="select"
                  value={draft.pack_tier}
                  onChange={(e) =>
                    setDraft((prev) => ({ ...prev, pack_tier: e.target.value }))
                  }
                >
                  <option value="core">core (Free Starter)</option>
                  <option value="pro_quant">pro_quant (Pro Quant Risk)</option>
                  <option value="pro_github">pro_github (Pro GitHub DevOps)</option>
                  <option value="pro_csv">pro_csv (Pro CSV PII)</option>
                </select>
              </div>

              <div className="field-group">
                <label className="field-label" htmlFor="composer-rate-limit">
                  Rate Limit (calls / minute)
                </label>
                <input
                  id="composer-rate-limit"
                  type="number"
                  min={1}
                  max={10000}
                  className="input tabular"
                  value={draft.rate_limit_per_minute}
                  onChange={(e) =>
                    setDraft((prev) => ({
                      ...prev,
                      rate_limit_per_minute: Number.parseInt(e.target.value, 10) || 1,
                    }))
                  }
                />
              </div>

              <div className="field-group">
                <label className="field-label" htmlFor="composer-fuel-limit">
                  Wasm Fuel Limit (gas)
                </label>
                <input
                  id="composer-fuel-limit"
                  type="number"
                  min={100000}
                  step={1000000}
                  className="input tabular"
                  value={draft.fuel_limit}
                  onChange={(e) =>
                    setDraft((prev) => ({
                      ...prev,
                      fuel_limit: Number.parseInt(e.target.value, 10) || 50_000_000,
                    }))
                  }
                />
              </div>
            </div>

            <div className="field-group" style={{ marginTop: "0.75rem" }}>
              <label className="field-label" htmlFor="composer-description">
                Plain-English Tool Description
              </label>
              <textarea
                id="composer-description"
                className="textarea"
                rows={2}
                value={draft.description}
                onChange={(e) =>
                  setDraft((prev) => ({ ...prev, description: e.target.value }))
                }
              />
            </div>

            <div className="field-group" style={{ marginTop: "0.75rem" }}>
              <label className="field-label" htmlFor="composer-key-path">
                Signing Key Path (optional, leave blank for Studio default org key)
              </label>
              <input
                id="composer-key-path"
                className="input"
                placeholder="e.g. ./keys/org_ed25519.key"
                value={keyPath}
                onChange={(e) => setKeyPath(e.target.value)}
              />
            </div>
          </div>

          {/* 2. Filesystem Jail */}
          <div className="ledger-panel">
            <h3 className="panel-heading">2. Filesystem Jail (allow_dirs)</h3>
            <p className="muted-note" style={{ marginBottom: "0.65rem" }}>
              Canonical path containment blocks parent traversal (<code>../</code>),
              symlinks, and Windows NTFS reparse junctions outside these directories.
            </p>

            <div className="inline-add-row">
              <input
                type="text"
                className="input"
                placeholder="./data/docs"
                aria-label="Add allowed folder path"
                value={newDirInput}
                onChange={(e) => setNewDirInput(e.target.value)}
                onKeyDown={(e) => {
                  if (e.key === "Enter") {
                    e.preventDefault();
                    handleAddDir();
                  }
                }}
              />
              <button
                type="button"
                className="btn btn--secondary"
                onClick={handleAddDir}
              >
                Add Folder
              </button>
            </div>

            <div className="editable-list">
              {draft.sandbox.allow_dirs.length === 0 ? (
                <p className="muted-note">
                  No folders allowlisted (filesystem access completely closed).
                </p>
              ) : (
                draft.sandbox.allow_dirs.map((dir, idx) => (
                  <div key={`${dir}-${idx}`} className="editable-row">
                    <code className="mono">{dir}</code>
                    <button
                      type="button"
                      className="btn btn--ghost btn--sm"
                      onClick={() => handleRemoveDir(idx)}
                    >
                      Remove
                    </button>
                  </div>
                ))
              )}
            </div>
          </div>

          {/* 3. HTTPS Route Allowlist & SSRF */}
          <div className="ledger-panel">
            <div
              style={{
                display: "flex",
                flexWrap: "wrap",
                alignItems: "center",
                justifyContent: "space-between",
                gap: "0.5rem",
                marginBottom: "0.65rem",
              }}
            >
              <h3 className="panel-heading" style={{ margin: 0 }}>
                3. Outbound HTTPS Routes &amp; SSRF Guard
              </h3>
              <button
                type="button"
                className="btn btn--secondary btn--sm"
                onClick={handleAddRoute}
              >
                + Add Route
              </button>
            </div>

            <div style={{ marginBottom: "0.8rem" }}>
              <label className="checkbox-row">
                <input
                  type="checkbox"
                  checked={draft.sandbox.block_private_ips}
                  onChange={(e) =>
                    setDraft((prev) => ({
                      ...prev,
                      sandbox: {
                        ...prev.sandbox,
                        block_private_ips: e.target.checked,
                      },
                    }))
                  }
                />
                <span>
                  <strong>block_private_ips</strong>: Reject loopback, RFC1918 LANs,
                  and cloud metadata (169.254.169.254) after DNS resolution
                </span>
              </label>
            </div>

            <div className="editable-list">
              {draft.sandbox.allow_routes.length === 0 ? (
                <p className="muted-note">
                  No outbound routes configured (network access default-denied).
                </p>
              ) : (
                draft.sandbox.allow_routes.map((route, idx) => (
                  <div key={idx} className="route-editor-card">
                    <div className="route-editor-grid">
                      <div className="field-group">
                        <label className="field-label">Method</label>
                        <select
                          className="select"
                          value={route.method}
                          onChange={(e) =>
                            handleUpdateRoute(idx, { method: e.target.value })
                          }
                        >
                          {HTTP_METHODS.map((m) => (
                            <option key={m} value={m}>
                              {m}
                            </option>
                          ))}
                        </select>
                      </div>

                      <div className="field-group">
                        <label className="field-label">Scheme</label>
                        <select
                          className="select"
                          value={route.scheme}
                          onChange={(e) =>
                            handleUpdateRoute(idx, { scheme: e.target.value })
                          }
                        >
                          <option value="https">https</option>
                          <option value="http">http</option>
                        </select>
                      </div>

                      <div className="field-group">
                        <label className="field-label">Host:Port</label>
                        <input
                          className="input"
                          value={route.host_port}
                          onChange={(e) =>
                            handleUpdateRoute(idx, { host_port: e.target.value })
                          }
                        />
                      </div>

                      <div className="field-group">
                        <label className="field-label">Path Prefix</label>
                        <input
                          className="input"
                          value={route.path_prefix}
                          onChange={(e) =>
                            handleUpdateRoute(idx, { path_prefix: e.target.value })
                          }
                        />
                      </div>

                      <div className="field-group">
                        <label className="field-label">Max Bytes</label>
                        <input
                          type="number"
                          className="input tabular"
                          value={route.max_request_bytes ?? 16384}
                          onChange={(e) =>
                            handleUpdateRoute(idx, {
                              max_request_bytes:
                                Number.parseInt(e.target.value, 10) || 16384,
                            })
                          }
                        />
                      </div>
                    </div>

                    <div style={{ display: "flex", justifyContent: "flex-end" }}>
                      <button
                        type="button"
                        className="btn btn--ghost btn--sm"
                        onClick={() => handleRemoveRoute(idx)}
                      >
                        Remove Route
                      </button>
                    </div>
                  </div>
                ))
              )}
            </div>
          </div>

          {/* 4. Zero-Secret Bindings */}
          <div className="ledger-panel">
            <div
              style={{
                display: "flex",
                flexWrap: "wrap",
                alignItems: "center",
                justifyContent: "space-between",
                gap: "0.5rem",
                marginBottom: "0.55rem",
              }}
            >
              <h3 className="panel-heading" style={{ margin: 0 }}>
                4. Zero-Secret Host Bindings (secret_bindings)
              </h3>
              <button
                type="button"
                className="btn btn--secondary btn--sm"
                onClick={handleAddSecretBinding}
              >
                + Add Binding
              </button>
            </div>

            <p className="muted-note" style={{ marginBottom: "0.65rem" }}>
              Specify environment variable names only. The host broker injects
              credentials exclusively on exact matching routes outside Wasm memory.
            </p>

            <div className="editable-list">
              {draft.sandbox.secret_bindings.length === 0 ? (
                <p className="muted-note">No secret header bindings attached.</p>
              ) : (
                draft.sandbox.secret_bindings.map((binding, idx) => (
                  <div key={idx} className="route-editor-card">
                    <div className="route-editor-grid">
                      <div className="field-group">
                        <label className="field-label">Header Name</label>
                        <input
                          className="input"
                          value={binding.header_name}
                          onChange={(e) =>
                            handleUpdateSecretBinding(idx, {
                              header_name: e.target.value,
                            })
                          }
                        />
                      </div>

                      <div className="field-group">
                        <label className="field-label">Env Var Name</label>
                        <input
                          className="input"
                          value={binding.env_var}
                          onChange={(e) =>
                            handleUpdateSecretBinding(idx, {
                              env_var: e.target.value,
                            })
                          }
                        />
                      </div>

                      <div className="field-group">
                        <label className="field-label">Value Prefix</label>
                        <input
                          className="input"
                          value={binding.value_prefix}
                          onChange={(e) =>
                            handleUpdateSecretBinding(idx, {
                              value_prefix: e.target.value,
                            })
                          }
                        />
                      </div>

                      <div className="field-group">
                        <label className="field-label">Scheme</label>
                        <select
                          className="select"
                          value={binding.scheme}
                          onChange={(e) =>
                            handleUpdateSecretBinding(idx, {
                              scheme: e.target.value,
                            })
                          }
                        >
                          <option value="https">https</option>
                          <option value="http">http</option>
                        </select>
                      </div>

                      <div className="field-group">
                        <label className="field-label">Host:Port</label>
                        <input
                          className="input"
                          value={binding.host_port}
                          onChange={(e) =>
                            handleUpdateSecretBinding(idx, {
                              host_port: e.target.value,
                            })
                          }
                        />
                      </div>

                      <div className="field-group">
                        <label className="field-label">Path Prefix</label>
                        <input
                          className="input"
                          value={binding.path_prefix}
                          onChange={(e) =>
                            handleUpdateSecretBinding(idx, {
                              path_prefix: e.target.value,
                            })
                          }
                        />
                      </div>
                    </div>

                    <div style={{ display: "flex", justifyContent: "flex-end" }}>
                      <button
                        type="button"
                        className="btn btn--ghost btn--sm"
                        onClick={() => handleRemoveSecretBinding(idx)}
                      >
                        Remove Binding
                      </button>
                    </div>
                  </div>
                ))
              )}
            </div>
          </div>
        </div>

        {/* Right Column: Live Canonical JSON Preview & Z3 Signing Certificate */}
        <div className="composer-stack">
          <div className="ledger-panel">
            <div
              style={{
                display: "flex",
                flexWrap: "wrap",
                alignItems: "center",
                justifyContent: "space-between",
                gap: "0.5rem",
                marginBottom: "0.7rem",
              }}
            >
              <h3 className="panel-heading" style={{ margin: 0 }}>
                Live gate.policy.json Draft
              </h3>
              <button
                type="button"
                className="btn btn--ghost btn--sm"
                onClick={() => void handleCopyDraft()}
              >
                Copy JSON
              </button>
            </div>

            <pre className="code-ledger code-ledger--wrap" style={{ maxHeight: "480px" }}>
              <code>{previewJson}</code>
            </pre>

            <div
              style={{
                marginTop: "0.85rem",
                display: "flex",
                flexWrap: "wrap",
                justifyContent: "space-between",
                alignItems: "center",
                gap: "0.6rem",
              }}
            >
              <span className="muted-note">
                Posts to <code>POST /api/tools/sign</code>
              </span>
              <button
                type="button"
                className="btn btn--seal"
                onClick={() => void handleSignPolicy()}
                disabled={signing}
              >
                {signing ? "Verifying in Z3..." : "Verify in Z3 & Sign"}
              </button>
            </div>
          </div>

          {signError && (
            <div className="sign-result-card sign-result-card--error" role="alert">
              <div
                style={{
                  display: "flex",
                  justifyContent: "space-between",
                  alignItems: "center",
                  gap: "0.5rem",
                }}
              >
                <strong style={{ color: "#B83227" }}>
                  Verification / Signing Failed
                </strong>
                <span className="stamp stamp--red">REJECTED</span>
              </div>
              <p
                className="mono"
                style={{ margin: "0.45rem 0 0", fontSize: "0.8rem", color: "#17191A" }}
              >
                {signError}
              </p>
            </div>
          )}

          {signResult && (
            <div className="sign-result-card" role="status" aria-live="polite">
              <div
                style={{
                  display: "flex",
                  justifyContent: "space-between",
                  alignItems: "center",
                  gap: "0.5rem",
                }}
              >
                <strong style={{ color: "#14634A" }}>
                  Signed &amp; Self-Verified by Frozen TCB
                </strong>
                <span className="stamp stamp--seal">
                  {signResult.tcb_status || "TCB VERIFIED"}
                </span>
              </div>

              <table className="kv-table tabular">
                <tbody>
                  <tr>
                    <th>Tool Name</th>
                    <td>{signResult.tool_name}</td>
                  </tr>
                  <tr>
                    <th>TCB Verify Latency</th>
                    <td>{signResult.tcb_verify_us} us</td>
                  </tr>
                  <tr>
                    <th>Module BLAKE3</th>
                    <td>{signResult.module_blake3}</td>
                  </tr>
                  <tr>
                    <th>Manifest ID</th>
                    <td>{signResult.manifest_id}</td>
                  </tr>
                  <tr>
                    <th>Signed Policy</th>
                    <td>{signResult.policy_path}</td>
                  </tr>
                  <tr>
                    <th>Trust Manifest</th>
                    <td>{signResult.trust_manifest_path}</td>
                  </tr>
                  <tr>
                    <th>PCC Bundle</th>
                    <td>{signResult.pcc_bundle_path}</td>
                  </tr>
                </tbody>
              </table>
            </div>
          )}
        </div>
      </div>
    </section>
  );
}
