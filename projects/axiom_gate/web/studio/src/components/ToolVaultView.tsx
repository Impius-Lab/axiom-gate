import { useMemo, useState } from "react";
import {
  copyToClipboard,
  formatInt,
  formatRouteSpec,
  formatTierLabel,
  isProTier,
  truncateHash,
} from "../lib/format";
import type { LicenseStatusResponse, ToolSummary } from "../types/studio";
import { LicensePanel } from "./LicensePanel";

interface ToolVaultViewProps {
  tools: ToolSummary[];
  policyDir: string;
  loading: boolean;
  error: string | null;
  license: LicenseStatusResponse | null;
  licenseLoading: boolean;
  onRefreshAll: () => Promise<void>;
  onOpenMcpModal: () => void;
  onEditInComposer: (tool: ToolSummary) => void;
  onInspectInArena: (toolName: string) => void;
  onNotify: (tone: "seal" | "stamp" | "amber", title: string, detail?: string) => void;
}

type TierFilter = "all" | "core" | "pro";

export function ToolVaultView({
  tools,
  policyDir,
  loading,
  error,
  license,
  licenseLoading,
  onRefreshAll,
  onOpenMcpModal,
  onEditInComposer,
  onInspectInArena,
  onNotify,
}: ToolVaultViewProps) {
  const [tierFilter, setTierFilter] = useState<TierFilter>("all");
  const [search, setSearch] = useState<string>("");

  const filteredTools = useMemo(() => {
    const query = search.trim().toLowerCase();
    return tools.filter((tool) => {
      const pro = isProTier(tool.pack_tier);
      if (tierFilter === "core" && pro) return false;
      if (tierFilter === "pro" && !pro) return false;
      if (!query) return true;
      return (
        tool.tool_name.toLowerCase().includes(query) ||
        tool.description.toLowerCase().includes(query) ||
        tool.entry_function.toLowerCase().includes(query)
      );
    });
  }, [tools, tierFilter, search]);

  async function handleCopyDigest(toolName: string, digest: string) {
    if (!digest) return;
    const ok = await copyToClipboard(digest);
    if (ok) {
      onNotify("seal", "BLAKE3 digest copied", `${toolName}: ${truncateHash(digest)}`);
    }
  }

  return (
    <section aria-labelledby="vault-heading">
      <div className="view-header">
        <div>
          <h2 id="vault-heading" className="view-heading">
            Tool Vault &amp; Cryptographic Permission Slips
          </h2>
          <p className="view-subtitle">
            Inspect every signed AXIOM tool loaded from{" "}
            <code>{policyDir || "local policy directory"}</code>. Each slip shows
            exact jailed folders, pinned HTTPS routes, Z3-proven contracts, and
            host-only secret binding status without exposing credential values.
          </p>
        </div>

        <div className="view-actions">
          <button
            type="button"
            className="btn btn--primary"
            onClick={onOpenMcpModal}
          >
            MCP Setup JSON
          </button>
          <button
            type="button"
            className="btn btn--secondary"
            onClick={() => void onRefreshAll()}
            disabled={loading}
          >
            {loading ? "Refreshing..." : "Refresh Vault"}
          </button>
        </div>
      </div>

      <div className="filter-bar">
        <div className="segmented-tray" role="group" aria-label="Filter tools by pack tier">
          <button
            type="button"
            className="segmented-btn"
            aria-pressed={tierFilter === "all"}
            onClick={() => setTierFilter("all")}
          >
            All Tools ({tools.length})
          </button>
          <button
            type="button"
            className="segmented-btn"
            aria-pressed={tierFilter === "core"}
            onClick={() => setTierFilter("core")}
          >
            Free Core ({tools.filter((t) => !isProTier(t.pack_tier)).length})
          </button>
          <button
            type="button"
            className="segmented-btn"
            aria-pressed={tierFilter === "pro"}
            onClick={() => setTierFilter("pro")}
          >
            Pro Packs ({tools.filter((t) => isProTier(t.pack_tier)).length})
          </button>
        </div>

        <div style={{ minWidth: "240px", flex: "0 1 320px" }}>
          <input
            type="search"
            className="input"
            placeholder="Filter by tool name or function..."
            aria-label="Filter tools"
            value={search}
            onChange={(e) => setSearch(e.target.value)}
          />
        </div>
      </div>

      {error && (
        <div className="slip-error-callout" role="alert" style={{ marginBottom: "1rem" }}>
          Unable to load tool policies: {error}
        </div>
      )}

      {loading && tools.length === 0 ? (
        <div className="empty-state">
          Loading signed permission slips from <code>GET /api/tools</code>...
        </div>
      ) : filteredTools.length === 0 ? (
        <div className="empty-state">
          {tools.length === 0
            ? "No signed gate.policy.json files were returned by the daemon. Open Policy Composer to sign one of the 7 workspace .axiom tools."
            : "No tools match the active filter."}
        </div>
      ) : (
        <div className="vault-grid">
          {filteredTools.map((tool) => {
            const pro = isProTier(tool.pack_tier);
            const hasFailure =
              Boolean(tool.error) || !tool.policy_verified || !tool.tcb_verified;

            return (
              <article
                key={tool.tool_name}
                className={`permission-slip ${
                  hasFailure
                    ? "permission-slip--error"
                    : pro
                      ? "permission-slip--pro"
                      : ""
                }`}
              >
                <div className="slip-header">
                  <div>
                    <div className="slip-title-row">
                      <h3 className="slip-name">{tool.tool_name}</h3>
                      <span
                        className={`stamp ${
                          pro
                            ? tool.license_unlocked
                              ? "stamp--seal"
                              : "stamp--amber"
                            : "stamp--neutral"
                        }`}
                      >
                        {formatTierLabel(tool.pack_tier)}
                        {pro && !tool.license_unlocked ? " (LOCKED)" : ""}
                      </span>
                    </div>
                    <p className="slip-entry">
                      fn {tool.entry_function || "main"} | backend:{" "}
                      {tool.execution_backend} | limit:{" "}
                      {tool.rate_limit_per_minute}/min
                    </p>
                  </div>

                  <div className="slip-stamps">
                    <span
                      className={`stamp ${
                        tool.policy_verified ? "stamp--seal" : "stamp--red"
                      }`}
                    >
                      {tool.policy_verified ? "Policy Ed25519" : "Policy Invalid"}
                    </span>
                    <span
                      className={`stamp ${
                        tool.tcb_verified ? "stamp--seal" : "stamp--red"
                      }`}
                    >
                      {tool.tcb_verified ? "TCB <2k LoC" : "TCB Failed"}
                    </span>
                    <button
                      type="button"
                      className="stamp stamp--neutral"
                      style={{ cursor: "pointer" }}
                      title={tool.module_blake3 || "No BLAKE3 digest"}
                      onClick={() =>
                        void handleCopyDigest(tool.tool_name, tool.module_blake3)
                      }
                    >
                      BLAKE3: {truncateHash(tool.module_blake3, 12, 6)}
                    </button>
                  </div>
                </div>

                <div className="slip-body">
                  <p className="slip-description">
                    {tool.description || "Signed AXIOM Gate verified tool."}
                  </p>

                  {tool.error && (
                    <div className="slip-error-callout" role="alert">
                      {tool.error}
                    </div>
                  )}

                  <div>
                    <p className="slip-section-label">Allowed Capabilities</p>
                    {tool.allowed_capabilities.length > 0 ? (
                      <ul className="pill-list">
                        {tool.allowed_capabilities.map((cap) => (
                          <li key={cap} className="cap-pill">
                            Cap&lt;&quot;{cap}&quot;&gt;
                          </li>
                        ))}
                      </ul>
                    ) : (
                      <p className="muted-note">
                        Pure computation only (zero host capabilities granted).
                      </p>
                    )}
                  </div>

                  <div className="slip-two-col">
                    <div className="slip-subbox">
                      <p className="slip-section-label">Jailed Folders</p>
                      {tool.sandbox.allow_dirs.length > 0 ? (
                        <ul className="mono-list">
                          {tool.sandbox.allow_dirs.map((dir) => (
                            <li key={dir}>{dir}</li>
                          ))}
                        </ul>
                      ) : (
                        <p className="muted-note">
                          Filesystem closed (no folders allowlisted).
                        </p>
                      )}
                    </div>

                    <div className="slip-subbox">
                      <p className="slip-section-label">
                        Pinned HTTPS Routes{" "}
                        {tool.sandbox.block_private_ips
                          ? "(SSRF Block ON)"
                          : "(Private IP Open)"}
                      </p>
                      {tool.sandbox.allow_routes.length > 0 ? (
                        <ul className="mono-list">
                          {tool.sandbox.allow_routes.map((route, idx) => (
                            <li key={`${route.host_port}-${route.path_prefix}-${idx}`}>
                              {formatRouteSpec(route)}
                            </li>
                          ))}
                        </ul>
                      ) : (
                        <p className="muted-note">
                          Network closed (zero outbound routes).
                        </p>
                      )}
                    </div>
                  </div>

                  <div>
                    <p className="slip-section-label">
                      Z3-Proven Formal Invariants
                    </p>
                    {tool.formal_invariants.length > 0 ? (
                      <ul className="invariant-list">
                        {tool.formal_invariants.map((inv, idx) => (
                          <li key={idx}>{inv}</li>
                        ))}
                      </ul>
                    ) : (
                      <p className="muted-note">
                        No surface postconditions listed in manifest summary.
                      </p>
                    )}
                  </div>

                  <div>
                    <p className="slip-section-label">
                      Zero-Secret Host Credential Bindings
                    </p>
                    {tool.sandbox.secret_bindings.length > 0 ? (
                      <div>
                        {tool.sandbox.secret_bindings.map((binding, idx) => (
                          <div
                            key={`${binding.env_var}-${idx}`}
                            className="secret-binding-row"
                          >
                            <div>
                              <strong>{binding.header_name}</strong>:{" "}
                              <code>
                                {binding.value_prefix}
                                {"${"}
                                {binding.env_var}
                                {"}"}
                              </code>{" "}
                              <span style={{ color: "#4A4F52" }}>
                                on {binding.scheme}://{binding.host_port}
                                {binding.path_prefix}
                              </span>
                            </div>
                            <span
                              className={`stamp ${
                                binding.env_present === true
                                  ? "stamp--seal"
                                  : binding.env_present === false
                                    ? "stamp--amber"
                                    : "stamp--neutral"
                              }`}
                            >
                              {binding.env_present === true
                                ? "ENV BOUND"
                                : binding.env_present === false
                                  ? "ENV MISSING"
                                  : "ENV UNCHECKED"}
                            </span>
                          </div>
                        ))}
                      </div>
                    ) : (
                      <p className="muted-note">
                        No host secret headers bound to this tool.
                      </p>
                    )}
                  </div>

                  {((tool.pinned_args && Object.keys(tool.pinned_args).length > 0) ||
                    (tool.host_state_args &&
                      Object.keys(tool.host_state_args).length > 0)) && (
                    <div className="slip-two-col">
                      <div className="slip-subbox">
                        <p className="slip-section-label">Host-Pinned Arguments</p>
                        {tool.pinned_args &&
                        Object.keys(tool.pinned_args).length > 0 ? (
                          <ul className="mono-list">
                            {Object.entries(tool.pinned_args).map(([k, v]) => (
                              <li key={k}>
                                {k} = {JSON.stringify(v)}
                              </li>
                            ))}
                          </ul>
                        ) : (
                          <p className="muted-note">None configured.</p>
                        )}
                      </div>

                      <div className="slip-subbox">
                        <p className="slip-section-label">Host-Managed State</p>
                        {tool.host_state_args &&
                        Object.keys(tool.host_state_args).length > 0 ? (
                          <ul className="mono-list">
                            {Object.entries(tool.host_state_args).map(([k, spec]) => (
                              <li key={k}>
                                {k} &lt;- {spec.path}
                                {spec.json_pointer ? `#${spec.json_pointer}` : ""} (
                                {spec.format}
                                {spec.max_age_ms
                                  ? `, max ${spec.max_age_ms}ms`
                                  : ""}
                                )
                              </li>
                            ))}
                          </ul>
                        ) : (
                          <p className="muted-note">None configured.</p>
                        )}
                      </div>
                    </div>
                  )}
                </div>

                <div className="slip-footer">
                  <button
                    type="button"
                    className="btn btn--secondary btn--sm"
                    onClick={() => onEditInComposer(tool)}
                  >
                    Edit &amp; Re-Sign Policy
                  </button>
                  <button
                    type="button"
                    className="btn btn--ghost btn--sm"
                    onClick={() => onInspectInArena(tool.tool_name)}
                  >
                    Probe in Attack Arena
                  </button>
                </div>

                <details className="slip-details">
                  <summary>Manifest metadata &amp; LLM input schema</summary>
                  <table className="kv-table">
                    <tbody>
                      <tr>
                        <th>Manifest ID</th>
                        <td>{tool.manifest_id || "n/a"}</td>
                      </tr>
                      <tr>
                        <th>Module Path</th>
                        <td>{tool.module_path || "n/a"}</td>
                      </tr>
                      {tool.policy_path && (
                        <tr>
                          <th>Policy Path</th>
                          <td>{tool.policy_path}</td>
                        </tr>
                      )}
                      <tr>
                        <th>Trust Manifest</th>
                        <td>{tool.trust_manifest_path || "n/a"}</td>
                      </tr>
                      <tr>
                        <th>PCC Bundle</th>
                        <td>{tool.pcc_bundle_path || "n/a"}</td>
                      </tr>
                      <tr>
                        <th>Fuel Limit</th>
                        <td className="tabular">
                          {formatInt(tool.fuel_limit)} gas
                        </td>
                      </tr>
                      <tr>
                        <th>Signer Pubkey</th>
                        <td>{tool.signer_public_key || "n/a"}</td>
                      </tr>
                      <tr>
                        <th>Arg Mapping</th>
                        <td>{tool.arg_mapping.join(", ") || "none"}</td>
                      </tr>
                    </tbody>
                  </table>
                  <pre
                    className="code-ledger"
                    style={{ marginTop: "0.55rem", maxHeight: "220px" }}
                  >
                    <code>{JSON.stringify(tool.input_schema, null, 2)}</code>
                  </pre>
                </details>
              </article>
            );
          })}
        </div>
      )}

      <LicensePanel
        compact
        license={license}
        loading={licenseLoading}
        onRefreshAll={onRefreshAll}
        onNotify={onNotify}
      />
    </section>
  );
}
