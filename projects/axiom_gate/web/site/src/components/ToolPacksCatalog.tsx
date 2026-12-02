import { useState } from "react";
import {
  ALL_CAPABILITY_SLOTS,
  OPEN_CORE_MODEL_LABEL,
  TOOL_PACKS,
  type ToolPackSpec,
} from "../data/siteData";

type PackFilter = "all" | "core" | "pro";

interface ToolPacksCatalogProps {
  onAttackTool?: (presetId: string) => void;
}

export function ToolPacksCatalog({ onAttackTool }: ToolPacksCatalogProps) {
  const [filter, setFilter] = useState<PackFilter>("all");
  const [selectedToolId, setSelectedToolId] = useState<string>(TOOL_PACKS[0].id);
  const [copiedId, setCopiedId] = useState<string | null>(null);

  const visiblePacks = TOOL_PACKS.filter((pack) =>
    filter === "all" ? true : pack.tier === filter,
  );

  const activeTool: ToolPackSpec =
    visiblePacks.find((p) => p.id === selectedToolId) ??
    visiblePacks[0] ??
    TOOL_PACKS[0];

  function handleChangeFilter(next: PackFilter) {
    setFilter(next);
    const nextVisible = TOOL_PACKS.filter((pack) =>
      next === "all" ? true : pack.tier === next,
    );
    if (!nextVisible.some((p) => p.id === selectedToolId) && nextVisible[0]) {
      setSelectedToolId(nextVisible[0].id);
    }
  }

  async function handleCopy(id: string, cmd: string) {
    try {
      await navigator.clipboard.writeText(cmd);
      setCopiedId(id);
      window.setTimeout(() => {
        setCopiedId((cur) => (cur === id ? null : cur));
      }, 1800);
    } catch {
      setCopiedId(null);
    }
  }

  return (
    <section id="packs" className="lab-section reveal-section">
      <div className="section-head-row">
        <div>
          <h2 className="section-heading section-heading--dark">
            Seven verified tools shipped in AXIOM Gate v0.1.1
          </h2>
          <p className="section-intro section-intro--dark">
            Inspect each tool&rsquo;s granted versus structurally omitted
            capabilities, sign-time Z3 contracts &amp; deterministic Wasm
            guards, and host-pinned policy envelope.{" "}
            <strong>{OPEN_CORE_MODEL_LABEL}.</strong>
          </p>
        </div>

        <div
          className="hsm-segmented"
          role="tablist"
          aria-label="Filter verified tool packs"
        >
          <button
            type="button"
            role="tab"
            aria-selected={filter === "all"}
            className="hsm-seg-option"
            onClick={() => handleChangeFilter("all")}
          >
            All 7 tools
          </button>
          <button
            type="button"
            role="tab"
            aria-selected={filter === "core"}
            className="hsm-seg-option"
            onClick={() => handleChangeFilter("core")}
          >
            Core MIT ($0)
          </button>
          <button
            type="button"
            role="tab"
            aria-selected={filter === "pro"}
            className="hsm-seg-option"
            onClick={() => handleChangeFilter("pro")}
          >
            Commercial Pro
          </button>
        </div>
      </div>

      {/* Asymmetric 2-Pane Tool Rack + Contract X-Ray */}
      <div className="rack-explorer">
        {/* Left Pane: Tactile Selectable Tool Blades */}
        <div
          className="rack-list"
          role="listbox"
          aria-label="Verified AXIOM tools"
        >
          {visiblePacks.map((pack) => {
            const isSelected = pack.id === activeTool.id;
            return (
              <button
                key={pack.id}
                type="button"
                role="option"
                aria-selected={isSelected}
                className={`rack-blade${isSelected ? " is-selected" : ""}${
                  pack.tier === "pro" ? " is-pro" : ""
                }`}
                onClick={() => setSelectedToolId(pack.id)}
              >
                <div className="rack-blade-top">
                  <span className="rack-blade-name mono">{pack.name}</span>
                  <span
                    className={`rack-blade-tier mono ${
                      pack.tier === "pro" ? "text-amber" : "text-emerald"
                    }`}
                  >
                    {pack.priceTag}
                  </span>
                </div>
                <div className="rack-blade-meta mono tabular">
                  <span>{pack.grantedCapabilityIds.length} granted caps</span>
                  <span>
                    {ALL_CAPABILITY_SLOTS.length -
                      pack.grantedCapabilityIds.length}{" "}
                    impossible
                  </span>
                </div>
              </button>
            );
          })}
        </div>

        {/* Right Pane: Live Contract X-Ray Inspector */}
        <article className="rack-inspector" aria-live="polite">
          <div className="rack-inspector-head">
            <div>
              <h3 className="rack-inspector-title mono">{activeTool.name}</h3>
              <p className="rack-inspector-tier mono">
                {activeTool.packLabel}
              </p>
            </div>

            {onAttackTool && (
              <button
                type="button"
                className="btn-hsm-primary"
                onClick={() => onAttackTool(activeTool.workbenchPresetId)}
              >
                Simulate in Policy Workbench
              </button>
            )}
          </div>

          <p className="rack-inspector-summary">{activeTool.summary}</p>

          {/* Granted vs Structurally Impossible Capability Matrix */}
          <div className="cap-matrix-section">
            <p className="field-label-dark">
              Frozen TCB capability matrix (granted vs structurally impossible)
            </p>
            <div className="cap-matrix-grid">
              {ALL_CAPABILITY_SLOTS.map((slot) => {
                const granted = activeTool.grantedCapabilityIds.includes(
                  slot.id,
                );
                return (
                  <div
                    key={slot.id}
                    className={`cap-cell mono ${
                      granted ? "cap-cell--granted" : "cap-cell--impossible"
                    }`}
                  >
                    <span className="cap-cell-name">{slot.label}</span>
                    <span className="cap-cell-status">
                      {granted ? "GRANTED" : "IMPOSSIBLE"}
                    </span>
                  </div>
                );
              })}
            </div>
          </div>

          {/* Host-Pinned & Contract / Runtime Guards */}
          <div className="contract-split">
            <div>
              <p className="field-label-dark">
                Contracts &amp; deterministic Wasm guards
              </p>
              <ul className="z3-list mono">
                {activeTool.z3Invariants.map((inv) => (
                  <li key={inv}>{inv}</li>
                ))}
              </ul>
            </div>

            <div>
              <p className="field-label-dark">Host-pinned envelope &amp; wire proof</p>
              <p className="wire-pin-code mono">
                {activeTool.hostPinnedSummary}
              </p>
              <p className="wire-proof-note">{activeTool.wireProofNote}</p>
            </div>
          </div>

          {/* Copyable CLI Command */}
          <div className="cli-dark-bar">
            <code className="mono">{activeTool.cliCommand}</code>
            <button
              type="button"
              className="btn-hsm-secondary"
              onClick={() => handleCopy(activeTool.id, activeTool.cliCommand)}
            >
              {copiedId === activeTool.id ? "Copied" : "Copy"}
            </button>
          </div>
        </article>
      </div>
    </section>
  );
}
