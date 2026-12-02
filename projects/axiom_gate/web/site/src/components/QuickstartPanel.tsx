import { useState } from "react";
import { INSTALL_TABS, QUICKSTART_TABS } from "../data/siteData";

export function QuickstartPanel() {
  const [installTabId, setInstallTabId] = useState<string>(INSTALL_TABS[0].id);
  const [installCopied, setInstallCopied] = useState<boolean>(false);

  const [activeTabId, setActiveTabId] = useState<string>(QUICKSTART_TABS[0].id);
  const [copied, setCopied] = useState<boolean>(false);

  const activeInstall =
    INSTALL_TABS.find((t) => t.id === installTabId) ?? INSTALL_TABS[0];
  const activeTab =
    QUICKSTART_TABS.find((t) => t.id === activeTabId) ?? QUICKSTART_TABS[0];

  async function handleCopyInstall() {
    try {
      await navigator.clipboard.writeText(activeInstall.code);
      setInstallCopied(true);
      window.setTimeout(() => setInstallCopied(false), 1800);
    } catch {
      setInstallCopied(false);
    }
  }

  async function handleCopy() {
    try {
      await navigator.clipboard.writeText(activeTab.code);
      setCopied(true);
      window.setTimeout(() => setCopied(false), 1800);
    } catch {
      setCopied(false);
    }
  }

  return (
    <section id="quickstart" className="chalk-section reveal-section">
      <h2 className="section-heading section-heading--light">
        Install in one command and connect to MCP, Python, or TypeScript
      </h2>
      <p className="section-intro section-intro--light">
        Start with prebuilt zero-compile binaries or <code>npx</code>: no Rust
        compiler, no Z3 installation, and zero cloud accounts required.
        Capability tokens stay stripped from the LLM schema, and API keys stay
        strictly on the host broker.
      </p>

      {/* Zero-Compile 1-Line Install + 15-Second TCB Self-Audit */}
      <div className="chalk-panel">
        <div className="chalk-panel-bar">
          <div
            className="chalk-segmented"
            role="tablist"
            aria-label="Zero-compile install and TCB self-audit options"
          >
            {INSTALL_TABS.map((tab) => (
              <button
                key={tab.id}
                type="button"
                role="tab"
                aria-selected={tab.id === activeInstall.id}
                className="chalk-seg-option"
                onClick={() => {
                  setInstallTabId(tab.id);
                  setInstallCopied(false);
                }}
              >
                {tab.label}
              </button>
            ))}
          </div>

          <button
            type="button"
            className="btn-chalk-secondary"
            onClick={handleCopyInstall}
          >
            {installCopied ? "Copied" : "Copy command"}
          </button>
        </div>

        <div className="chalk-panel-body">
          <p className="chalk-subtitle">{activeInstall.subtitle}</p>
          <pre className="code-obsidian">
            <code>{activeInstall.code}</code>
          </pre>

          <p className="chalk-runtime-note" role="note">
            <strong>Zero Z3 and zero egress at runtime:</strong> Z3 runs
            strictly offline during tool authoring to emit Proof-Carrying Code
            bundles. In production, AXIOM Gate executes solely inside the{" "}
            <code>1,764</code>-line frozen <code>axiom-tcb</code> and{" "}
            <code>wasmi</code> sandbox with <strong>0 runtime Z3 calls</strong>{" "}
            and <strong>0 telemetry bytes</strong>.
          </p>
        </div>
      </div>

      {/* Live 45-Second Real CLI Transcript SVG */}
      <figure className="demo-terminal-figure">
        <figcaption className="demo-terminal-caption">
          <span className="chalk-subheading" style={{ margin: 0 }}>
            Live 45-second CLI proof: Arena 10/10, Zero-Secret memory scan, and
            offline audit verification
          </span>
          <span className="mono chalk-muted-meta">
            Pure SVG · Zero external JS
          </span>
        </figcaption>
        <img
          src="/demo-terminal.svg"
          alt="Animated 45-second AXIOM Gate CLI demo showing over_refund blocked E0201 in 0.9 ms, env_traversal blocked E0712 in 0.3 ms, 0 secret bytes in Wasm memory, and offline Ed25519 audit verification"
          width={960}
          height={520}
          className="demo-terminal-img"
        />
      </figure>

      {/* MCP & SDK Integration Tabs */}
      <div className="chalk-panel">
        <div className="chalk-panel-bar">
          <div
            className="chalk-segmented"
            role="tablist"
            aria-label="MCP and SDK integration targets"
          >
            {QUICKSTART_TABS.map((tab) => (
              <button
                key={tab.id}
                type="button"
                role="tab"
                aria-selected={tab.id === activeTab.id}
                className="chalk-seg-option"
                onClick={() => {
                  setActiveTabId(tab.id);
                  setCopied(false);
                }}
              >
                {tab.label}
              </button>
            ))}
          </div>

          <button
            type="button"
            className="btn-chalk-secondary"
            onClick={handleCopy}
          >
            {copied ? "Copied" : "Copy snippet"}
          </button>
        </div>

        <div className="chalk-panel-body">
          <p className="chalk-subtitle">{activeTab.subtitle}</p>
          <pre className="code-obsidian">
            <code>{activeTab.code}</code>
          </pre>
        </div>
      </div>
    </section>
  );
}
