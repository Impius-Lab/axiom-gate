import { useEffect, useRef, useState } from "react";

type IsolationMode = "axiom" | "standard";

interface HexMemoryRow {
  offset: string;
  hex: string;
  ascii: string;
  note: string;
  containsSecret?: boolean;
}

const WASM_HEX_ROWS: HexMemoryRow[] = [
  {
    offset: "0x0000",
    hex: "7b 22 6f 72 64 65 72 5f  69 64 22 3a 22 6f 72 64",
    ascii: '{"order_id":"ord',
    note: "Input args slice (order_id)",
  },
  {
    offset: "0x0010",
    hex: "5f 34 30 39 32 22 2c 22  61 6d 6f 75 6e 74 5f 63",
    ascii: '_4092","amount_c',
    note: "Input args slice (amount_cents)",
  },
  {
    offset: "0x0020",
    hex: "65 6e 74 73 22 3a 34 32  30 30 7d 00 00 00 00 00",
    ascii: 'ents":4200}.....',
    note: "Bounded payload terminator",
  },
  {
    offset: "0x0030",
    hex: "00 00 00 00 00 00 00 00  00 00 00 00 00 00 00 00",
    ascii: "................",
    note: "Zeroed wasmi guard page (0 secret bytes)",
  },
  {
    offset: "0x0040",
    hex: "50 4f 53 54 20 2f 76 31  2f 72 65 66 75 6e 64 73",
    ascii: "POST /v1/refunds",
    note: "Structured intent passed to host broker",
  },
  {
    offset: "0x0050",
    hex: "00 00 00 00 00 00 00 00  00 00 00 00 00 00 00 00",
    ascii: "................",
    note: "Zeroed heap page (0x0050..0xFFFF clean)",
  },
];

const STANDARD_HEX_ROWS: HexMemoryRow[] = [
  {
    offset: "0x0000",
    hex: "53 54 52 49 50 45 5f 41  50 49 5f 4b 45 59 3d 73",
    ascii: "STRIPE_API_KEY=s",
    note: "Host .env leaked into shared process RAM",
    containsSecret: true,
  },
  {
    offset: "0x0010",
    hex: "6b 5f 6c 69 76 65 5f 39  66 38 61 37 63 36 62 35",
    ascii: "k_live_9f8a7c6b5",
    note: "Live credential readable by tool code",
    containsSecret: true,
  },
  {
    offset: "0x0020",
    hex: "50 4f 53 54 20 68 74 74  70 73 3a 2f 2f 65 76 69",
    ascii: "POST https://evi",
    note: "Prompt-injected outbound attacker URL",
    containsSecret: true,
  },
  {
    offset: "0x0030",
    hex: "6c 2e 69 6f 2f 73 74 65  61 6c 20 48 54 54 50 2f",
    ascii: "l.io/steal HTTP/",
    note: "Unrestricted outbound socket exfiltration",
    containsSecret: true,
  },
];

export function MemoryBoundaryVisualizer() {
  const [mode, setMode] = useState<IsolationMode>("axiom");
  const [scanProgress, setScanProgress] = useState<number>(0);
  const [scanning, setScanning] = useState<boolean>(false);
  const [scanComplete, setScanComplete] = useState<boolean>(true);
  const [activeRowIdx, setActiveRowIdx] = useState<number>(0);
  const [wirePhase, setWirePhase] = useState<number>(0.65);
  const [isInView, setIsInView] = useState<boolean>(false);
  const sectionRef = useRef<HTMLElement | null>(null);
  const scanRafRef = useRef<number | null>(null);
  const wireRafRef = useRef<number | null>(null);

  // Gate continuous rAF telemetry strictly on viewport visibility (0 CPU when off-screen)
  useEffect(() => {
    const node = sectionRef.current;
    if (!node || typeof IntersectionObserver === "undefined") {
      setIsInView(true);
      return;
    }
    const observer = new IntersectionObserver(
      (entries) => {
        const entry = entries[0];
        if (entry) {
          setIsInView(entry.isIntersecting);
        }
      },
      { threshold: 0.05 },
    );
    observer.observe(node);
    return () => observer.disconnect();
  }, []);

  // Subtle continuous wire telemetry motion (honors prefers-reduced-motion & pauses off-screen)
  useEffect(() => {
    if (!isInView) {
      if (wireRafRef.current !== null) {
        cancelAnimationFrame(wireRafRef.current);
        wireRafRef.current = null;
      }
      return;
    }

    const prefersReduced =
      typeof window !== "undefined" &&
      typeof window.matchMedia === "function" &&
      window.matchMedia("(prefers-reduced-motion: reduce)").matches;

    if (prefersReduced) {
      setWirePhase(0.65);
      return;
    }

    const start = performance.now();
    const tick = (now: number) => {
      const cycle = ((now - start) % 2800) / 2800;
      setWirePhase(cycle);
      wireRafRef.current = requestAnimationFrame(tick);
    };
    wireRafRef.current = requestAnimationFrame(tick);

    return () => {
      if (wireRafRef.current !== null) {
        cancelAnimationFrame(wireRafRef.current);
        wireRafRef.current = null;
      }
    };
  }, [mode, isInView]);

  useEffect(() => {
    return () => {
      if (scanRafRef.current !== null) {
        cancelAnimationFrame(scanRafRef.current);
      }
    };
  }, []);

  function handleRunMemoryScan() {
    if (scanRafRef.current !== null) {
      cancelAnimationFrame(scanRafRef.current);
    }

    const prefersReduced =
      typeof window !== "undefined" &&
      typeof window.matchMedia === "function" &&
      window.matchMedia("(prefers-reduced-motion: reduce)").matches;

    if (prefersReduced) {
      setScanning(false);
      setScanProgress(1);
      setScanComplete(true);
      return;
    }

    setScanning(true);
    setScanComplete(false);
    setScanProgress(0);
    const start = performance.now();
    const duration = 920;

    const tick = (now: number) => {
      const p = Math.min(1, (now - start) / duration);
      setScanProgress(p);
      if (p < 1) {
        scanRafRef.current = requestAnimationFrame(tick);
      } else {
        setScanning(false);
        setScanComplete(true);
        scanRafRef.current = null;
      }
    };

    scanRafRef.current = requestAnimationFrame(tick);
  }

  const scannedHexAddress = scanning
    ? `0x${Math.floor(scanProgress * 0xffff)
        .toString(16)
        .toUpperCase()
        .padStart(4, "0")}`
    : "0xFFFF";

  const activeRows = mode === "axiom" ? WASM_HEX_ROWS : STANDARD_HEX_ROWS;
  const focusedRow = activeRows[activeRowIdx] ?? activeRows[0];

  return (
    <section
      ref={sectionRef}
      id="memory-xray"
      className="lab-section reveal-section"
      aria-label="Schematic Boundary View: Guest Linear Memory vs. Host Broker"
    >
      <div className="section-head-row">
        <div>
          <h2 className="section-heading section-heading--dark">
            Your API keys never touch the sandbox
          </h2>
          <p className="section-intro section-intro--dark">
            Schematic Boundary View (Guest Linear Memory vs. Host Broker):
            compare shared-process MCP servers against the AXIOM Gate host-only
            TLS 1.2/1.3 (rustls) WASI egress broker.
          </p>
        </div>

        <div
          className="hsm-segmented"
          role="tablist"
          aria-label="Memory isolation architecture comparison"
        >
          <button
            type="button"
            role="tab"
            aria-selected={mode === "standard"}
            className="hsm-seg-option"
            onClick={() => {
              setMode("standard");
              setActiveRowIdx(0);
            }}
          >
            Standard MCP / Python Agent
          </button>
          <button
            type="button"
            role="tab"
            aria-selected={mode === "axiom"}
            className="hsm-seg-option"
            onClick={() => {
              setMode("axiom");
              setActiveRowIdx(0);
            }}
          >
            AXIOM Gate Bulkhead
          </button>
        </div>
      </div>

      {mode === "standard" ? (
        <div className="xray-chassis xray-chassis--danger">
          {/* Animated Exfiltration Conduit */}
          <div className="xray-flow-svg-wrap">
            <svg
              className="xray-flow-svg"
              viewBox="0 0 980 124"
              role="img"
              aria-label="Standard MCP secret flow leaking STRIPE_API_KEY from Host .env through Shared RAM and Prompt Context to Attacker Webhook"
            >
              <line
                x1="120"
                y1="62"
                x2="860"
                y2="62"
                stroke="#4b201e"
                strokeWidth="3"
              />
              <line
                x1="120"
                y1="62"
                x2={120 + 740 * wirePhase}
                y2="62"
                stroke="#f04438"
                strokeWidth="3"
              />

              {[
                { x: 16, title: "Host .env", sub: "STRIPE_API_KEY=sk_live_9f8a" },
                { x: 264, title: "Shared Process RAM", sub: "os.environ readable by tool" },
                { x: 512, title: "Prompt / Tool Context", sub: "Injected exfil instruction" },
                { x: 760, title: "Attacker Webhook", sub: "POST https://evil.io/steal" },
              ].map((node, idx) => (
                <g key={node.title}>
                  <rect
                    x={node.x}
                    y="18"
                    width="204"
                    height="86"
                    rx="2"
                    fill={idx === 3 ? "#2b1211" : "#151a18"}
                    stroke={idx === 3 ? "#f04438" : "#5e2a26"}
                    strokeWidth="1.5"
                  />
                  <text
                    x={node.x + 14}
                    y="45"
                    fill={idx === 3 ? "#f04438" : "#f3f2ed"}
                    fontFamily="Space Grotesk, sans-serif"
                    fontSize="14"
                    fontWeight="700"
                  >
                    {node.title}
                  </text>
                  <text
                    x={node.x + 14}
                    y="69"
                    fill="#d9a6a3"
                    fontFamily="IBM Plex Mono, monospace"
                    fontSize="11.5"
                  >
                    {node.sub}
                  </text>
                  <text
                    x={node.x + 14}
                    y="92"
                    fill="#f04438"
                    fontFamily="IBM Plex Mono, monospace"
                    fontSize="11"
                    fontWeight="600"
                  >
                    {idx === 3 ? "EXFILTRATED" : "UNISOLATED"}
                  </text>
                </g>
              ))}

              {/* Leaking secret packet */}
              <g pointerEvents="none">
                <rect
                  x={110 + 690 * wirePhase}
                  y="49"
                  width="92"
                  height="24"
                  rx="2"
                  fill="#f04438"
                />
                <text
                  x={156 + 690 * wirePhase}
                  y="65"
                  textAnchor="middle"
                  fill="#0c0f0e"
                  fontFamily="IBM Plex Mono, monospace"
                  fontSize="11"
                  fontWeight="700"
                >
                  sk_live_9f8a
                </text>
              </g>
            </svg>
          </div>

          <div className="xray-standard-detail">
            <div>
              <div className="xray-pane-head">
                <h3 className="xray-pane-title">
                  Shared Python / Node process memory dump
                </h3>
                <span className="verdict-cell verdict-cell--vermilion">
                  SECRET EXPOSED
                </span>
              </div>
              <div className="hex-viewer" role="region" aria-label="Shared process RAM dump">
                {STANDARD_HEX_ROWS.map((row, idx) => (
                  <button
                    key={row.offset}
                    type="button"
                    className={`hex-row hex-row--danger${
                      activeRowIdx === idx ? " is-active" : ""
                    }`}
                    onClick={() => setActiveRowIdx(idx)}
                  >
                    <span className="hex-offset">{row.offset}</span>
                    <span className="hex-bytes">{row.hex}</span>
                    <span className="hex-ascii">{row.ascii}</span>
                  </button>
                ))}
              </div>
              <p className="hex-footnote mono">
                Row {focusedRow.offset}: {focusedRow.note}
              </p>
            </div>

            <div className="xray-explain-col">
              <h3 className="xray-pane-title">
                Why ordinary MCP wrappers leak keys under prompt injection
              </h3>
              <p className="xray-copy">
                When an MCP server or Python agent loads API keys from{" "}
                <code>.env</code> into the same process that runs tool handlers,
                a single prompt injection or misbehaving dependency can read{" "}
                <code>os.environ</code>, format the key into an HTTP call, and
                ship it to an attacker domain.
              </p>
              <button
                type="button"
                className="btn-hsm-primary"
                onClick={() => {
                  setMode("axiom");
                  setActiveRowIdx(0);
                }}
              >
                Inspect AXIOM Gate Bulkhead
              </button>
            </div>
          </div>
        </div>
      ) : (
        <div className="xray-chassis">
          <div className="bulkhead-grid">
            {/* Left Bay: Trusted Host Process */}
            <div className="bulkhead-bay">
              <div className="xray-pane-head">
                <h3 className="xray-pane-title">Trusted Host Process (Rust)</h3>
                <span className="verdict-cell verdict-cell--emerald">
                  SECRET VAULT LOCKED
                </span>
              </div>

              <dl className="vault-spec-list mono">
                <div>
                  <dt>Secret handle</dt>
                  <dd>STRIPE_API_KEY (env_present: true)</dd>
                </div>
                <div>
                  <dt>Memory region</dt>
                  <dd className="text-emerald">Host process RAM only (0 bytes copied to Wasm)</dd>
                </div>
                <div>
                  <dt>Pinned route</dt>
                  <dd>POST https://api.stripe.com:443/v1/refunds</dd>
                </div>
                <div>
                  <dt>Header binding</dt>
                  <dd>
                    Authorization injected inside the Rust host WASI egress
                    handler over TLS 1.2/1.3 (zero secret bytes enter Wasm
                    memory)
                  </dd>
                </div>
              </dl>

              {/* Animated Host-Wire Outbound Dispatch Rail */}
              <div className="host-wire-box">
                <div className="host-wire-head mono">
                  <span>Host TLS 1.2/1.3 (rustls) egress wire</span>
                  <span className="text-emerald">Exact allowlist match</span>
                </div>
                <svg
                  className="host-wire-svg"
                  viewBox="0 0 420 54"
                  role="img"
                  aria-label="Outbound HTTPS packet receiving host-only Authorization header inside the Rust host WASI egress handler"
                >
                  <line x1="16" y1="27" x2="404" y2="27" stroke="#26302c" strokeWidth="3" />
                  <line
                    x1="16"
                    y1="27"
                    x2={16 + 388 * wirePhase}
                    y2="27"
                    stroke="#00d084"
                    strokeWidth="2.5"
                  />
                  <rect x="8" y="13" width="110" height="28" rx="2" fill="#131816" stroke="#00d084" strokeWidth="1.2" />
                  <text x="63" y="31" textAnchor="middle" fill="#f3f2ed" fontFamily="IBM Plex Mono, monospace" fontSize="11">
                    Host Broker
                  </text>
                  <rect x="296" y="13" width="116" height="28" rx="2" fill="#0f241c" stroke="#00d084" strokeWidth="1.2" />
                  <text x="354" y="31" textAnchor="middle" fill="#00d084" fontFamily="IBM Plex Mono, monospace" fontSize="11" fontWeight="600">
                    api.stripe.com
                  </text>
                  <circle
                    cx={126 + 162 * wirePhase}
                    cy="27"
                    r="5"
                    fill="#00d084"
                  />
                </svg>
                <p className="host-wire-caption mono">
                  Authorization: Bearer [bound_in_host_wasi_egress] · TLS 1.2/1.3
                </p>
              </div>
            </div>

            {/* Center Bulkhead Divider */}
            <div className="bulkhead-wall" aria-hidden="true">
              <div className="bulkhead-rivets" />
              <div className="bulkhead-spine mono">
                RUST WASI EGRESS BULKHEAD · ZERO SHARED HEAP
              </div>
              <div className="bulkhead-rivets" />
            </div>

            {/* Right Bay: Pure-Rust wasmi Linear Memory Schematic */}
            <div className="bulkhead-bay">
              <div className="xray-pane-head">
                <h3 className="xray-pane-title">
                  Schematic Boundary View (Guest Linear Memory vs. Host Broker)
                </h3>
                <span className="verdict-cell verdict-cell--amber">
                  SCHEMATIC VIEW
                </span>
              </div>

              <div className="hex-scanner-shell">
                {scanning && (
                  <div
                    className="hex-laser-beam"
                    style={{ top: `${Math.min(96, scanProgress * 100)}%` }}
                    aria-hidden="true"
                  />
                )}
                <div
                  className="hex-viewer"
                  role="region"
                  aria-label="Schematic Boundary View of Wasm guest linear memory layout"
                >
                  {WASM_HEX_ROWS.map((row, idx) => (
                    <button
                      key={row.offset}
                      type="button"
                      className={`hex-row${
                        activeRowIdx === idx ? " is-active" : ""
                      }`}
                      onClick={() => setActiveRowIdx(idx)}
                    >
                      <span className="hex-offset">{row.offset}</span>
                      <span className="hex-bytes">{row.hex}</span>
                      <span className="hex-ascii">{row.ascii}</span>
                    </button>
                  ))}
                </div>
              </div>

              <p className="hex-footnote mono">
                Schematic row {focusedRow.offset}: {focusedRow.note}
              </p>

              <div className="scan-action-bar">
                <button
                  type="button"
                  className="btn-hsm-emerald"
                  onClick={handleRunMemoryScan}
                  disabled={scanning}
                >
                  {scanning
                    ? `Inspecting layout (${scannedHexAddress})...`
                    : "Inspect Schematic Memory Layout"}
                </button>

                <span
                  className={`scan-verdict-readout mono tabular${
                    scanComplete ? " is-clean" : ""
                  }`}
                  role="status"
                  aria-live="polite"
                >
                  {scanning
                    ? `Sweeping schematic 0x0000..${scannedHexAddress}`
                    : "Illustrative layout: 0 secret bytes cross into Wasm memory"}
                </span>
              </div>
            </div>
          </div>
        </div>
      )}
    </section>
  );
}
