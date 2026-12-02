import { useEffect, useRef, useState } from "react";
import {
  HERO_TRACE_SCENARIOS,
  SIX_LOCK_STAGES,
  type AttackVerdictTone,
  type HeroTraceScenario,
} from "../data/siteData";

interface SixLockSchematicProps {
  /** Enables the integrated 6-scenario interactive bezel switcher (used in the Hero stage). */
  interactiveScenarios?: boolean;
  /** Controlled trace mode (used inside the Red-Team Workbench). */
  blockedLock?: number | null;
  verdict?: "ALLOWED" | "BLOCKED" | null;
  verdictTone?: AttackVerdictTone;
  verdictLabel?: string;
  diagnosticCode?: string;
  payloadPreview?: string;
  summaryText?: string;
  totalLatencyLabel?: string;
  traceKey?: number;
  compact?: boolean;
}

const BOX_W = 132;
const BOX_H = 92;
const GAP = 22;
const START_X = 16;
const TOP_Y = 46;
const RAIL_Y = TOP_Y + BOX_H / 2;
const TOTAL_W =
  START_X * 2 +
  SIX_LOCK_STAGES.length * BOX_W +
  (SIX_LOCK_STAGES.length - 1) * GAP;

function centerX(idx: number): number {
  return START_X + idx * (BOX_W + GAP) + BOX_W / 2;
}

function easeOutCubic(t: number): number {
  return 1 - Math.pow(1 - t, 3);
}

export function SixLockSchematic({
  interactiveScenarios = false,
  blockedLock = null,
  verdict = null,
  verdictTone = "proof",
  verdictLabel,
  diagnosticCode,
  payloadPreview,
  summaryText,
  totalLatencyLabel,
  traceKey = 0,
  compact = false,
}: SixLockSchematicProps) {
  // Hero defaults to "Injected $5,000 refund" so visitors immediately witness the Lock 4 blast-door slam
  const [heroScenarioId, setHeroScenarioId] = useState<string>(
    HERO_TRACE_SCENARIOS[1].id,
  );
  const [replayNonce, setReplayNonce] = useState<number>(0);
  const [inspectedStageId, setInspectedStageId] = useState<number | null>(null);
  const [progress, setProgress] = useState<number>(0);
  const rafRef = useRef<number | null>(null);

  const heroScenario: HeroTraceScenario =
    HERO_TRACE_SCENARIOS.find((s) => s.id === heroScenarioId) ??
    HERO_TRACE_SCENARIOS[0];

  const activeBlockedLock = interactiveScenarios
    ? heroScenario.blockedLock
    : blockedLock;
  const activeVerdict: "ALLOWED" | "BLOCKED" | null = interactiveScenarios
    ? heroScenario.verdict
    : verdict;
  const activeTone: AttackVerdictTone = interactiveScenarios
    ? heroScenario.verdictTone
    : verdictTone;
  const activeErrorCode = interactiveScenarios
    ? heroScenario.errorCode
    : diagnosticCode ?? "";
  const activeVerdictBadge = interactiveScenarios
    ? heroScenario.verdictBadge
    : verdictLabel ?? (activeVerdict === "ALLOWED" ? "ALLOWED & SIGNED" : "STAGED");
  const activePayload = interactiveScenarios
    ? heroScenario.payloadPreview
    : payloadPreview;
  const activeSummary = interactiveScenarios
    ? heroScenario.summary
    : summaryText;
  const activeLatency = interactiveScenarios
    ? heroScenario.totalLatencyLabel
    : totalLatencyLabel;

  const animationSeed = interactiveScenarios
    ? `${heroScenarioId}-${replayNonce}`
    : `${traceKey}-${activeVerdict ?? "idle"}-${activeBlockedLock ?? "ok"}`;

  // Run smooth 1.2s requestAnimationFrame packet transit on every scenario selection or replay
  useEffect(() => {
    if (rafRef.current !== null) {
      cancelAnimationFrame(rafRef.current);
      rafRef.current = null;
    }

    if (activeVerdict === null) {
      setProgress(0);
      return;
    }

    const prefersReduced =
      typeof window !== "undefined" &&
      typeof window.matchMedia === "function" &&
      window.matchMedia("(prefers-reduced-motion: reduce)").matches;

    if (prefersReduced) {
      setProgress(1);
      return;
    }

    const durationMs = 1050;
    let startTs: number | null = null;
    setProgress(0.02);

    const tick = (now: number) => {
      if (startTs === null) {
        startTs = now;
      }
      const raw = Math.min(1, (now - startTs) / durationMs);
      setProgress(raw);
      if (raw < 1) {
        rafRef.current = requestAnimationFrame(tick);
      } else {
        rafRef.current = null;
      }
    };

    rafRef.current = requestAnimationFrame(tick);

    return () => {
      if (rafRef.current !== null) {
        cancelAnimationFrame(rafRef.current);
        rafRef.current = null;
      }
    };
  }, [animationSeed, activeVerdict]);

  // Compute live packet position, blast-door slam progress, shockwave ring, and audit return pulse
  const isBlocked = activeVerdict === "BLOCKED" && activeBlockedLock !== null;
  const isAllowed = activeVerdict === "ALLOWED";
  const stopIdx = isBlocked ? activeBlockedLock : 6;

  // Phase split for blocked traces:
  // 0.00 -> 0.70 : packet transits from stage 0 to blocking lock B
  // 0.70 -> 0.84 : blast door slams shut + shockwave radiates
  // 0.78 -> 1.00 : audit bypass telemetry routes down to Lock 6
  const transitPhase = isBlocked
    ? Math.min(1, progress / 0.7)
    : isAllowed
      ? progress
      : 0;

  const easedTransit = easeOutCubic(transitPhase);
  const packetX =
    activeVerdict === null
      ? centerX(0)
      : centerX(0) + (centerX(stopIdx) - centerX(0)) * easedTransit;

  const impactHit = isBlocked && progress >= 0.7;
  const shutterDrop = impactHit
    ? Math.min(1, easeOutCubic((progress - 0.7) / 0.14))
    : 0;
  const shockwavePhase = impactHit
    ? Math.min(1, (progress - 0.7) / 0.28)
    : 0;
  const auditBypassPhase =
    isBlocked && activeBlockedLock !== null && activeBlockedLock < 6 && progress >= 0.78
      ? Math.min(1, easeOutCubic((progress - 0.78) / 0.22))
      : 0;

  // Compute bypassed audit dot coordinates along the lower return conduit
  const bypassStartX = isBlocked && activeBlockedLock !== null ? centerX(activeBlockedLock) : centerX(1);
  const bypassEndX = centerX(6);
  const bypassY = 178;
  const bypassPacketX =
    bypassStartX + (bypassEndX - bypassStartX) * auditBypassPhase;

  // Determine which lock chamber is displayed in the bottom inspector bar
  const defaultFocusId =
    inspectedStageId !== null
      ? inspectedStageId
      : isBlocked && activeBlockedLock !== null
        ? activeBlockedLock
        : isAllowed
          ? 6
          : 2;

  const activeStage =
    SIX_LOCK_STAGES.find((s) => s.id === defaultFocusId) ?? SIX_LOCK_STAGES[2];

  function getStageVisualState(
    id: number,
  ): "idle" | "active-pass" | "blocked-proof" | "blocked-cap" | "receipt-sealed" {
    if (activeVerdict === null) return "idle";
    if (id === 0) return "idle";

    if (isAllowed) {
      const threshold = id / 6;
      if (easedTransit >= threshold - 0.04) {
        return id === 6 ? "receipt-sealed" : "active-pass";
      }
      return "idle";
    }

    if (isBlocked && activeBlockedLock !== null) {
      if (id < activeBlockedLock) {
        const threshold = id / activeBlockedLock;
        return easedTransit >= threshold - 0.05 ? "active-pass" : "idle";
      }
      if (id === activeBlockedLock) {
        if (!impactHit) return "idle";
        return activeTone === "capability" ? "blocked-cap" : "blocked-proof";
      }
      if (id === 6 && auditBypassPhase >= 0.92) {
        return "receipt-sealed";
      }
    }
    return "idle";
  }

  function handleSelectHeroScenario(id: string) {
    setHeroScenarioId(id);
    setInspectedStageId(null);
    setReplayNonce((n) => n + 1);
  }

  const impactColor = activeTone === "capability" ? "#f5a524" : "#f04438";

  return (
    <div
      className={`interlock-bench${compact ? " is-compact" : ""}`}
      aria-label="AXIOM Gate 6-Lock Fail-Closed Execution Interlock"
    >
      {interactiveScenarios && (
        <div className="interlock-bezel-bar">
          <div
            className="hsm-segmented"
            role="radiogroup"
            aria-label="Simulated execution interlock trace scenarios"
          >
            {HERO_TRACE_SCENARIOS.map((sc) => (
              <button
                key={sc.id}
                type="button"
                role="radio"
                aria-checked={sc.id === heroScenario.id}
                className="hsm-seg-option"
                onClick={() => handleSelectHeroScenario(sc.id)}
              >
                {sc.label}
              </button>
            ))}
          </div>

          <button
            type="button"
            className="btn-replay"
            onClick={() => setReplayNonce((n) => n + 1)}
          >
            Replay trace
          </button>
        </div>
      )}

      {/* Telemetry readout strip above the conduit */}
      <div className="interlock-telemetry-bar">
        <div className="interlock-payload-line mono">
          <span className="telemetry-key">Tool:</span>{" "}
          <span className="telemetry-val">
            {interactiveScenarios ? heroScenario.toolName : "live_workbench"}
          </span>
          {activePayload && (
            <>
              <span className="telemetry-sep">/</span>
              <span className="telemetry-payload">{activePayload}</span>
            </>
          )}
        </div>

        <div className="interlock-status-group tabular">
          {activeLatency && (
            <span className="telemetry-latency mono">{activeLatency}</span>
          )}
          <span
            className={`verdict-cell ${
              activeVerdict === "ALLOWED"
                ? "verdict-cell--emerald"
                : activeVerdict === "BLOCKED"
                  ? activeTone === "capability"
                    ? "verdict-cell--amber"
                    : "verdict-cell--vermilion"
                  : "verdict-cell--muted"
            }`}
          >
            {activeVerdictBadge}
          </span>
        </div>
      </div>

      {/* Animated SVG Execution Conduit */}
      <div className="interlock-svg-wrap">
        <svg
          className="interlock-svg"
          viewBox={`0 0 ${TOTAL_W} 208`}
          role="img"
          aria-label="Animated 6-lock fail-closed software security conduit from Untrusted AI through Signed Policy, Frozen TCB, Hash Pin, Schema and Rate Limit, Wasm and Secret Broker, and Signed Receipt"
        >
          <defs>
            <pattern
              id="blast-chevrons-red"
              width="12"
              height="12"
              patternUnits="userSpaceOnUse"
              patternTransform="rotate(45)"
            >
              <rect width="12" height="12" fill="#3a1210" />
              <rect width="5" height="12" fill="#f04438" fillOpacity="0.42" />
            </pattern>
            <pattern
              id="blast-chevrons-amber"
              width="12"
              height="12"
              patternUnits="userSpaceOnUse"
              patternTransform="rotate(45)"
            >
              <rect width="12" height="12" fill="#33220a" />
              <rect width="5" height="12" fill="#f5a524" fillOpacity="0.42" />
            </pattern>
          </defs>

          {/* Subtle machined conduit track behind nodes */}
          <line
            x1={centerX(0)}
            y1={RAIL_Y}
            x2={centerX(6)}
            y2={RAIL_Y}
            stroke="#26302c"
            strokeWidth="4"
          />

          {/* Energized conduit segment up to live packet position */}
          {activeVerdict !== null && (
            <line
              x1={centerX(0)}
              y1={RAIL_Y}
              x2={packetX}
              y2={RAIL_Y}
              stroke={impactHit ? impactColor : "#00d084"}
              strokeWidth="3.2"
            />
          )}

          {/* Directional inter-stage arrows */}
          {SIX_LOCK_STAGES.slice(0, -1).map((stage, idx) => {
            const x1 = START_X + idx * (BOX_W + GAP) + BOX_W;
            const x2 = x1 + GAP;
            const reached =
              activeVerdict !== null && packetX >= x1 + GAP * 0.5;
            const beyondBlock =
              isBlocked && activeBlockedLock !== null && idx + 1 > activeBlockedLock;
            const color = beyondBlock
              ? "#26302c"
              : reached
                ? idx + 1 === activeBlockedLock && impactHit
                  ? impactColor
                  : "#00d084"
                : "#394842";
            return (
              <g key={`conduit-${stage.id}`}>
                <line
                  x1={x1}
                  y1={RAIL_Y}
                  x2={x2 - 5}
                  y2={RAIL_Y}
                  stroke={color}
                  strokeWidth={reached && !beyondBlock ? "2.4" : "1.5"}
                  strokeDasharray={beyondBlock ? "4 3" : undefined}
                />
                <polygon
                  points={`${x2},${RAIL_Y} ${x2 - 6.5},${RAIL_Y - 4} ${x2 - 6.5},${RAIL_Y + 4}`}
                  fill={color}
                />
              </g>
            );
          })}

          {/* Audit Bypass Conduit when a lock slams shut before Lock 6 */}
          {isBlocked && activeBlockedLock !== null && activeBlockedLock < 6 && (
            <g opacity={impactHit ? 1 : 0.25}>
              <path
                d={`M ${bypassStartX} ${TOP_Y + BOX_H} L ${bypassStartX} ${bypassY} L ${bypassEndX} ${bypassY} L ${bypassEndX} ${TOP_Y + BOX_H + 5}`}
                fill="none"
                stroke="#00d084"
                strokeOpacity={auditBypassPhase > 0 ? 0.9 : 0.35}
                strokeWidth="1.8"
                strokeDasharray="6 4"
              />
              <polygon
                points={`${bypassEndX},${TOP_Y + BOX_H + 1} ${bypassEndX - 5},${TOP_Y + BOX_H + 9} ${bypassEndX + 5},${TOP_Y + BOX_H + 9}`}
                fill="#00d084"
                fillOpacity={auditBypassPhase > 0.85 ? 1 : 0.4}
              />
              {auditBypassPhase > 0 && auditBypassPhase < 1 && (
                <circle
                  cx={bypassPacketX}
                  cy={bypassY}
                  r="4.5"
                  fill="#00d084"
                />
              )}
              <text
                x={(bypassStartX + bypassEndX) / 2}
                y="196"
                textAnchor="middle"
                fill="#00d084"
                fontFamily="IBM Plex Mono, monospace"
                fontSize="12"
                fontWeight="600"
              >
                FAIL-CLOSED RECEIPT SEALED AT LOCK 6 ({activeErrorCode})
              </text>
            </g>
          )}

          {/* 7 Fail-Closed Execution Stages */}
          {SIX_LOCK_STAGES.map((stage, idx) => {
            const x = START_X + idx * (BOX_W + GAP);
            const state = getStageVisualState(stage.id);
            const isInspected = defaultFocusId === stage.id;
            const isImpactChamber =
              isBlocked && activeBlockedLock === stage.id && impactHit;

            let bodyFill = "#131816";
            let borderStroke = isInspected ? "#f3f2ed" : "#26302c";
            let strokeW = isInspected ? 2 : 1.25;
            let headerFill = "#19201d";
            let headerText = "#f3f2ed";
            let topTag = stage.id === 0 ? "INGRESS" : `LOCK ${stage.id}`;
            let topTagColor = "#9ba7a2";
            let glyphColor = "#9ba7a2";

            if (state === "active-pass") {
              bodyFill = "#0f221b";
              borderStroke = "#00d084";
              strokeW = isInspected ? 2.4 : 1.75;
              headerFill = "#0b3d2b";
              headerText = "#f3f2ed";
              topTag = "LATCHED";
              topTagColor = "#00d084";
              glyphColor = "#00d084";
            } else if (state === "receipt-sealed") {
              bodyFill = "#0f241c";
              borderStroke = "#00d084";
              strokeW = 2.2;
              headerFill = "#00d084";
              headerText = "#0c0f0e";
              topTag = "SEALED";
              topTagColor = "#00d084";
              glyphColor = "#00d084";
            } else if (state === "blocked-proof") {
              bodyFill = "#291211";
              borderStroke = "#f04438";
              strokeW = 2.4;
              headerFill = "#f04438";
              headerText = "#0c0f0e";
              topTag = activeErrorCode || "BLOCKED";
              topTagColor = "#f04438";
              glyphColor = "#f04438";
            } else if (state === "blocked-cap") {
              bodyFill = "#291d0c";
              borderStroke = "#f5a524";
              strokeW = 2.4;
              headerFill = "#f5a524";
              headerText = "#0c0f0e";
              topTag = activeErrorCode || "JAILED";
              topTagColor = "#f5a524";
              glyphColor = "#f5a524";
            }

            return (
              <g
                key={stage.id}
                className="interlock-chamber"
                role="button"
                tabIndex={0}
                aria-label={`Inspect ${stage.fullTitle} (${stage.latency})`}
                onClick={() => setInspectedStageId(stage.id)}
                onKeyDown={(e) => {
                  if (e.key === "Enter" || e.key === " ") {
                    e.preventDefault();
                    setInspectedStageId(stage.id);
                  }
                }}
              >
                {/* Top chamber status readout */}
                <text
                  x={x + BOX_W / 2}
                  y={TOP_Y - 12}
                  textAnchor="middle"
                  fill={topTagColor}
                  fontFamily="IBM Plex Mono, monospace"
                  fontSize="12"
                  fontWeight="600"
                >
                  {topTag}
                </text>

                {/* Chamber housing */}
                <rect
                  x={x}
                  y={TOP_Y}
                  width={BOX_W}
                  height={BOX_H}
                  rx="2"
                  fill={bodyFill}
                  stroke={borderStroke}
                  strokeWidth={strokeW}
                />

                {/* Chamber header plate */}
                <rect
                  x={x + 0.5}
                  y={TOP_Y + 0.5}
                  width={BOX_W - 1}
                  height="25"
                  rx="1"
                  fill={headerFill}
                />
                <text
                  x={x + BOX_W / 2}
                  y={TOP_Y + 17.5}
                  textAnchor="middle"
                  fill={headerText}
                  fontFamily="Space Grotesk, sans-serif"
                  fontSize="12.5"
                  fontWeight="700"
                >
                  {stage.shortTitle}
                </text>

                {/* Physical Blast-Door Shutter Slamming Down on Rejected Chamber */}
                {isImpactChamber && shutterDrop > 0 && (
                  <g>
                    <rect
                      x={x + 1.5}
                      y={TOP_Y + 26}
                      width={BOX_W - 3}
                      height={(BOX_H - 28) * shutterDrop}
                      fill={
                        activeTone === "capability"
                          ? "url(#blast-chevrons-amber)"
                          : "url(#blast-chevrons-red)"
                      }
                    />
                    <line
                      x1={x + 1.5}
                      y1={TOP_Y + 26 + (BOX_H - 28) * shutterDrop}
                      x2={x + BOX_W - 1.5}
                      y2={TOP_Y + 26 + (BOX_H - 28) * shutterDrop}
                      stroke={impactColor}
                      strokeWidth="3"
                    />
                  </g>
                )}

                {/* Chamber vector glyph */}
                {stage.id === 0 ? (
                  <g transform={`translate(${x + BOX_W / 2 - 10}, ${TOP_Y + 35})`}>
                    <rect
                      x="1"
                      y="2"
                      width="18"
                      height="14"
                      rx="1"
                      fill="none"
                      stroke={glyphColor}
                      strokeWidth="1.6"
                    />
                    <line x1="5" y1="7" x2="15" y2="7" stroke={glyphColor} strokeWidth="1.6" />
                    <line x1="5" y1="11" x2="11" y2="11" stroke={glyphColor} strokeWidth="1.6" />
                  </g>
                ) : stage.id === 6 ? (
                  <g transform={`translate(${x + BOX_W / 2 - 10}, ${TOP_Y + 34})`}>
                    <circle
                      cx="10"
                      cy="10"
                      r="8"
                      fill="none"
                      stroke={glyphColor}
                      strokeWidth="1.6"
                    />
                    <path
                      d="M6.2 10.2 L8.8 12.8 L14 7.4"
                      fill="none"
                      stroke={glyphColor}
                      strokeWidth="1.8"
                    />
                  </g>
                ) : (
                  <g transform={`translate(${x + BOX_W / 2 - 9}, ${TOP_Y + 34})`}>
                    <path
                      d="M4.5 9 V6 A4.5 4.5 0 0 1 13.5 6 V9"
                      fill="none"
                      stroke={isImpactChamber ? "#f3f2ed" : glyphColor}
                      strokeWidth="1.6"
                    />
                    <rect
                      x="2"
                      y="9"
                      width="14"
                      height="10"
                      rx="1"
                      fill={isImpactChamber ? impactColor : "none"}
                      fillOpacity={isImpactChamber ? 0.35 : 0}
                      stroke={isImpactChamber ? "#f3f2ed" : glyphColor}
                      strokeWidth="1.6"
                    />
                  </g>
                )}

                {/* Micro-timing readout */}
                <text
                  x={x + BOX_W / 2}
                  y={TOP_Y + 79}
                  textAnchor="middle"
                  fill={isImpactChamber ? "#f3f2ed" : "#9ba7a2"}
                  fontFamily="IBM Plex Mono, monospace"
                  fontSize="12"
                  fontWeight={isImpactChamber ? "600" : "400"}
                >
                  {isImpactChamber ? "SLAMMED" : stage.latency}
                </text>

                {/* Non-layout-shifting SVG shockwave ring on impact */}
                {isImpactChamber && shockwavePhase > 0 && shockwavePhase < 1 && (
                  <circle
                    cx={x + BOX_W / 2}
                    cy={RAIL_Y}
                    r={14 + shockwavePhase * 42}
                    fill="none"
                    stroke={impactColor}
                    strokeWidth={2.5 * (1 - shockwavePhase)}
                    opacity={1 - shockwavePhase}
                    pointerEvents="none"
                  />
                )}
              </g>
            );
          })}

          {/* Traveling Data Packet */}
          {activeVerdict !== null && (
            <g pointerEvents="none">
              <circle
                cx={packetX}
                cy={RAIL_Y}
                r={impactHit ? 7 : 8.5}
                fill={impactHit ? impactColor : "#00d084"}
                fillOpacity="0.25"
              />
              <circle
                cx={packetX}
                cy={RAIL_Y}
                r="4.5"
                fill={impactHit ? impactColor : "#00d084"}
                stroke="#0c0f0e"
                strokeWidth="1.5"
              />
            </g>
          )}
        </svg>
      </div>

      {/* Machined Chamber Readout Inspector */}
      <div className="interlock-inspector">
        <div className="inspector-primary">
          <div className="inspector-heading-row">
            <h3 className="inspector-title">{activeStage.fullTitle}</h3>
            <span className="inspector-timing mono tabular">
              {activeStage.latency} · {activeStage.errorCode}
            </span>
          </div>
          <p className="inspector-guarantee">
            {inspectedStageId === null && activeSummary
              ? activeSummary
              : activeStage.guarantee}
          </p>
        </div>

        <div className="inspector-code-col">
          <span className="inspector-code-label">Enforced check</span>
          <code className="inspector-code-line">
            {activeStage.enforcementLine}
          </code>
        </div>
      </div>
    </div>
  );
}
