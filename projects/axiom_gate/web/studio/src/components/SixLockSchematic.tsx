import { useState } from "react";
import { formatInt } from "../lib/format";
import { SIX_LOCK_STAGES } from "../lib/locks";

export interface SixLockSchematicProps {
  /** Lock number (1..6) that blocked the call, or null if idle/allowed. */
  blockedLock?: number | null;
  /** Live execution verdict ("BLOCKED" | "ALLOWED" | null). */
  verdict?: string | null;
  /** Exact diagnostic code emitted by the blocking lock (e.g. E0726). */
  diagnosticCode?: string | null;
  /** Total execution duration in milliseconds. */
  execMs?: number | null;
  /** Frozen TCB verification duration in microseconds. */
  tcbVerifyUs?: number | null;
  /** Frozen TCB line count reported by /api/health. */
  tcbLoc?: number;
  /** Active scenario or tool subtitle. */
  contextLabel?: string | null;
}

type NodeVisualStatus =
  | "neutral"
  | "passed"
  | "stopped"
  | "receipt-logged"
  | "skipped";

export function SixLockSchematic({
  blockedLock = null,
  verdict = null,
  diagnosticCode = null,
  execMs = null,
  tcbVerifyUs = null,
  tcbLoc = 1764,
  contextLabel = null,
}: SixLockSchematicProps) {
  const [selectedStageId, setSelectedStageId] = useState<number>(2);

  const isAllowed =
    verdict?.toUpperCase() === "ALLOWED" && blockedLock === null;
  const hasBlockedLock =
    blockedLock !== null && blockedLock >= 1 && blockedLock <= 6;

  const activeStageId = hasBlockedLock ? blockedLock : selectedStageId;
  const activeStage =
    SIX_LOCK_STAGES.find((stage) => stage.id === activeStageId) ??
    SIX_LOCK_STAGES[0];

  const boxW = 132;
  const boxH = 90;
  const gap = 22;
  const startX = 16;
  const topY = 44;
  const totalW =
    startX * 2 +
    SIX_LOCK_STAGES.length * boxW +
    (SIX_LOCK_STAGES.length - 1) * gap;

  function stageStatus(id: number): NodeVisualStatus {
    if (id === 0) return "neutral";
    if (isAllowed) {
      return id === 6 ? "receipt-logged" : "passed";
    }
    if (!hasBlockedLock || blockedLock === null) {
      return "neutral";
    }
    if (id < blockedLock) return "passed";
    if (id === blockedLock) return "stopped";
    if (id === 6) return "receipt-logged";
    return "skipped";
  }

  return (
    <section
      className="schematic-plate"
      aria-label="AXIOM Gate 6-Lock Security Schematic"
      data-blocked-lock={hasBlockedLock ? String(blockedLock) : "none"}
      data-verdict={verdict ?? "idle"}
    >
      <div className="schematic-header">
        <h2 className="schematic-title">
          {hasBlockedLock
            ? `6-Lock Live Trace: Attack Stopped at Lock ${blockedLock}`
            : isAllowed
              ? "6-Lock Live Trace: All Locks Passed and Signed"
              : "6-Lock Security Schematic (Select any lock to inspect enforcement)"}
        </h2>

        <ul className="schematic-metrics tabular">
          <li>
            Frozen TCB: <strong>{formatInt(tcbLoc)} LoC</strong>
          </li>
          {typeof tcbVerifyUs === "number" && (
            <li>
              TCB Check: <strong>{tcbVerifyUs} us</strong>
            </li>
          )}
          {typeof execMs === "number" && (
            <li>
              Total Exec: <strong>{execMs.toFixed(2)} ms</strong>
            </li>
          )}
          {diagnosticCode && (
            <li>
              Code: <strong>{diagnosticCode}</strong>
            </li>
          )}
        </ul>
      </div>

      <div className="schematic-svg-wrap">
        <svg
          className="schematic-svg"
          viewBox={`0 0 ${totalW} 180`}
          role="img"
          aria-label="Seven-stage AXIOM Gate 6-Lock schematic from Untrusted AI through Policy Sig, Frozen TCB, Hash Pin, Schema/Rate, Wasm Jail and Broker, and Signed Receipt"
        >
          {/* Baseline architectural brass rail */}
          <line
            x1={startX + boxW / 2}
            y1={topY + boxH / 2}
            x2={totalW - startX - boxW / 2}
            y2={topY + boxH / 2}
            stroke="#C9B99A"
            strokeWidth="2"
          />

          {/* Fail-closed audit bypass arc: Lock N writes Lock 6 Signed Receipt */}
          {hasBlockedLock && blockedLock !== null && blockedLock < 6 && (
            <g data-testid="audit-bypass-arc">
              <path
                d={`M ${startX + blockedLock * (boxW + gap) + boxW / 2} ${
                  topY + boxH
                } L ${startX + blockedLock * (boxW + gap) + boxW / 2} 156 L ${
                  startX + 6 * (boxW + gap) + boxW / 2
                } 156 L ${startX + 6 * (boxW + gap) + boxW / 2} ${
                  topY + boxH + 4
                }`}
                fill="none"
                stroke="#14634A"
                strokeWidth="1.8"
                strokeDasharray="5 4"
              />
              <polygon
                points={`${startX + 6 * (boxW + gap) + boxW / 2},${
                  topY + boxH + 1
                } ${startX + 6 * (boxW + gap) + boxW / 2 - 5},${
                  topY + boxH + 9
                } ${startX + 6 * (boxW + gap) + boxW / 2 + 5},${
                  topY + boxH + 9
                }`}
                fill="#14634A"
              />
              <text
                x={
                  (startX +
                    blockedLock * (boxW + gap) +
                    startX +
                    6 * (boxW + gap) +
                    boxW) /
                  2
                }
                y="172"
                textAnchor="middle"
                fill="#14634A"
                fontFamily="IBM Plex Mono, monospace"
                fontSize="11"
                fontWeight="600"
              >
                FAIL-CLOSED RECEIPT SIGNED AT LOCK 6
              </text>
            </g>
          )}

          {/* Inter-stage directional arrows */}
          {SIX_LOCK_STAGES.slice(0, -1).map((stage, idx) => {
            const x1 = startX + idx * (boxW + gap) + boxW;
            const x2 = x1 + gap;
            const y = topY + boxH / 2;
            const reached =
              isAllowed || (hasBlockedLock && blockedLock !== null && idx + 1 <= blockedLock);
            const skipped =
              hasBlockedLock && blockedLock !== null && idx + 1 > blockedLock;
            const color = reached ? "#14634A" : "#947E56";

            return (
              <g key={`arrow-${stage.id}`}>
                <line
                  x1={x1}
                  y1={y}
                  x2={x2 - 6}
                  y2={y}
                  stroke={skipped ? "#C9B99A" : color}
                  strokeWidth={reached ? "2.4" : "1.6"}
                  strokeDasharray={skipped ? "4 3" : undefined}
                />
                <polygon
                  points={`${x2},${y} ${x2 - 7},${y - 4.5} ${x2 - 7},${y + 4.5}`}
                  fill={skipped ? "#C9B99A" : color}
                />
              </g>
            );
          })}

          {/* 7 Stage Plates */}
          {SIX_LOCK_STAGES.map((stage, idx) => {
            const x = startX + idx * (boxW + gap);
            const status = stageStatus(stage.id);
            const isSelected = !hasBlockedLock && !isAllowed && selectedStageId === stage.id;

            let plateFill = "#FAF8F3";
            let stroke = "#947E56";
            let strokeWidth = 1.4;
            let headerFill = "#EDE8DC";
            let headerText = "#17191A";
            let topLabel = stage.id === 0 ? "INPUT" : `LOCK ${stage.id}`;
            let topLabelColor = "#4A4F52";
            let iconColor = "#4A4F52";
            let dashArray: string | undefined;

            if (isSelected) {
              stroke = "#17191A";
              strokeWidth = 2.4;
              headerFill = "#17191A";
              headerText = "#FAF8F3";
            }

            if (status === "passed") {
              plateFill = "#E3EFEA";
              stroke = "#14634A";
              strokeWidth = 2.1;
              headerFill = "#14634A";
              headerText = "#FAF8F3";
              topLabel = "PASSED";
              topLabelColor = "#14634A";
              iconColor = "#14634A";
            } else if (status === "stopped") {
              plateFill = "#F7E5E3";
              stroke = "#B83227";
              strokeWidth = 2.8;
              headerFill = "#B83227";
              headerText = "#FAF8F3";
              topLabel = "STOPPED";
              topLabelColor = "#B83227";
              iconColor = "#B83227";
            } else if (status === "receipt-logged") {
              plateFill = "#E3EFEA";
              stroke = "#14634A";
              strokeWidth = 2.1;
              headerFill = "#14634A";
              headerText = "#FAF8F3";
              topLabel = "SIGNED";
              topLabelColor = "#14634A";
              iconColor = "#14634A";
            } else if (status === "skipped") {
              plateFill = "#F6F3EC";
              stroke = "#C9B99A";
              strokeWidth = 1.2;
              headerFill = "#EDE8DC";
              headerText = "#4A4F52";
              topLabel = "SKIPPED";
              topLabelColor = "#947E56";
              iconColor = "#947E56";
              dashArray = "4 3";
            }

            const subtitle =
              stage.id === 2
                ? `< 2k (${tcbLoc})`
                : stage.budget;

            return (
              <g
                key={stage.id}
                className="schematic-node"
                data-lock-id={stage.id}
                data-lock-status={status}
                role="button"
                tabIndex={0}
                aria-label={`${stage.fullTitle}. Status: ${topLabel}`}
                onClick={() => setSelectedStageId(stage.id)}
                onKeyDown={(e) => {
                  if (e.key === "Enter" || e.key === " ") {
                    e.preventDefault();
                    setSelectedStageId(stage.id);
                  }
                }}
              >
                {/* Status callout */}
                <text
                  x={x + boxW / 2}
                  y={topY - 12}
                  textAnchor="middle"
                  fill={topLabelColor}
                  fontFamily="IBM Plex Mono, monospace"
                  fontSize="11"
                  fontWeight="600"
                >
                  {topLabel}
                </text>

                {/* Main plate */}
                <rect
                  x={x}
                  y={topY}
                  width={boxW}
                  height={boxH}
                  rx="2"
                  fill={plateFill}
                  stroke={stroke}
                  strokeWidth={strokeWidth}
                  strokeDasharray={dashArray}
                />

                {/* Top title strip */}
                <rect
                  x={x}
                  y={topY}
                  width={boxW}
                  height="25"
                  rx="1"
                  fill={headerFill}
                />
                <text
                  x={x + boxW / 2}
                  y={topY + 16.5}
                  textAnchor="middle"
                  fill={headerText}
                  fontFamily="IBM Plex Sans, sans-serif"
                  fontSize="11"
                  fontWeight="600"
                >
                  {stage.shortTitle}
                </text>

                {/* Hand-drawn architectural glyph */}
                {stage.id === 0 ? (
                  <g transform={`translate(${x + boxW / 2 - 9}, ${topY + 35})`}>
                    <rect
                      x="1"
                      y="2"
                      width="16"
                      height="13"
                      rx="1"
                      fill="none"
                      stroke={iconColor}
                      strokeWidth="1.5"
                    />
                    <line x1="5" y1="6.5" x2="13" y2="6.5" stroke={iconColor} strokeWidth="1.5" />
                    <line x1="5" y1="10.5" x2="10.5" y2="10.5" stroke={iconColor} strokeWidth="1.5" />
                  </g>
                ) : stage.id === 6 ? (
                  <g transform={`translate(${x + boxW / 2 - 9}, ${topY + 34})`}>
                    <circle
                      cx="9"
                      cy="9"
                      r="7.5"
                      fill="none"
                      stroke={iconColor}
                      strokeWidth="1.6"
                    />
                    <path
                      d="M5.5 9.2 L8 11.7 L12.8 6.5"
                      fill="none"
                      stroke={iconColor}
                      strokeWidth="1.7"
                    />
                  </g>
                ) : status === "stopped" ? (
                  <g transform={`translate(${x + boxW / 2 - 9}, ${topY + 34})`}>
                    <polygon
                      points="5,1 13,1 17,5 17,13 13,17 5,17 1,13 1,5"
                      fill="none"
                      stroke="#B83227"
                      strokeWidth="1.7"
                    />
                    <line x1="6" y1="6" x2="12" y2="12" stroke="#B83227" strokeWidth="1.8" />
                    <line x1="12" y1="6" x2="6" y2="12" stroke="#B83227" strokeWidth="1.8" />
                  </g>
                ) : (
                  <g transform={`translate(${x + boxW / 2 - 8}, ${topY + 34})`}>
                    <path
                      d="M4 8 V5.5 A4 4 0 0 1 12 5.5 V8"
                      fill="none"
                      stroke={iconColor}
                      strokeWidth="1.5"
                    />
                    <rect
                      x="2"
                      y="8"
                      width="12"
                      height="9"
                      rx="1"
                      fill="none"
                      stroke={iconColor}
                      strokeWidth="1.5"
                    />
                  </g>
                )}

                {/* Bottom monospace spec line */}
                <text
                  x={x + boxW / 2}
                  y={topY + 76}
                  textAnchor="middle"
                  fill="#4A4F52"
                  fontFamily="IBM Plex Mono, monospace"
                  fontSize="10.5"
                >
                  {subtitle}
                </text>
              </g>
            );
          })}
        </svg>
      </div>

      <div className="schematic-detail-strip">
        <div>
          <p className="schematic-detail-title">{activeStage.fullTitle}</p>
          <p className="schematic-detail-meta">
            {hasBlockedLock && diagnosticCode
              ? `${contextLabel ? `${contextLabel} | ` : ""}Blocked with ${diagnosticCode}`
              : activeStage.mechanism}
          </p>
        </div>
        <p className="schematic-detail-desc">{activeStage.guarantee}</p>
      </div>
    </section>
  );
}
