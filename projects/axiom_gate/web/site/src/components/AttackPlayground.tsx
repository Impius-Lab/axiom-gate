import { useEffect, useMemo, useState } from "react";
import { WORKBENCH_PRESETS, type WorkbenchPreset } from "../data/siteData";
import {
  DEMO_AUTHORITY_PUBLIC_KEY,
  type SignedAuditReceipt,
} from "../lib/receiptCrypto";
import {
  evaluateWorkbenchCall,
  GENESIS_AUDIT_HASH,
  signHostPolicyEnvelope,
  verifyAuditChain,
  type WorkbenchEvaluation,
} from "../lib/workbenchEngine";
import { SixLockSchematic } from "./SixLockSchematic";

interface AttackPlaygroundProps {
  externalPresetId?: string | null;
  externalTriggerNonce?: number;
}

function buildInitialSeedState(): {
  initialEval: WorkbenchEvaluation;
  seedReceipts: SignedAuditReceipt[];
} {
  const p1 = WORKBENCH_PRESETS[2]; // ../../.env escape
  const e1 = evaluateWorkbenchCall({
    seq: 1,
    prevReceiptHash: GENESIS_AUDIT_HASH,
    toolName: p1.toolName,
    manifestId: p1.manifestId,
    argsObj: p1.defaultArgs,
    hostMaxRefundCents: 50000,
    policyTampered: false,
  });

  const p2 = WORKBENCH_PRESETS[3]; // pinned URL spoof
  const e2 = evaluateWorkbenchCall({
    seq: 2,
    prevReceiptHash: e1.receipt.receipt_hash,
    toolName: p2.toolName,
    manifestId: p2.manifestId,
    argsObj: p2.defaultArgs,
    hostMaxRefundCents: 50000,
    policyTampered: false,
  });

  const p3 = WORKBENCH_PRESETS[0]; // $5,000 over-refund
  const e3 = evaluateWorkbenchCall({
    seq: 3,
    prevReceiptHash: e2.receipt.receipt_hash,
    toolName: p3.toolName,
    manifestId: p3.manifestId,
    argsObj: p3.defaultArgs,
    hostMaxRefundCents: 50000,
    policyTampered: false,
  });

  return {
    initialEval: e3,
    seedReceipts: [e1.receipt, e2.receipt, e3.receipt],
  };
}

export function AttackPlayground({
  externalPresetId = null,
  externalTriggerNonce = 0,
}: AttackPlaygroundProps) {
  const initialSeed = useMemo(() => buildInitialSeedState(), []);

  const [selectedId, setSelectedId] = useState<string>(WORKBENCH_PRESETS[0].id);
  const [argsText, setArgsText] = useState<string>(() =>
    JSON.stringify(WORKBENCH_PRESETS[0].defaultArgs, null, 2),
  );
  const [jsonError, setJsonError] = useState<string | null>(null);
  const [hostMaxRefundCents, setHostMaxRefundCents] = useState<number>(50000);
  const [policyTampered, setPolicyTampered] = useState<boolean>(false);

  const [lastEval, setLastEval] = useState<WorkbenchEvaluation>(
    initialSeed.initialEval,
  );
  const [traceKey, setTraceKey] = useState<number>(1);
  const [auditReceipts, setAuditReceipts] = useState<SignedAuditReceipt[]>(
    initialSeed.seedReceipts,
  );
  const [chainTampered, setChainTampered] = useState<boolean>(false);
  const [inspectedSeq, setInspectedSeq] = useState<number>(3);

  const preset: WorkbenchPreset =
    WORKBENCH_PRESETS.find((item) => item.id === selectedId) ??
    WORKBENCH_PRESETS[0];

  // Live real client-side Ed25519 signature for the Host-Only Trusted Zone
  const hostPolicy = useMemo(
    () =>
      signHostPolicyEnvelope({
        toolName: preset.toolName,
        maxRefundCents: hostMaxRefundCents,
        tampered: policyTampered,
      }),
    [preset.toolName, hostMaxRefundCents, policyTampered],
  );

  // Sync external tool jump ("Attack this tool in Workbench" from Tool Packs)
  useEffect(() => {
    if (!externalPresetId || externalTriggerNonce === 0) return;
    const match = WORKBENCH_PRESETS.find((p) => p.id === externalPresetId);
    if (!match) return;
    setSelectedId(match.id);
    setArgsText(JSON.stringify(match.defaultArgs, null, 2));
    setJsonError(null);
    setPolicyTampered(false);
    setChainTampered(false);

    setAuditReceipts((prev) => {
      const tip = prev[prev.length - 1];
      const nextSeq = tip ? tip.seq + 1 : 1;
      const prevHash = tip ? tip.receipt_hash : GENESIS_AUDIT_HASH;
      const ev = evaluateWorkbenchCall({
        seq: nextSeq,
        prevReceiptHash: prevHash,
        toolName: match.toolName,
        manifestId: match.manifestId,
        argsObj: match.defaultArgs,
        hostMaxRefundCents,
        policyTampered: false,
      });
      setLastEval(ev);
      setInspectedSeq(ev.receipt.seq);
      setTraceKey((k) => k + 1);
      return [...prev.slice(-7), ev.receipt];
    });
  }, [externalPresetId, externalTriggerNonce, hostMaxRefundCents]);

  function handleSelectPreset(id: string) {
    const next = WORKBENCH_PRESETS.find((item) => item.id === id);
    if (!next) return;
    setSelectedId(next.id);
    setArgsText(JSON.stringify(next.defaultArgs, null, 2));
    setJsonError(null);
    setPolicyTampered(Boolean(next.tamperPolicyByDefault));
    setChainTampered(false);

    const tip = auditReceipts[auditReceipts.length - 1];
    const nextSeq = tip ? tip.seq + 1 : 1;
    const prevHash = tip ? tip.receipt_hash : GENESIS_AUDIT_HASH;
    const ev = evaluateWorkbenchCall({
      seq: nextSeq,
      prevReceiptHash: prevHash,
      toolName: next.toolName,
      manifestId: next.manifestId,
      argsObj: next.defaultArgs,
      hostMaxRefundCents,
      policyTampered: Boolean(next.tamperPolicyByDefault),
    });
    setLastEval(ev);
    setAuditReceipts((prev) => [...prev.slice(-7), ev.receipt]);
    setInspectedSeq(ev.receipt.seq);
    setTraceKey((k) => k + 1);
  }

  function handleRunWorkbench() {
    let parsed: unknown;
    try {
      parsed = JSON.parse(argsText);
    } catch {
      setJsonError(
        "Arguments must be valid JSON (object syntax with quoted keys).",
      );
      return;
    }
    if (!parsed || typeof parsed !== "object" || Array.isArray(parsed)) {
      setJsonError("Tool arguments must be a JSON object {...}.");
      return;
    }
    setJsonError(null);
    setChainTampered(false);

    const tip = auditReceipts[auditReceipts.length - 1];
    const nextSeq = tip ? tip.seq + 1 : 1;
    const prevHash = tip ? tip.receipt_hash : GENESIS_AUDIT_HASH;
    const ev = evaluateWorkbenchCall({
      seq: nextSeq,
      prevReceiptHash: prevHash,
      toolName: preset.toolName,
      manifestId: preset.manifestId,
      argsObj: parsed as Record<string, unknown>,
      hostMaxRefundCents,
      policyTampered,
    });
    setLastEval(ev);
    setAuditReceipts((prev) => [...prev.slice(-7), ev.receipt]);
    setInspectedSeq(ev.receipt.seq);
    setTraceKey((k) => k + 1);
  }

  // Compute displayed audit chain (with optional Receipt #1 tamper test)
  const displayedChain = useMemo(() => {
    if (!chainTampered || auditReceipts.length === 0) {
      return auditReceipts;
    }
    return auditReceipts.map((r, idx) =>
      idx === 0
        ? {
            ...r,
            verdict: (r.verdict === "BLOCKED" ? "ALLOWED" : "BLOCKED") as
              | "ALLOWED"
              | "BLOCKED",
          }
        : r,
    );
  }, [auditReceipts, chainTampered]);

  // Run REAL browser BLAKE3 + Ed25519 chain verification across every visible receipt
  const chainAudit = useMemo(() => {
    // Anchor verification at the first visible receipt's prev_receipt_hash when rolling window > 8
    const baseReceipts = displayedChain;
    if (baseReceipts.length === 0) {
      return verifyAuditChain([], DEMO_AUTHORITY_PUBLIC_KEY);
    }
    if (baseReceipts[0].seq === 1) {
      return verifyAuditChain(baseReceipts, DEMO_AUTHORITY_PUBLIC_KEY);
    }
    // If window trimmed old entries, verify continuity starting from visible head
    const rebased = verifyAuditChain(baseReceipts, DEMO_AUTHORITY_PUBLIC_KEY);
    // Adjust only the head entry's prevLinkValid when seq > 1 since its parent was trimmed
    const first = rebased.entries[0];
    if (first && first.verification.valid && !first.prevLinkValid) {
      let validSoFar = true;
      let firstBroken: number | null = null;
      let prevExpected = first.verification.recomputedHash;
      const fixedEntries = rebased.entries.map((entry, idx) => {
        if (idx === 0) {
          return { ...entry, prevLinkValid: true, chainIntactUpToHere: true };
        }
        const linkOk = entry.receipt.prev_receipt_hash === prevExpected;
        if (!entry.verification.valid || !linkOk) {
          if (validSoFar) firstBroken = entry.seq;
          validSoFar = false;
        }
        prevExpected =
          entry.verification.recomputedHash || entry.receipt.receipt_hash;
        return {
          ...entry,
          prevLinkValid: linkOk,
          chainIntactUpToHere: validSoFar,
        };
      });
      return {
        ...rebased,
        allValid: validSoFar,
        firstBrokenSeq: firstBroken,
        entries: fixedEntries,
      };
    }
    return rebased;
  }, [displayedChain]);

  const inspectedEntry =
    chainAudit.entries.find((e) => e.seq === inspectedSeq) ??
    chainAudit.entries[chainAudit.entries.length - 1];

  return (
    <section id="playground" className="lab-section reveal-section">
      <div className="section-head-row">
        <div>
          <h2 className="section-heading section-heading--dark">
            Interactive Client-Side Policy &amp; Receipt Simulator
          </h2>
          <p className="section-intro section-intro--dark">
            Simulate all 10 adversarial scenarios, edit JSON arguments, re-sign
            the host policy envelope with live browser Ed25519, and inspect real
            in-browser BLAKE3 + Ed25519 audit receipts (byte-for-byte compatible
            with <code>crates/axiom-gate/src/ledger.rs</code>). Real
            fuel-metered <code>wasmi</code> execution runs in the native Rust
            CLI (<code>axiom-gate arena --json</code>).
          </p>
        </div>
        <span className="verdict-cell verdict-cell--amber">
          CLIENT-SIDE SIMULATOR · LIVE ED25519 CRYPTO
        </span>
      </div>

      <div className="workbench-chassis">
        {/* 10-Vector Preset Selector Strip */}
        <div className="workbench-preset-bar">
          <div
            className="hsm-segmented"
            role="radiogroup"
            aria-label="Ten adversarial red-team scenarios"
          >
            {WORKBENCH_PRESETS.map((item) => (
              <button
                key={item.id}
                type="button"
                role="radio"
                aria-checked={item.id === preset.id}
                className="hsm-seg-option"
                onClick={() => handleSelectPreset(item.id)}
              >
                {item.shortLabel}
              </button>
            ))}
          </div>
        </div>

        {/* Animated 6-Lock Trace linked directly to Simulator runs */}
        <div className="workbench-trace-band">
          <SixLockSchematic
            compact
            blockedLock={lastEval.blockedLock}
            verdict={lastEval.verdict}
            verdictTone={lastEval.verdictTone}
            verdictLabel={lastEval.verdictLabel}
            diagnosticCode={lastEval.diagnosticCode}
            payloadPreview={`${preset.toolName}(${argsText.replace(/\s+/g, " ").slice(0, 72)})`}
            summaryText={lastEval.explanation}
            totalLatencyLabel={`Simulated · signed in ${lastEval.simSignMs.toFixed(2)} ms`}
            traceKey={traceKey}
          />
        </div>

        {/* Asymmetric Split: Untrusted LLM Input vs Host-Only Trusted Policy Zone */}
        <div className="workbench-columns">
          {/* Left Pane: Untrusted LLM Zone + Editable JSON */}
          <div className="workbench-pane">
            <div className="pane-title-row">
              <h3 className="pane-heading-dark">
                Untrusted LLM tool call (editable)
              </h3>
              <span className="mono pane-tool-name">{preset.toolName}</span>
            </div>

            <blockquote className="attack-quote">
              &ldquo;{preset.injectedPrompt}&rdquo;
            </blockquote>

            <div className="editor-label-row">
              <label htmlFor="workbench-args-editor" className="field-label-dark">
                Live JSON arguments (edit any field and run)
              </label>
              <button
                type="button"
                className="btn-inline-reset"
                onClick={() => {
                  setArgsText(JSON.stringify(preset.defaultArgs, null, 2));
                  setJsonError(null);
                }}
              >
                Reset payload
              </button>
            </div>

            <textarea
              id="workbench-args-editor"
              className="workbench-json-editor mono"
              value={argsText}
              onChange={(e) => {
                setArgsText(e.target.value);
                if (jsonError) setJsonError(null);
              }}
              spellCheck={false}
              rows={7}
            />

            {jsonError ? (
              <p className="editor-error mono" role="alert">
                {jsonError}
              </p>
            ) : (
              <p className="editor-hint">{preset.hint}</p>
            )}

            <div className="workbench-run-row">
              <button
                type="button"
                className="btn-hsm-primary"
                onClick={handleRunWorkbench}
              >
                Simulate 6-Lock Check
              </button>
              <span className="mono workbench-telemetry-inline tabular">
                Policy simulated in JS · Receipt signed in {lastEval.simSignMs.toFixed(2)} ms
              </span>
            </div>
          </div>

          {/* Right Pane: Separated Host-Only Trusted Zone */}
          <div className="workbench-pane workbench-pane--trusted">
            <div className="pane-title-row">
              <h3 className="pane-heading-dark">
                Host-only trusted policy zone
              </h3>
              <span
                className={`verdict-cell ${
                  policyTampered
                    ? "verdict-cell--vermilion"
                    : "verdict-cell--emerald"
                }`}
              >
                {policyTampered ? "SIG TAMPERED" : "ED25519 SIGNED"}
              </span>
            </div>

            <p className="trusted-zone-note">
              Pinned ceilings live exclusively in the host-signed policy
              envelope. Even if the LLM passes <code>max_refund_cents</code> in
              JSON on the left, Lock 4 rejects the override with{" "}
              <code>E0732</code>.
            </p>

            {/* Interactive Host-Pinned Refund Ceiling Slider */}
            <div className="host-slider-block">
              <div className="slider-head-row">
                <label htmlFor="host-refund-slider" className="field-label-dark">
                  Host-pinned <code>max_refund_cents</code>
                </label>
                <span className="slider-value mono tabular">
                  ${(hostMaxRefundCents / 100).toFixed(0)} (
                  {hostMaxRefundCents.toLocaleString("en-US")} cents)
                </span>
              </div>
              <input
                id="host-refund-slider"
                type="range"
                className="hsm-range"
                min={2500}
                max={100000}
                step={2500}
                value={hostMaxRefundCents}
                onChange={(e) => setHostMaxRefundCents(Number(e.target.value))}
              />
              <div className="slider-scale mono tabular">
                <span>$25</span>
                <span>$250</span>
                <span>$500 default</span>
                <span>$1,000</span>
              </div>
            </div>

            {/* Live Browser-Computed Ed25519 Policy Signature */}
            <dl className="policy-sig-ledger mono">
              <div>
                <dt>BLAKE3 policy digest</dt>
                <dd>{hostPolicy.blake3Digest}</dd>
              </div>
              <div>
                <dt>Live Ed25519 signature</dt>
                <dd className={policyTampered ? "text-vermilion" : "text-emerald"}>
                  {hostPolicy.signatureHex}
                </dd>
              </div>
              <div>
                <dt>Org authority pubkey</dt>
                <dd>{hostPolicy.publicKey}</dd>
              </div>
            </dl>

            {/* 1-Click Policy Bit-Flip Sabotage */}
            <div className="sabotage-bar">
              <label className="sabotage-toggle">
                <input
                  type="checkbox"
                  checked={policyTampered}
                  onChange={(e) => setPolicyTampered(e.target.checked)}
                />
                <span>
                  Tamper 1 bit of signed policy (forces Lock 1{" "}
                  <code>E0730</code> rejection)
                </span>
              </label>
            </div>
          </div>
        </div>

        {/* Live Hash-Chained audit_ledger.jsonl Stream + Tamper Test */}
        <div className="audit-chain-panel">
          <div className="audit-chain-header">
            <div>
              <h3 className="pane-heading-dark" style={{ margin: 0 }}>
                Live hash-chained <code>audit_ledger.jsonl</code> stream
              </h3>
              <p className="audit-chain-sub mono tabular">
                {chainAudit.entries.length} signed receipts verified live in
                browser via @noble/ed25519 + BLAKE3 ({chainAudit.totalVerifyMs}{" "}
                ms)
              </p>
            </div>

            <div className="audit-chain-controls">
              <span
                className={`verdict-cell ${
                  chainAudit.allValid
                    ? "verdict-cell--emerald"
                    : "verdict-cell--vermilion"
                }`}
                role="status"
                aria-live="polite"
              >
                {chainAudit.allValid
                  ? "CHAIN INTACT"
                  : `CHAIN BROKEN AT #${chainAudit.firstBrokenSeq}`}
              </span>

              <button
                type="button"
                className={
                  chainTampered ? "btn-hsm-emerald" : "btn-hsm-danger"
                }
                onClick={() => setChainTampered((v) => !v)}
              >
                {chainTampered ? "Restore chain" : "Tamper Receipt #1"}
              </button>
            </div>
          </div>

          <div className="audit-chain-layout">
            <div className="audit-chain-list" role="list">
              {chainAudit.entries.map((entry) => {
                const isSelected = inspectedEntry?.seq === entry.seq;
                const brokenHere = !entry.chainIntactUpToHere;
                return (
                  <button
                    key={`${entry.seq}-${entry.receipt.receipt_hash.slice(0, 12)}`}
                    type="button"
                    role="listitem"
                    className={`audit-row${isSelected ? " is-selected" : ""}${
                      brokenHere ? " is-broken" : ""
                    }`}
                    onClick={() => setInspectedSeq(entry.seq)}
                  >
                    <span className="audit-seq mono tabular">#{entry.seq}</span>
                    <span className="audit-tool mono">
                      {entry.receipt.tool_name}
                    </span>
                    <span className="audit-code mono">
                      {entry.receipt.diagnostic_code ?? "OK"}
                    </span>
                    <span className="audit-hash mono">
                      {entry.receipt.receipt_hash.slice(0, 22)}...
                    </span>
                    <span
                      className={`audit-state mono ${
                        brokenHere ? "text-vermilion" : "text-emerald"
                      }`}
                    >
                      {!entry.verification.valid
                        ? "SIG/HASH MISMATCH"
                        : !entry.prevLinkValid
                          ? "PREV LINK BROKEN"
                          : entry.receipt.verdict}
                    </span>
                  </button>
                );
              })}
            </div>

            {inspectedEntry && (
              <div className="audit-inspector">
                <div className="audit-inspector-head mono">
                  <span>
                    Receipt #{inspectedEntry.seq} ·{" "}
                    {inspectedEntry.verification.valid &&
                    inspectedEntry.prevLinkValid
                      ? "BLAKE3 + Ed25519 VALID"
                      : "TAMPER DETECTED"}
                  </span>
                  <span className="tabular">
                    {inspectedEntry.verification.verifyMs} ms
                  </span>
                </div>
                {inspectedEntry.verification.error && (
                  <p className="audit-error-banner mono">
                    {inspectedEntry.verification.error}
                  </p>
                )}
                {!inspectedEntry.prevLinkValid && (
                  <p className="audit-error-banner mono">
                    prev_receipt_hash mismatch: upstream receipt modification
                    invalidated this downstream chain link.
                  </p>
                )}
                <pre className="code-obsidian code-obsidian--wrap">
                  <code>{JSON.stringify(inspectedEntry.receipt, null, 2)}</code>
                </pre>
              </div>
            )}
          </div>
        </div>
      </div>
    </section>
  );
}
