# Security Policy — AXIOM Gate

## Security Architecture & Trust Boundaries

AXIOM Gate (`v0.1.x`) is engineered around **TCB Non-Inclusion** and **fail-closed defense-in-depth**, while remaining explicit about what is verified at sign time versus what executes at runtime:

1. **Frozen `< 2,000` LoC Attestation Checker (`crates/axiom-tcb`)**:
   - Contains strictly `1,969` total lines across `crates/axiom-tcb/src/**/*.rs` (`1,764` code LoC across 14 files), enforced continuously by `crates/axiom-tcb/tests/loc_check.rs`.
   - Has **0 solver, compiler, async, or network dependencies** — only **4 audited crypto/JSON crates** (`ed25519-dalek`, `blake3`, `serde`, `serde_json`), enforced by `crates/axiom-tcb/tests/zero_deps.rs`. There is **zero AXIOM language parser, compiler, or SMT solver in the TCB** (JSON manifest and bundle deserialization uses `serde_json`).
   - Implements three auditable runtime checks: (1) RFC 8032 Ed25519 (`verify_strict`) + RFC 8785 JCS verification of Human Trust Manifests (`trust.jsonld`), (2) static capability and gas-cap subset checking (`observed_effects <= allowed_capabilities`), and (3) compact `v0.1` Edinburgh LF attestation bundle checking bound to `BLAKE3(BinWire)`.
   - **Candid `v0.1` PCC Scope**: Tier 1 Z3 verifies each `.axiom` tool's `ens` return contracts at **sign time** (`axiom-gate sign`). In `v0.1`, the shipped `.pcc.json` bundles carry compact LF attestation derivations bound to `BLAKE3(BinWire)` plus the signed capability/gas manifest — they are **not yet** full non-tautological structural LF body proofs over WASI/string operations (which is a roadmap milestone).
2. **Runtime Execution Trust Boundary (`v0.1`)**:
   - Root `Cargo.toml` enforces `[workspace.lints.rust] unsafe_code = "forbid"`, and every crate in our workspace declares `#![forbid(unsafe_code)]` (**zero `unsafe` in our workspace crates**; transitive crypto and OS crates such as `blake3`, `curve25519-dalek`, and `libc` use `unsafe` internally).
   - At runtime, Lock 3 verifies signed `pcc_blake3`, `trust_manifest_blake3`, and `policy.module_blake3 == manifest.module_hash == BLAKE3(BinWire)`, then compiles the verified `.axiom` module to Wasm32-WASI and executes it inside `wasmi 2.0`. Consequently, **`axiom-codec`, `axiom-mlir`, `wasmi 2.0`, and `rustls` are part of the `v0.1` runtime execution trust boundary**. Precompiled `.wasm` digest pinning (to remove `axiom-codec`/`axiom-mlir` from runtime execution) is on the roadmap.
   - `wasmi` runs with deterministic fuel metering, bounded `StoreLimits` (single memory, capped tables/elements/instances, multi-memory disabled), and per-call host I/O caps.
3. **Fail-Closed Policy Keyring & Local API Hardening**:
   - Policy verification (`verify`, `run`, `mcp-serve`, `studio`) fails closed when `--pubkey` / `trusted_pubkeys` is empty unless explicit `--allow-unpinned-dev` / `AXIOM_GATE_ALLOW_UNPINNED_DEV=1` is passed for local development.
   - Streamable HTTP MCP (`mcp-serve --transport http`) and Local Gate Studio (`studio`) enforce per-session CSPRNG Bearer / `X-Axiom-Studio-Token` authentication, strict `Host` and same-port `Origin` validation, and `Content-Type: application/json` (`415`) on mutating endpoints to prevent browser `text/plain` CSRF and DNS rebinding.
4. **Zero-Secret Host Credential Broker**:
   - API keys (`STRIPE_API_KEY`, `GITHUB_TOKEN`, etc.) live exclusively in host environment variables (zeroized in memory after use).
   - The Rust host injects secret headers solely **inside the Rust host WASI egress handler** on exact `(scheme, method, host:port, path_prefix)` route matches over **TLS 1.2/1.3 (`rustls`)**.
   - Zero secret bytes ever enter Wasm guest linear memory, LLM tool schemas, Studio `/api/tools` responses (which expose only an `env_present` boolean), or `audit_ledger.jsonl` receipts, and resolved secret values (raw, URL-encoded, and Base64 forms) are scrubbed from upstream response bodies and error messages.
5. **Canonicalized Filesystem Jail & SSRF Guard**:
   - Rejects `../` traversals, rooted paths, Windows mixed-slash UNC paths (`/\`, `\/`, `\\`, `//`), non-`Disk` Windows prefixes, Windows DOS device names (`CON`, `NUL`, `AUX`, `PRN`, `COM1–9`, `LPT1–9`), symlinks, and NTFS reparse points / directory junctions (`FILE_ATTRIBUTE_REPARSE_POINT`) before opening any file descriptor.
   - Segregates read-only inputs (`data/input/`), writable reports (`data/reports/`), financial journals (`data/journals/`), and host-managed risk state (`data/state/`), rejecting at startup any vault where an `fs.write` tool's `allow_dirs` overlaps a `host_state_args` directory.
   - Pins destination base URLs (`billing_url`, `repo_api_base`, `webhook_url`, `exchange_url`) in signed `pinned_args`, blocks all RFC 6890 non-globally-reachable IPv4/IPv6 ranges (private, loopback, link-local, cloud metadata `169.254.169.254`, CGNAT, 6to4, Teredo, documentation, IPv6-mapped IPv4) on a single pinned DNS resolution within the HTTP deadline, and rejects `https -> http` downgrades, `%25`/`//` route differentials, and cross-route `3xx` redirects.
6. **Tamper-Evident Audit Chain**:
   - Every allowed and blocked invocation appends a BLAKE3 hash-chained, Ed25519-signed `AuditReceipt` to `audit_ledger.jsonl` (under an exclusive OS file lock + `sync_data()`, failing closed on write errors), verifiable offline via `axiom-gate audit verify` and exportable free in Core via `axiom-gate audit export`.

---

## Honest Threat Model

### In Scope (Protected Against)

- **Prompt Injection & Indirect Tool-Boundary Manipulation**: Malicious instructions embedded in documents, tickets, CSV rows, or web responses attempting to read `.env`/SSH keys, exfiltrate secrets to arbitrary domains, exceed per-call financial/trading ceilings, override host-pinned arguments, write executable scripts, or spoof `Cap<"...">` tokens.
- **On-Disk Policy, Manifest & Artifact Tampering**: Unauthorized edits or swaps of `gate.policy.json`, `.pcc.json`, `.trust.jsonld`, or `.axiom` source modules (caught fail-closed by Locks 1–3 when a trusted organization `--pubkey` is pinned).
- **SSRF & Redirect Hijacking**: Attempts to pivot allowlisted HTTP tools onto cloud metadata endpoints, localhost services, RFC 6890 special-purpose ranges, or disallowed paths via `302` redirects, DNS rebinding, or encoded path traversals (`%2e%2e`, `%252f`).
- **Audit Log Tampering**: **Mid-log editing, deletion, or reordering** of historical `audit_ledger.jsonl` records, plus mixed-signer chain injection. *(Detecting **tail or full-file truncation** requires out-of-band tip pinning via `--expected-head <blake3:...>` and `--min-entries <N>`.)*
- **License Forgery**: Crafted, non-canonical, expired, or 1-bit-tampered `GATE-PRO-V1` tokens.

### Honest Non-Goals & Explicit Trust Assumptions (Out of Scope)

- **Semantic / Business-Logic Misuse Inside Allowed Parameter Bounds**: AXIOM Gate enforces deterministic per-call boundaries and host-pinned ceilings, not semantic intent. A prompt-injected agent operating strictly inside its allowed parameter bounds can still perform unwanted valid actions — for example, issuing multiple legitimate `$499` refunds under a `$500` per-call cap (unless cumulative daily budgets / `order_id` idempotency keys are enforced by the host or upstream payment processor), or posting sensitive business prose that does not match credential/PII patterns to an allowlisted Slack channel or GitHub issue.
- **The `.axiom` DSL Authoring Tradeoff**: AXIOM Gate tools are written in the small, statically typed `.axiom` language (compiled to Wasm32-WASI) rather than sandboxing arbitrary Python or Node.js packages. You cannot drop arbitrary third-party Python/npm scripts directly inside Lock 5; narrowing the tool layer to pure `.axiom` modules is the deliberate tradeoff that makes sign-time Z3 `ens` verification, capability-row typing, and compact Wasm execution tractable.
- **Offline Perpetual License Revocation Tradeoff**: Commercial `GATE-PRO-V1` licenses verify 100% offline with zero phone-home telemetry and zero background DRM daemons. Because there is no runtime phone-home check, a refunded individual perpetual token cannot be remotely deactivated on an air-gapped machine unless a subsequent binary release ships a signed denylist.
- **Compromised Host OS or Privileged Local Attacker**: An attacker who already holds root/Administrator access on the host running `axiom-gate` can read host environment variables or private signing keys (`*.key.json`) directly from OS memory or disk. Protect `*.key.json` files with strict OS file permissions (`chmod 600` / restricted ACLs) and never commit them to version control.
- **Malicious Allowlisted Upstream Endpoints**: If an organization explicitly pins an upstream HTTPS endpoint and that upstream service itself is compromised, AXIOM Gate cannot prevent the upstream server from misusing credentials legitimately authorized for that exact route.
- **Microarchitectural Side Channels**: Timing/cache side channels on shared multi-tenant CPUs outside the pure-Rust `wasmi` interpreter boundary.
- **External Network Availability**: Upstream API outages or rate limits external to the Gate host.

---

## Known Advisories & Frozen TCB `v0.1.1` Maintenance Roadmap

- **`RUSTSEC-2026-0620` (`curve25519-dalek 4.1.3`)**: Affects **nightly Rust builds with AVX-512 backends only** and causes spurious signature rejection (not forgery). Official `v0.1.1` releases and CI builds use the **stable Rust toolchain** and are unaffected.
- **Frozen `axiom-tcb` `v0.1.1` Planned Maintenance (`AG-29` / `AG-33`)**: `crates/axiom-tcb` verifies Ed25519 signatures *before* deserializing `CertificateBundle` payloads, so once organization keyring pinning (`--pubkey`) is enabled in AXIOM Gate, unauthenticated attackers cannot reach the LF `RPN1` DAG parser (and `axiom-gate` bounds `.pcc.json` file size to `4 MiB`). A surgical `v0.1.1` maintenance update to `crates/axiom-tcb` (staying strictly below the `< 2,000` LoC cap) is scheduled to memoize `RPN1` DAG structural equality, cap LF error-formatting length for untrusted direct `verify_bundle` callers, and tighten RFC 8785 extreme-magnitude float formatting.

---

## Supported Versions

| Component | Version | Security Support |
| :--- | :--- | :--- |
| `axiom-tcb` | `0.1.x` (Frozen) | Active — critical soundness & DoS fixes only (`v0.1.1` scheduled) |
| `axiom-gate-cli` (`axiom-gate`) | `0.1.x` | Active |
| `axiom-ffi` / `axiom-gate` | `0.3.x` | Active |
| AXIOM Gate Tool Packs (`core`, `pro_*`) | `1.0.x` | Active |

---

## Reporting a Vulnerability

Please **do not** open a public GitHub issue for suspected security vulnerabilities, TCB soundness bugs, sandbox escapes, or signature verification flaws.

- **GitHub Private Vulnerability Reporting (Preferred)**: `https://github.com/Impius-Lab/axiom-gate/security/advisories/new`
- **Email**: `2aghous94@gmail.com` (Subject: `[AXIOM-GATE SECURITY] <short summary>`)
- **What to Include**: Affected crate/tool, exact commit or release version, minimal reproducible test case or policy/input payload, and observed vs. expected lock verdict.
- **Response Commitment**: Initial acknowledgement within **72 hours**, status update within **7 days**, and coordinated disclosure once a verified regression test and fix are ready.
