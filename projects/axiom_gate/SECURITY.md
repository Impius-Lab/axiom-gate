# Security Policy — AXIOM Gate

## Security Architecture & Frozen Trusted Computing Base

AXIOM Gate is engineered around **TCB Non-Inclusion** and **fail-closed defense-in-depth**:

1. **Frozen `< 2,000` LoC Proof Checker (`crates/axiom-tcb`)**:
   - Contains strictly `1,969` total lines across `crates/axiom-tcb/src/**/*.rs` (`1,764` code LoC), enforced continuously by `crates/axiom-tcb/tests/loc_check.rs`.
   - Implements only three auditable primitives: (1) Edinburgh LF dependent type-checking for Proof-Carrying Code bundles, (2) RFC 8032 Ed25519 + RFC 8785 JCS verification of Human Trust Manifests (`trust.jsonld`), and (3) static capability/gas subset checking (`observed_effects <= allowed_capabilities`).
   - **Never links** Z3/SMT solvers, LLVM/MLIR backends, surface parsers, HTTP clients, or LLM runtimes into the TCB.
2. **Universal `#![forbid(unsafe_code)]`**:
   - Root `Cargo.toml` enforces `[workspace.lints.rust] unsafe_code = "forbid"`, and every crate entrypoint declares `#![forbid(unsafe_code)]`.
   - Wasm execution runs inside pure-Rust `wasmi` with deterministic fuel metering and strict memory page limits (`StoreLimits`).
3. **Zero-Secret Host Credential Broker**:
   - API keys (`STRIPE_API_KEY`, `GITHUB_TOKEN`, `HYPERLIQUID_API_KEY`, etc.) live exclusively in host environment variables.
   - The Rust host injects secret headers solely on exact `(scheme, method, host:port, path_prefix)` route matches over TLS 1.3 (`rustls`).
   - Secrets never enter Wasm guest linear memory, LLM tool schemas, tool return payloads, Studio `/api/tools` responses (which expose only an `env_present` boolean), or `audit_ledger.jsonl` receipts.
4. **Canonicalized Filesystem Jail & SSRF Guard**:
   - Rejects `../` traversals, rooted paths, symlinks, and Windows NTFS reparse points / directory junctions (`FILE_ATTRIBUTE_REPARSE_POINT`) before opening any file descriptor.
   - Blocks private, loopback, link-local, cloud metadata (`169.254.169.254`), CGNAT, and IPv6-mapped IPv4 targets by default (`block_private_ips = true`), and rejects `https -> http` downgrade or cross-route `3xx` redirects.
5. **Tamper-Evident Audit Chain**:
   - Every allowed and blocked invocation writes a BLAKE3 hash-chained, Ed25519-signed `AuditReceipt` to `audit_ledger.jsonl` (verifiable offline via `axiom-gate audit verify`).

---

## Honest Threat Model

### In Scope (Protected Against)

- **Prompt Injection & Indirect Tool Manipulation**: Malicious instructions embedded in documents, tickets, CSV rows, or web responses attempting to read `.env`/SSH keys, exfiltrate secrets to arbitrary domains, exceed financial/trading limits, write executable scripts, or spoof `Cap<"...">` tokens.
- **On-Disk Policy, Manifest & Artifact Tampering**: Unauthorized edits to `gate.policy.json`, `.pcc.json`, `.trust.jsonld`, or compiled Wasm artifacts (caught fail-closed by Locks 1–3).
- **SSRF & Redirect Hijacking**: Attempts to pivot allowlisted HTTP tools onto cloud metadata endpoints, localhost admin services, or disallowed paths via `302` redirects or encoded path traversals (`%2e%2e`).
- **Audit Log Forgery or Truncation**: Post-hoc editing, deletion, or reordering of historical `audit_ledger.jsonl` records.
- **License Forgery**: Crafted, non-canonical, expired, or 1-bit-tampered `GATE-PRO-V1` tokens.

### Out of Scope (Explicit Trust Assumptions)

- **Compromised Host OS or Privileged Local Attacker**: An attacker who already holds root/Administrator access on the host running `axiom-gate` can read host environment variables or private signing keys (`*.key.json`) directly from OS memory or disk. Protect `*.key.json` files with OS file permissions (`chmod 600` / restricted ACLs) and never commit them to version control.
- **Malicious Allowlisted Upstream Endpoints**: If an organization explicitly allowlists an upstream HTTPS endpoint and that upstream service itself is compromised, AXIOM Gate cannot prevent the upstream server from misusing credentials legitimately authorized for that exact route.
- **Microarchitectural Side Channels**: Timing/cache side channels on shared multi-tenant CPUs outside the pure-Rust `wasmi` interpreter boundary.
- **External Network Availability**: Upstream API outages or rate limits external to the Gate host.

---

## Supported Versions

| Component | Version | Security Support |
| :--- | :--- | :--- |
| `axiom-tcb` | `0.1.x` (Frozen) | Active — critical soundness fixes only |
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
