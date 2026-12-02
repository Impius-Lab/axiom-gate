# AXIOM Gate Licensing & Commercial Pro Pack Terms

AXIOM Gate uses an **Open-Core License: MIT / Apache-2.0 Core (Permanent) + Source-Available Commercial Pro Packs**. Security teams can audit every line of the verification engine and run the Core Starter Pack free forever, while commercial Pro Packs fund ongoing formal verification, tool pack engineering, and maintenance.

---

## 1. Open-Source Core (`MIT OR Apache-2.0`) & "MIT Forever" Core Pledge

### "MIT Forever" Core Pledge

The entire AXIOM Gate verification runtime, frozen `< 2,000` LoC Proof-Carrying Code checker (`axiom-tcb`), Wasm32-WASI sandbox (`axiom-ffi`), 6-lock policy engine (`axiom-gate`), standalone CLI (`axiom-gate-cli`), MCP server, audit verifier, Attack Arena, Local Gate Studio, Python/TypeScript SDKs, and the Core 4 Starter Pack are licensed under your choice of the **MIT License** ([LICENSE-MIT](./LICENSE-MIT)) or the **Apache License, Version 2.0** ([LICENSE-APACHE](./LICENSE-APACHE)).

**Impius-Lab commits permanently that the AXIOM Gate Core engine, frozen TCB, SDKs, MCP server, and Core 4 Starter Pack will never be relicensed to BSL, SSPL, or any proprietary source-available license.** Existing and future Core releases remain `MIT OR Apache-2.0` at zero cost (`$0`) with no license key, account, or telemetry required:

- **Rust Engine, Frozen TCB & Standalone CLI**: `crates/axiom-tcb`, `crates/axiom-core`, `crates/axiom-codec`, `crates/axiom-verify`, `crates/axiom-perceus`, `crates/axiom-runtime`, `crates/axiom-ffi`, `crates/axiom-dialects`, `crates/axiom-mlir`, `crates/axiom-gate`, and `crates/axiom-gate-cli` (`axiom-gate` standalone binary).
- **Protocols & Tooling**: Standard MCP server (`stdio` and Streamable HTTP), MCP client config generator, tamper-evident BLAKE3 + Ed25519 audit verifier, 10-vector Attack Arena, Local Gate Studio console (`web/studio`), Python and TypeScript SDKs (`sdks/`), and the public transparency auditor (`scripts/export_public_repo.py`).
- **Core 4 Starter Pack (`tools/core/`)**:
  1. `secret_safe_reader.axiom`
  2. `capped_refund_guard.axiom`
  3. `allowlisted_webhook_sender.axiom`
  4. `jailed_report_writer.axiom`
- **Shared Common Library**: `src/gate_common.axiom` and `projects/axiom_std/`.

You may use, modify, redistribute, and deploy all Open-Source Core components in personal, academic, and commercial production environments under `MIT OR Apache-2.0`.

---

## 2. Source-Available Commercial Pro Packs (`GATE-PRO-V1` License)

The following specialized tool packs (`tools/pro_quant/`, `tools/pro_github/`, `tools/pro_csv/`) and their associated commercial Proof-Carrying Code policy distributions are governed by this **AXIOM Gate Commercial Pro License**:

| Tier Slug | Commercial Offer | Included Tool(s) & Scope | Pricing |
| :--- | :--- | :--- | :--- |
| `pro_github` | **Pro Pack B: GitHub / DevOps Guard** | `tools/pro_github/github_devops_guard.axiom` — Individual Perpetual v1.x (1 developer) | `$49` one-time |
| `pro_csv` | **Pro Pack C: CSV / Analytics PII Reader** | `tools/pro_csv/csv_pii_reader.axiom` — Individual Perpetual v1.x (1 developer) | `$49` one-time |
| `pro_quant` | **Pro Pack A: Quant & Crypto Risk Guard** | `tools/pro_quant/quant_order_guard.axiom` — Individual Perpetual v1.x (1 developer) | `$79` one-time |
| `pro_all` | **Pro All-Access Bundle** | All 3 Pro Packs (`pro_quant`, `pro_github`, `pro_csv`) — Individual Perpetual v1.x All-Access (1 developer) | `$129` one-time |
| `team_org` | **Team / Org Annual License** | All 3 Pro Packs (`pro_quant`, `pro_github`, `pro_csv`), up to 10 developers, shared CI/CD runners, and compliance export workflows | `$299/yr` |
| Enterprise | **Enterprise Custom** | Custom seat counts, custom formally verified `.axiom` packs, private authority keys, and invoice billing | Email `2aghous94@gmail.com` |

### 2.1 Nature of Individual Perpetual Transfer & Team Subscriptions

- **Individual Perpetual Pro Packs (`pro_github`, `pro_csv`, `pro_quant`, `pro_all`)**: Each Individual Perpetual purchase constitutes a **one-time end-user sale of a copyrighted software article** granting the individual buyer a perpetual, non-exclusive, non-transferable right to execute and deploy the purchased v1.x Pro Pack software copy across personal workstations and single-developer production environments (characterized as a transfer of a copyrighted article under U.S. Treasury Regulation `TD 10022` / `§ 1.861-18`, with no grant of underlying copyright reproduction or public-distribution rights).
- **Team / Org Annual License (`team_org`)**: Grants a single legal organization an annual subscription (time-bounded via signed `expires_at_ms`) covering up to **10 developers**, shared organizational CI/CD runners, production deployments, and standalone HTML/JSON compliance export workflows across all 3 Pro Packs (`pro_quant`, `pro_github`, `pro_csv`).

### 2.2 Public Auditability vs. Licensed Execution

To preserve zero-trust transparency, the `.axiom` source code of Pro Pack tools is source-available so security engineers and auditors can inspect every Z3 contract and verify Proof-Carrying Code digests independently.

- **Permitted without a Paid License**: Reading, auditing, running static verification (`export_public_repo.py --verify-only`), and executing unit tests against `gate_common` / `axiom_gate_tools_tests.axiom` solely for evaluation or security review.
- **Paid License Required**: Executing, signing for production deployment, or integrating any Pro Pack tool (`pro_quant`, `pro_github`, `pro_csv`) in production or commercial agent workflows requires a valid, cryptographically signed `GATE-PRO-V1` offline Ed25519 license token covering the applicable tier (`pro_all`, `team_org`, or the specific pack slug).

### 2.3 Offline Ed25519 License Mechanics (Zero Phone-Home Telemetry)

Commercial licenses are issued as self-contained, offline-verifiable Ed25519 tokens:

```text
GATE-PRO-V1.<rfc8785_canonical_payload_b64url>.<ed25519_sig_b64url>
```

- Verified 100% locally against the AXIOM Gate license authority Ed25519 public key (`axiom-gate pack verify-license --token ...`).
- Works in strictly air-gapped networks and CI/CD pipelines with **zero outbound license telemetry** and **zero DRM background daemons**.

### 2.4 Restrictions

Except as expressly permitted by applicable law or a written enterprise agreement, you may not:
1. Resell, sublicense, redistribute, or publish a `GATE-PRO-V1` license token or commercial Pro Pack bundle as a standalone competing product or paid marketplace pack.
2. Share an Individual Perpetual (`pro_github`, `pro_csv`, `pro_quant`, `pro_all`) license across multiple developers or shared organizational CI runners (use `team_org` or Enterprise for multi-developer teams).
3. Remove or alter license attribution, cryptographic signing headers, or copyright notices in Pro Pack files.
4. Circumvent license verification checks in distributed builds of commercial Pro Pack tools.

### 2.5 Refunds (14-Day Technical-Failure Guarantee)

All commercial Pro Pack and Team/Org purchases are covered by our **14-day technical-failure refund guarantee**. If a purchased Pro Pack fails to verify, execute, or integrate as documented and we cannot resolve the reproducible technical issue within 14 days of purchase, you are entitled to a full refund. See full policy and request steps at `https://axiom-gate-site.weight-space-engineering.workers.dev/refunds`.

### 2.6 Warranty & Limitation of Liability

THE COMMERCIAL PRO PACKS ARE PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE, TRADING PROFITABILITY, OR NON-INFRINGEMENT. TO THE MAXIMUM EXTENT PERMITTED BY APPLICABLE LAW, IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY INDIRECT, INCIDENTAL, SPECIAL, CONSEQUENTIAL, OR EXEMPLARY DAMAGES, OR TRADING LOSSES, ARISING OUT OF THE USE OF THE SOFTWARE, AND THE PUBLISHER'S **AGGREGATE LIABILITY FOR ALL CLAIMS ARISING UNDER OR RELATED TO THIS LICENSE SHALL NOT EXCEED THE TOTAL LICENSE FEES ACTUALLY PAID BY YOU IN THE PRIOR TWELVE (12) MONTHS**.

---

## 3. Licensing Inquiries & Enterprise Terms

For multi-entity enterprise licenses, custom formally verified `.axiom` tool packs, or invoice billing:

- **Email**: `2aghous94@gmail.com`
- **Refund Policy**: `https://axiom-gate-site.weight-space-engineering.workers.dev/refunds`
- **Publisher**: Houssem Aguentil / Impius-Lab (Independent Researcher)
