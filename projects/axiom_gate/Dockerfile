# AXIOM Gate — Zero-Z3, Fail-Closed MCP Server Container (Glama / Docker Ready)
# Downloads the SLSA Build Level 2 attested v0.1.1 Linux x86_64 binary using the
# repository's local SHA-256-verifying install.sh (never piping remote curl | sh),
# runs as non-root USER axiom (uid 10001), and ships the full workspace layout
# required by Lock 3 BLAKE3 source pinning plus a build-time tool execution smoke test.

FROM debian:bookworm-slim@sha256:e67eeead736ff7bbe258ef088bff683635c561b1fcfefad0806c1df4ab49ce0e AS fetcher

ARG AXIOM_GATE_VERSION=v0.1.1

RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates curl \
    && rm -rf /var/lib/apt/lists/*

COPY projects/axiom_gate/scripts/install.sh /tmp/install.sh

RUN AXIOM_GATE_VERSION="${AXIOM_GATE_VERSION}" \
    AXIOM_GATE_INSTALL_DIR="/usr/local/bin" \
    sh /tmp/install.sh \
    && rm -f /tmp/install.sh

FROM debian:bookworm-slim@sha256:e67eeead736ff7bbe258ef088bff683635c561b1fcfefad0806c1df4ab49ce0e AS runtime

RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates \
    && rm -rf /var/lib/apt/lists/* \
    && groupadd --gid 10001 axiom \
    && useradd --uid 10001 --gid 10001 --home-dir /home/axiom --create-home --shell /usr/sbin/nologin axiom

COPY --from=fetcher --chmod=0555 /usr/local/bin/axiom-gate /usr/local/bin/axiom-gate

WORKDIR /app
COPY Cargo.toml /app/Cargo.toml
COPY projects/axiom_gate/axiom.toml /app/projects/axiom_gate/axiom.toml
COPY projects/axiom_gate/policies /app/projects/axiom_gate/policies
COPY projects/axiom_gate/data /app/projects/axiom_gate/data
COPY projects/axiom_gate/tools /app/projects/axiom_gate/tools
COPY projects/axiom_gate/src /app/projects/axiom_gate/src
COPY projects/axiom_std/src /app/projects/axiom_std/src

RUN mkdir -p /app/projects/axiom_gate/data/reports /app/projects/axiom_gate/data/journals \
    && chown -R 10001:10001 /app/projects/axiom_gate/data/reports /app/projects/axiom_gate/data/journals

USER 10001:10001

RUN axiom-gate --version \
    && axiom-gate run \
      --policy /app/projects/axiom_gate/policies/secret_safe_reader.gate.policy.json \
      --pubkey /app/projects/axiom_gate/policies/demo_org.pub \
      --args '{"path":"orders_sample.txt","max_chars":256}' \
      --json

ENTRYPOINT ["axiom-gate", "mcp-serve", "--policy-dir", "/app/projects/axiom_gate/policies", "--pubkey", "/app/projects/axiom_gate/policies/demo_org.pub", "--transport", "stdio"]
