# AXIOM Gate — Zero-Z3, Fail-Closed MCP Server Container (Glama / Docker Ready)
# Downloads the SLSA L3 attested v0.1.0 Linux binary and verifies SHA-256 strictly
# before installation; ships the pre-signed Core 4 policies for offline MCP stdio.

FROM debian:bookworm-slim

ARG AXIOM_GATE_VERSION=v0.1.0

RUN apt-get update \
    && apt-get install -y --no-install-recommends ca-certificates curl \
    && rm -rf /var/lib/apt/lists/*

RUN curl -fsSL --proto '=https' --tlsv1.2 \
      "https://github.com/Impius-Lab/axiom-gate/releases/download/${AXIOM_GATE_VERSION}/install.sh" \
    | AXIOM_GATE_VERSION="${AXIOM_GATE_VERSION}" AXIOM_GATE_INSTALL_DIR="/usr/local/bin" sh

WORKDIR /app
COPY projects/axiom_gate/policies /app/policies
COPY projects/axiom_gate/data /app/data

RUN axiom-gate --version

ENTRYPOINT ["axiom-gate", "mcp-serve", "--policy-dir", "/app/policies", "--transport", "stdio"]
