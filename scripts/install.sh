#!/usr/bin/env sh
# AXIOM Gate zero-compile installer for macOS and Linux.
# Usage:
#   curl -fsSL https://github.com/Impius-Lab/axiom-gate/releases/latest/download/install.sh | sh
# Optional env overrides:
#   AXIOM_GATE_VERSION=v0.1.0
#   AXIOM_GATE_INSTALL_DIR="$HOME/.local/bin"
#   AXIOM_GATE_REPO="Impius-Lab/axiom-gate"

set -eu

REPO="${AXIOM_GATE_REPO:-Impius-Lab/axiom-gate}"
VERSION="${AXIOM_GATE_VERSION:-latest}"
INSTALL_DIR="${AXIOM_GATE_INSTALL_DIR:-${HOME}/.local/bin}"

OS="$(uname -s)"
ARCH="$(uname -m)"

case "${OS}" in
  Linux)  PLATFORM="linux" ;;
  Darwin) PLATFORM="macos" ;;
  *)
    echo "[axiom-gate] Unsupported operating system: ${OS}" >&2
    echo "[axiom-gate] Build from source with: cargo build --release -p axiom-gate-cli" >&2
    exit 1
    ;;
esac

case "${ARCH}" in
  x86_64|amd64)  TARGET_ARCH="x86_64" ;;
  arm64|aarch64) TARGET_ARCH="aarch64" ;;
  *)
    echo "[axiom-gate] Unsupported CPU architecture: ${ARCH}" >&2
    echo "[axiom-gate] Build from source with: cargo build --release -p axiom-gate-cli" >&2
    exit 1
    ;;
esac

if [ "${PLATFORM}" = "linux" ] && [ "${TARGET_ARCH}" != "x86_64" ]; then
  echo "[axiom-gate] Prebuilt Linux binary is currently published for x86_64 (detected ${ARCH})." >&2
  echo "[axiom-gate] Build from source with: cargo build --release -p axiom-gate-cli" >&2
  exit 1
fi

ARCHIVE="axiom-gate-${PLATFORM}-${TARGET_ARCH}.tar.gz"

if [ "${VERSION}" = "latest" ]; then
  BASE_URL="https://github.com/${REPO}/releases/latest/download"
else
  BASE_URL="https://github.com/${REPO}/releases/download/${VERSION}"
fi

if ! command -v curl >/dev/null 2>&1; then
  echo "[axiom-gate] Error: curl is required for installation." >&2
  exit 1
fi

if command -v sha256sum >/dev/null 2>&1; then
  SHA256_CMD="sha256sum"
elif command -v shasum >/dev/null 2>&1; then
  SHA256_CMD="shasum -a 256"
else
  echo "[axiom-gate] Error: sha256sum or shasum is required to verify release integrity." >&2
  exit 1
fi

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "${TMP_DIR}"' EXIT INT TERM

ARCHIVE_PATH="${TMP_DIR}/${ARCHIVE}"
SUMS_PATH="${TMP_DIR}/SHA256SUMS.txt"

echo "[axiom-gate] Downloading ${ARCHIVE} from ${BASE_URL}..."
curl -fsSL --proto '=https' --tlsv1.2 "${BASE_URL}/${ARCHIVE}" -o "${ARCHIVE_PATH}"
curl -fsSL --proto '=https' --tlsv1.2 "${BASE_URL}/SHA256SUMS.txt" -o "${SUMS_PATH}"

EXPECTED_SHA="$(awk -v file="${ARCHIVE}" '$2 == file || $2 == ("*" file) { print tolower($1); exit }' "${SUMS_PATH}")"
if [ -z "${EXPECTED_SHA}" ]; then
  echo "[axiom-gate] Error: ${ARCHIVE} not found in SHA256SUMS.txt; refusing to install." >&2
  exit 1
fi

ACTUAL_SHA="$(${SHA256_CMD} "${ARCHIVE_PATH}" | awk '{ print tolower($1) }')"
if [ "${ACTUAL_SHA}" != "${EXPECTED_SHA}" ]; then
  echo "[axiom-gate] SHA-256 verification FAILED for ${ARCHIVE}!" >&2
  echo "  expected: ${EXPECTED_SHA}" >&2
  echo "  actual:   ${ACTUAL_SHA}" >&2
  exit 1
fi
echo "[axiom-gate] SHA-256 verified: ${ACTUAL_SHA}"

EXTRACT_DIR="${TMP_DIR}/extract"
mkdir -p "${EXTRACT_DIR}"
tar -xzf "${ARCHIVE_PATH}" -C "${EXTRACT_DIR}"

if [ ! -f "${EXTRACT_DIR}/axiom-gate" ]; then
  echo "[axiom-gate] Error: extracted archive did not contain 'axiom-gate' binary." >&2
  exit 1
fi

mkdir -p "${INSTALL_DIR}"
chmod 755 "${EXTRACT_DIR}/axiom-gate"
mv "${EXTRACT_DIR}/axiom-gate" "${INSTALL_DIR}/axiom-gate"

echo "[axiom-gate] Installed to ${INSTALL_DIR}/axiom-gate"
"${INSTALL_DIR}/axiom-gate" --version

case ":${PATH}:" in
  *":${INSTALL_DIR}:"*) ;;
  *)
    echo ""
    echo "Add AXIOM Gate to your PATH:"
    echo "  export PATH=\"${INSTALL_DIR}:\$PATH\""
    ;;
esac
