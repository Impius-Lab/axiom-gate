#!/usr/bin/env sh
# AXIOM Gate zero-compile installer for macOS and Linux.
# Usage:
#   curl -fsSL --proto '=https' --proto-redir '=https' --tlsv1.2 \
#     https://github.com/Impius-Lab/axiom-gate/releases/download/v0.1.1/install.sh | sh
# Optional env overrides:
#   AXIOM_GATE_VERSION=v0.1.1   (or "latest")
#   AXIOM_GATE_INSTALL_DIR="$HOME/.local/bin"
#   AXIOM_GATE_REPO="Impius-Lab/axiom-gate"

set -eu

PINNED_REPO="Impius-Lab/axiom-gate"
PINNED_VERSION="v0.1.1"
REPO="${AXIOM_GATE_REPO:-${PINNED_REPO}}"
VERSION="${AXIOM_GATE_VERSION:-${PINNED_VERSION}}"
INSTALL_DIR="${AXIOM_GATE_INSTALL_DIR:-${HOME}/.local/bin}"

if ! printf '%s\n' "${REPO}" | grep -Eq '^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$'; then
  echo "[axiom-gate] Error: invalid AXIOM_GATE_REPO '${REPO}'." >&2
  exit 1
fi
case "${REPO}" in
  *..*)
    echo "[axiom-gate] Error: invalid AXIOM_GATE_REPO '${REPO}'." >&2
    exit 1
    ;;
esac

if ! printf '%s\n' "${VERSION}" | grep -Eq '^(latest|v[0-9]+\.[0-9]+\.[0-9]+([-.][A-Za-z0-9.]+)?)$'; then
  echo "[axiom-gate] Error: invalid AXIOM_GATE_VERSION '${VERSION}'." >&2
  exit 1
fi
case "${VERSION}" in
  *..*)
    echo "[axiom-gate] Error: invalid AXIOM_GATE_VERSION '${VERSION}'." >&2
    exit 1
    ;;
esac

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
TMP_DEST=""
cleanup() {
  rm -rf "${TMP_DIR}"
  if [ -n "${TMP_DEST}" ] && [ -e "${TMP_DEST}" ]; then
    rm -f "${TMP_DEST}"
  fi
}
trap cleanup EXIT INT TERM

ARCHIVE_PATH="${TMP_DIR}/${ARCHIVE}"
SUMS_PATH="${TMP_DIR}/SHA256SUMS.txt"

EXPECTED_SHA=""
if [ "${REPO}" = "${PINNED_REPO}" ]; then
  case "${VERSION}:${ARCHIVE}" in
    v0.1.1:axiom-gate-linux-x86_64.tar.gz)
      EXPECTED_SHA="088f1ef2feb581ddc9d842c6bd47e130d673218ea51e304d2a00c0e2eb44b236" ;;
    v0.1.1:axiom-gate-macos-aarch64.tar.gz)
      EXPECTED_SHA="5728b56abbad7cbfba46ddb7e750ffac80033917090e39c66f90f8054c385e5c" ;;
    v0.1.1:axiom-gate-macos-x86_64.tar.gz)
      EXPECTED_SHA="cca52998439a6b688d2ec5334b61c6fef54a49ce2ad0a95b80c288b246878aba" ;;
    v0.1.0:axiom-gate-linux-x86_64.tar.gz)
      EXPECTED_SHA="8860212ef1df0a36125b75f6d64c87e85d280eb6d389590970bc6e38fcd89acd" ;;
    v0.1.0:axiom-gate-macos-aarch64.tar.gz)
      EXPECTED_SHA="f1a7efe7cbce503a1d4d2d135acffecc3e6094f6344e938a50385345a0a6cfcb" ;;
    v0.1.0:axiom-gate-macos-x86_64.tar.gz)
      EXPECTED_SHA="67d3b57ac1309ad3f9bbd9609faee3cc41735c7fcc297164bbaf60d831041695" ;;
  esac
fi

echo "[axiom-gate] Downloading ${ARCHIVE} from ${BASE_URL}..."
curl -fsSL --proto '=https' --proto-redir '=https' --tlsv1.2 --max-redirs 5 \
  "${BASE_URL}/${ARCHIVE}" -o "${ARCHIVE_PATH}"

if [ -z "${EXPECTED_SHA}" ]; then
  curl -fsSL --proto '=https' --proto-redir '=https' --tlsv1.2 --max-redirs 5 \
    "${BASE_URL}/SHA256SUMS.txt" -o "${SUMS_PATH}"
  EXPECTED_SHA="$(awk -v file="${ARCHIVE}" '$2 == file || $2 == ("*" file) { print tolower($1); exit }' "${SUMS_PATH}")"
  if [ -z "${EXPECTED_SHA}" ]; then
    echo "[axiom-gate] Error: ${ARCHIVE} not found in SHA256SUMS.txt; refusing to install." >&2
    exit 1
  fi
fi

ACTUAL_SHA="$(${SHA256_CMD} "${ARCHIVE_PATH}" | awk '{ print tolower($1) }')"
if [ "${ACTUAL_SHA}" != "${EXPECTED_SHA}" ]; then
  echo "[axiom-gate] SHA-256 verification FAILED for ${ARCHIVE}!" >&2
  echo "  expected: ${EXPECTED_SHA}" >&2
  echo "  actual:   ${ACTUAL_SHA}" >&2
  exit 1
fi
echo "[axiom-gate] SHA-256 verified: ${ACTUAL_SHA}"

# Inspect tar entries before extraction: reject absolute paths, backslashes, or '..' traversal
TAR_LIST="${TMP_DIR}/tar_entries.txt"
tar -tzf "${ARCHIVE_PATH}" > "${TAR_LIST}"
TARGET_ENTRY=""
while IFS= read -r entry; do
  [ -z "${entry}" ] && continue
  case "${entry}" in
    /*|\\*|*\\*|..|../*|*/..|*/../*)
      echo "[axiom-gate] Error: unsafe tar archive entry '${entry}'; refusing to extract." >&2
      exit 1
      ;;
  esac
  case "${entry}" in
    axiom-gate|./axiom-gate)
      TARGET_ENTRY="${entry}"
      ;;
  esac
done < "${TAR_LIST}"

if [ -z "${TARGET_ENTRY}" ]; then
  echo "[axiom-gate] Error: archive did not contain 'axiom-gate' binary." >&2
  exit 1
fi

EXTRACT_DIR="${TMP_DIR}/extract"
mkdir -p "${EXTRACT_DIR}"
tar -xzf "${ARCHIVE_PATH}" -C "${EXTRACT_DIR}" -- "${TARGET_ENTRY}"

if [ ! -f "${EXTRACT_DIR}/axiom-gate" ] || [ -L "${EXTRACT_DIR}/axiom-gate" ]; then
  echo "[axiom-gate] Error: extracted 'axiom-gate' is missing or not a regular file." >&2
  exit 1
fi

mkdir -p "${INSTALL_DIR}"
TMP_DEST="$(mktemp "${INSTALL_DIR}/.axiom-gate.tmp.XXXXXX")"
cp "${EXTRACT_DIR}/axiom-gate" "${TMP_DEST}"
chmod 755 "${TMP_DEST}"
mv -f "${TMP_DEST}" "${INSTALL_DIR}/axiom-gate"
TMP_DEST=""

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
