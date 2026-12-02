"""Zero-dependency CLI launcher & trusted binary resolver for the native `axiom-gate` binary."""

from __future__ import annotations

import hashlib
import os
from pathlib import Path
import platform
import re
import ssl
import stat
import subprocess
import sys
import tarfile
import tempfile
from typing import Any, Sequence
from urllib.parse import urljoin, urlparse
import urllib.request
import zipfile

IS_WIN = sys.platform.startswith("win")
GATE_EXE = "axiom-gate.exe" if IS_WIN else "axiom-gate"
AXIOM_EXE = "axiom.exe" if IS_WIN else "axiom"

PINNED_RELEASE_REPO = "Impius-Lab/axiom-gate"
PINNED_RELEASE_VERSION = "v0.1.1"
PINNED_RELEASE_SHA256_BY_VERSION: dict[str, dict[str, str]] = {
    "v0.1.1": {
        "axiom-gate-linux-x86_64.tar.gz": "088f1ef2feb581ddc9d842c6bd47e130d673218ea51e304d2a00c0e2eb44b236",
        "axiom-gate-macos-aarch64.tar.gz": "5728b56abbad7cbfba46ddb7e750ffac80033917090e39c66f90f8054c385e5c",
        "axiom-gate-macos-x86_64.tar.gz": "cca52998439a6b688d2ec5334b61c6fef54a49ce2ad0a95b80c288b246878aba",
        "axiom-gate-windows-x86_64.zip": "5f583ef38ee0e22275f8efa14289bdbf75270512479df9e17177ce56f91049e5",
    },
    "v0.1.0": {
        "axiom-gate-linux-x86_64.tar.gz": "8860212ef1df0a36125b75f6d64c87e85d280eb6d389590970bc6e38fcd89acd",
        "axiom-gate-macos-aarch64.tar.gz": "f1a7efe7cbce503a1d4d2d135acffecc3e6094f6344e938a50385345a0a6cfcb",
        "axiom-gate-macos-x86_64.tar.gz": "67d3b57ac1309ad3f9bbd9609faee3cc41735c7fcc297164bbaf60d831041695",
        "axiom-gate-windows-x86_64.zip": "c667b076330635ec8eef5d4c020df6d8e00aa314c7fdfb76c287fdf4f8ecb3c5",
    },
}
PINNED_RELEASE_SHA256: dict[str, str] = PINNED_RELEASE_SHA256_BY_VERSION.get(
    PINNED_RELEASE_VERSION, {}
)

_REPO_RE = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
_VERSION_RE = re.compile(r"^(latest|v[0-9]+\.[0-9]+\.[0-9]+([-.][A-Za-z0-9.]+)?)$")
_MAX_REDIRECTS = 5


def _validate_repo(repo: str) -> str:
    cleaned = repo.strip()
    if not _REPO_RE.fullmatch(cleaned) or ".." in cleaned:
        raise ValueError(
            f"Invalid AXIOM_GATE_REPO '{repo}'; expected 'owner/repo' matching {_REPO_RE.pattern}"
        )
    return cleaned


def _validate_version(version: str) -> str:
    cleaned = version.strip()
    if not _VERSION_RE.fullmatch(cleaned) or ".." in cleaned:
        raise ValueError(
            f"Invalid AXIOM_GATE_VERSION '{version}'; expected 'latest' or semver tag like 'v0.1.0'"
        )
    return cleaned


def _is_safe_archive_member(name: str) -> bool:
    if not name or name.startswith(("/", "\\")):
        return False
    normalized = name.replace("\\", "/")
    if ":" in normalized.split("/", 1)[0]:
        return False
    parts = [p for p in normalized.split("/") if p not in ("", ".")]
    if not parts or any(p == ".." for p in parts):
        return False
    return True


class _HttpsOnlyRedirectHandler(urllib.request.HTTPRedirectHandler):
    """Refuses any non-HTTPS redirect target and caps redirect depth."""

    def __init__(self, max_redirects: int = _MAX_REDIRECTS) -> None:
        super().__init__()
        self._max_redirects = max_redirects

    def redirect_request(
        self,
        req: urllib.request.Request,
        fp: Any,
        code: int,
        msg: str,
        headers: Any,
        newurl: str,
    ) -> urllib.request.Request | None:
        resolved = urljoin(req.full_url, newurl)
        parsed = urlparse(resolved)
        if parsed.scheme.lower() != "https":
            raise RuntimeError(
                f"Refusing non-HTTPS redirect from '{req.full_url}' to '{resolved}'"
            )
        count = getattr(req, "_axiom_redirect_count", 0) + 1
        if count > self._max_redirects:
            raise RuntimeError(f"Exceeded maximum HTTPS redirects ({self._max_redirects})")
        new_req = super().redirect_request(req, fp, code, msg, headers, resolved)
        if new_req is not None:
            setattr(new_req, "_axiom_redirect_count", count)
        return new_req


def _https_fetch_bytes(url: str, *, timeout: float) -> bytes:
    parsed = urlparse(url)
    if parsed.scheme.lower() != "https":
        raise RuntimeError(f"Refusing non-HTTPS download URL: '{url}'")
    ctx = ssl.create_default_context()
    ctx.minimum_version = ssl.TLSVersion.TLSv1_2
    opener = urllib.request.build_opener(
        _HttpsOnlyRedirectHandler(),
        urllib.request.HTTPSHandler(context=ctx),
    )
    req = urllib.request.Request(url, headers={"User-Agent": "axiom-gate-python/0.1.1"})
    with opener.open(req, timeout=timeout) as resp:
        final_url = resp.geturl()
        if urlparse(final_url).scheme.lower() != "https":
            raise RuntimeError(f"Refusing non-HTTPS final download URL: '{final_url}'")
        return bytes(resp.read())


def _is_script_or_self_shim(candidate: Path) -> bool:
    try:
        resolved = candidate.resolve()
    except OSError:
        resolved = candidate

    if sys.argv and sys.argv[0]:
        try:
            if resolved == Path(sys.argv[0]).resolve():
                return True
        except OSError:
            pass

    # Skip pip/venv console_script wrappers sitting next to the active Python interpreter
    try:
        py_bin_dir = Path(sys.executable).resolve().parent
        if resolved.parent == py_bin_dir:
            return True
    except OSError:
        pass

    lower = str(resolved).lower()
    if lower.endswith((".py", ".mjs", ".cjs", ".js", ".cmd", ".bat", ".ps1")):
        return True
    if f"{os.sep}node_modules{os.sep}.bin{os.sep}" in lower:
        return True

    try:
        head = resolved.read_bytes()[:128]
        if head.startswith(b"#!") and (
            b"python" in head.lower() or b"node" in head.lower() or b"sh" in head.lower()
        ):
            return True
    except OSError:
        pass
    return False


def find_native_on_path(exe_name: str, *, path_env: str | None = None) -> str | None:
    """Finds a native executable on PATH while skipping Python/npm/shell shims."""
    raw_path = os.environ.get("PATH", "") if path_env is None else path_env
    for entry in raw_path.split(os.pathsep):
        if not entry:
            continue
        cand = Path(entry) / exe_name
        if not cand.is_file():
            continue
        if not IS_WIN and not os.access(cand, os.X_OK):
            continue
        if _is_script_or_self_shim(cand):
            continue
        return str(cand.resolve())
    return None


def _find_in_workspace_release(
    exe_names: Sequence[str],
    *,
    search_from: str | os.PathLike[str] | None = None,
) -> str | None:
    roots: list[Path] = []
    if search_from is not None:
        roots.append(Path(search_from).resolve())
    roots.append(Path.cwd().resolve())
    roots.append(Path(__file__).resolve().parent)

    seen: set[Path] = set()
    for base in roots:
        for d in (base, *base.parents):
            if d in seen:
                continue
            seen.add(d)
            for exe_name in exe_names:
                cand = d / "target" / "release" / exe_name
                if not cand.is_file():
                    continue
                if not IS_WIN and not os.access(cand, os.X_OK):
                    continue
                if _is_script_or_self_shim(cand):
                    continue
                return str(cand)
    return None


def _cached_binary_path() -> Path:
    return Path.home() / ".axiom-gate" / "bin" / GATE_EXE


def _platform_archive_spec() -> tuple[str, str] | None:
    machine = platform.machine().lower()
    if sys.platform.startswith("linux") and machine in ("x86_64", "amd64"):
        return ("axiom-gate-linux-x86_64.tar.gz", "tar.gz")
    if sys.platform == "darwin" and machine in ("arm64", "aarch64"):
        return ("axiom-gate-macos-aarch64.tar.gz", "tar.gz")
    if sys.platform == "darwin" and machine in ("x86_64", "amd64"):
        return ("axiom-gate-macos-x86_64.tar.gz", "tar.gz")
    if IS_WIN and machine in ("amd64", "x86_64"):
        return ("axiom-gate-windows-x86_64.zip", "zip")
    return None


def _atomic_write_executable(dest: Path, data: bytes) -> None:
    dest.parent.mkdir(parents=True, exist_ok=True)
    tmp_path: Path | None = None
    try:
        with tempfile.NamedTemporaryFile(
            mode="wb",
            dir=str(dest.parent),
            prefix=f".{dest.name}.tmp-",
            delete=False,
        ) as fh:
            tmp_path = Path(fh.name)
            fh.write(data)
            fh.flush()
            os.fsync(fh.fileno())
        if not IS_WIN:
            tmp_path.chmod(0o755)
        os.replace(tmp_path, dest)
        tmp_path = None
    finally:
        if tmp_path is not None and tmp_path.exists():
            try:
                tmp_path.unlink()
            except OSError:
                pass


def _download_verified_binary() -> str:
    spec = _platform_archive_spec()
    if spec is None:
        raise RuntimeError(
            f"No prebuilt axiom-gate binary for {sys.platform}/{platform.machine()}. "
            "Build from source: cargo build --release -p axiom-gate-cli"
        )
    archive_name, fmt = spec
    repo = _validate_repo(os.environ.get("AXIOM_GATE_REPO") or PINNED_RELEASE_REPO)
    version = _validate_version(os.environ.get("AXIOM_GATE_VERSION") or PINNED_RELEASE_VERSION)
    base_url = (
        f"https://github.com/{repo}/releases/latest/download"
        if version == "latest"
        else f"https://github.com/{repo}/releases/download/{version}"
    )

    with tempfile.TemporaryDirectory(prefix="axiom-gate-dl-") as tmp:
        tmp_dir = Path(tmp)
        pinned_sha = (
            PINNED_RELEASE_SHA256_BY_VERSION.get(version, {}).get(archive_name)
            if repo == PINNED_RELEASE_REPO
            else None
        )

        if pinned_sha is not None:
            expected_sha = pinned_sha
        else:
            sums_text = _https_fetch_bytes(f"{base_url}/SHA256SUMS.txt", timeout=30).decode("utf-8")
            expected_sha = None
            for line in sums_text.splitlines():
                m = re.match(r"^\s*([0-9a-fA-F]{64})\s+\*?(.+?)\s*$", line)
                if m and m.group(2) == archive_name:
                    expected_sha = m.group(1).lower()
                    break
            if not expected_sha:
                raise RuntimeError(
                    f"{archive_name} missing from SHA256SUMS.txt; refusing unverified download"
                )

        archive_bytes = _https_fetch_bytes(f"{base_url}/{archive_name}", timeout=120)
        actual_sha = hashlib.sha256(archive_bytes).hexdigest().lower()
        if actual_sha != expected_sha:
            raise RuntimeError(
                f"SHA-256 verification failed for {archive_name}: "
                f"expected={expected_sha} actual={actual_sha}"
            )

        archive_path = tmp_dir / archive_name
        archive_path.write_bytes(archive_bytes)

        if fmt == "tar.gz":
            with tarfile.open(archive_path, "r:gz") as tf:
                members = tf.getmembers()
                for m in members:
                    if not _is_safe_archive_member(m.name):
                        raise RuntimeError(f"Unsafe archive entry path in {archive_name}: {m.name!r}")
                target_member = next(
                    (
                        m
                        for m in members
                        if m.isfile() and not (m.issym() or m.islnk()) and Path(m.name).name == GATE_EXE
                    ),
                    None,
                )
                if target_member is None:
                    raise RuntimeError(f"Archive {archive_name} missing {GATE_EXE}")
                src_stream = tf.extractfile(target_member)
                if src_stream is None:
                    raise RuntimeError(f"Failed extracting {GATE_EXE} from {archive_name}")
                bin_bytes = src_stream.read()
        else:
            with zipfile.ZipFile(archive_path, "r") as zf:
                names = zf.namelist()
                for n in names:
                    if not _is_safe_archive_member(n):
                        raise RuntimeError(f"Unsafe archive entry path in {archive_name}: {n!r}")
                match = next((n for n in names if not n.endswith("/") and Path(n).name == GATE_EXE), None)
                if match is None:
                    raise RuntimeError(f"Archive {archive_name} missing {GATE_EXE}")
                bin_bytes = zf.read(match)

        dest = _cached_binary_path()
        _atomic_write_executable(dest, bin_bytes)
        if not IS_WIN:
            dest.chmod(dest.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
        return str(dest)


def _resolve_explicit_candidate(raw: str | os.PathLike[str]) -> str:
    raw_str = os.fspath(raw).strip()
    p = Path(raw_str)
    if p.is_file():
        return str(p.resolve())
    if os.sep not in raw_str and "/" not in raw_str:
        exe = raw_str
        if IS_WIN and not exe.lower().endswith(".exe"):
            exe = f"{exe}.exe"
        native = find_native_on_path(exe)
        if native:
            return native
    return raw_str


def resolve_native_gate_binary(
    axiom_bin: str | os.PathLike[str] | None = None,
    *,
    search_from: str | os.PathLike[str] | None = None,
    allow_auto_download: bool = True,
) -> str:
    """Resolves the native `axiom-gate` (or fallback `axiom`) executable without CWD hijacking
    or shim recursion.

    Trusted resolution order:
      1. Explicit `axiom_bin` argument
      2. `AXIOM_GATE_BIN` (or `AXIOM_BIN`) environment variable
      3. Workspace `target/release/{axiom-gate,axiom}` ONLY when `AXIOM_GATE_DEV_WORKSPACE=1`
      4. `~/.axiom-gate/bin/axiom-gate(.exe)`
      5. Native `axiom-gate(.exe)` / `axiom(.exe)` on `PATH` (skipping Python/npm/shell shims)
      6. Verified HTTPS download (only when `allow_auto_download=True` and `AXIOM_GATE_AUTO_DOWNLOAD!=0`)
    """
    if axiom_bin is not None and os.fspath(axiom_bin).strip():
        return _resolve_explicit_candidate(axiom_bin)

    for env_var in ("AXIOM_GATE_BIN", "AXIOM_BIN"):
        env_val = os.environ.get(env_var, "").strip()
        if env_val:
            return _resolve_explicit_candidate(env_val)

    if os.environ.get("AXIOM_GATE_DEV_WORKSPACE", "").strip() == "1":
        ws_bin = _find_in_workspace_release((GATE_EXE, AXIOM_EXE), search_from=search_from)
        if ws_bin:
            return ws_bin

    cached = _cached_binary_path()
    if cached.is_file() and (IS_WIN or os.access(cached, os.X_OK)) and not _is_script_or_self_shim(cached):
        return str(cached)

    for exe_name in (GATE_EXE, AXIOM_EXE):
        path_bin = find_native_on_path(exe_name)
        if path_bin:
            return path_bin

    if allow_auto_download and os.environ.get("AXIOM_GATE_AUTO_DOWNLOAD", "1").strip() != "0":
        return _download_verified_binary()

    raise FileNotFoundError(
        "Could not locate native 'axiom-gate' binary. Set AXIOM_GATE_BIN, install to ~/.axiom-gate/bin, "
        "or set AXIOM_GATE_DEV_WORKSPACE=1 inside a local source checkout."
    )


def main(argv: Sequence[str] | None = None) -> int:
    """Forwards CLI arguments directly to the native `axiom-gate` executable."""
    raw_args = list(sys.argv[1:] if argv is None else argv)
    try:
        bin_path = resolve_native_gate_binary(allow_auto_download=True)
    except Exception as exc:
        print(f"[axiom-gate] {exc}", file=sys.stderr)
        return 1

    is_legacy_axiom = Path(bin_path).stem.lower() == "axiom"
    if is_legacy_axiom and raw_args and raw_args[0] != "gate" and not raw_args[0].startswith("-"):
        cmd = [bin_path, "gate", *raw_args]
    else:
        cmd = [bin_path, *raw_args]

    proc = subprocess.run(cmd, check=False)
    return int(proc.returncode)


if __name__ == "__main__":
    raise SystemExit(main())
