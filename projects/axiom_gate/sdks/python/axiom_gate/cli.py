"""Zero-dependency CLI launcher for the native `axiom-gate` binary."""

from __future__ import annotations

import hashlib
import os
from pathlib import Path
import platform
import re
import shutil
import stat
import subprocess
import sys
import tarfile
import tempfile
from typing import Sequence
import urllib.request
import zipfile

IS_WIN = sys.platform.startswith("win")
GATE_EXE = "axiom-gate.exe" if IS_WIN else "axiom-gate"
AXIOM_EXE = "axiom.exe" if IS_WIN else "axiom"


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
        head = resolved.read_bytes()[:64]
        if head.startswith(b"#!") and (b"python" in head.lower() or b"node" in head.lower()):
            return True
    except OSError:
        pass
    return False


def _find_native_on_path(exe_name: str) -> str | None:
    for entry in os.environ.get("PATH", "").split(os.pathsep):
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


def _find_in_workspace_release(exe_name: str) -> str | None:
    roots = [Path.cwd().resolve(), Path(__file__).resolve().parent]
    seen: set[Path] = set()
    for base in roots:
        for d in (base, *base.parents):
            if d in seen:
                continue
            seen.add(d)
            cand = d / "target" / "release" / exe_name
            if cand.is_file():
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


def _download_verified_binary() -> str:
    spec = _platform_archive_spec()
    if spec is None:
        raise RuntimeError(
            f"No prebuilt axiom-gate binary for {sys.platform}/{platform.machine()}. "
            "Build from source: cargo build --release -p axiom-gate-cli"
        )
    archive_name, fmt = spec
    repo = os.environ.get("AXIOM_GATE_REPO", "Impius-Lab/axiom-gate").strip() or "Impius-Lab/axiom-gate"
    version = os.environ.get("AXIOM_GATE_VERSION", "latest").strip() or "latest"
    base_url = (
        f"https://github.com/{repo}/releases/latest/download"
        if version == "latest"
        else f"https://github.com/{repo}/releases/download/{version}"
    )

    with tempfile.TemporaryDirectory(prefix="axiom-gate-dl-") as tmp:
        tmp_dir = Path(tmp)
        with urllib.request.urlopen(f"{base_url}/SHA256SUMS.txt", timeout=30) as resp:
            sums_text = resp.read().decode("utf-8")

        expected_sha: str | None = None
        for line in sums_text.splitlines():
            m = re.match(r"^\s*([0-9a-fA-F]{64})\s+\*?(.+?)\s*$", line)
            if m and m.group(2) == archive_name:
                expected_sha = m.group(1).lower()
                break
        if not expected_sha:
            raise RuntimeError(
                f"{archive_name} missing from SHA256SUMS.txt; refusing unverified download"
            )

        with urllib.request.urlopen(f"{base_url}/{archive_name}", timeout=120) as resp:
            archive_bytes = resp.read()

        actual_sha = hashlib.sha256(archive_bytes).hexdigest().lower()
        if actual_sha != expected_sha:
            raise RuntimeError(
                f"SHA-256 verification failed for {archive_name}: "
                f"expected={expected_sha} actual={actual_sha}"
            )

        archive_path = tmp_dir / archive_name
        archive_path.write_bytes(archive_bytes)
        extract_dir = tmp_dir / "extract"
        extract_dir.mkdir(parents=True, exist_ok=True)

        if fmt == "tar.gz":
            with tarfile.open(archive_path, "r:gz") as tf:
                member = next(
                    (m for m in tf.getmembers() if Path(m.name).name == GATE_EXE and m.isfile()),
                    None,
                )
                if member is None:
                    raise RuntimeError(f"Archive {archive_name} missing {GATE_EXE}")
                src_stream = tf.extractfile(member)
                if src_stream is None:
                    raise RuntimeError(f"Failed extracting {GATE_EXE} from {archive_name}")
                (extract_dir / GATE_EXE).write_bytes(src_stream.read())
        else:
            with zipfile.ZipFile(archive_path, "r") as zf:
                match = next((n for n in zf.namelist() if Path(n).name == GATE_EXE), None)
                if match is None:
                    raise RuntimeError(f"Archive {archive_name} missing {GATE_EXE}")
                (extract_dir / GATE_EXE).write_bytes(zf.read(match))

        dest = _cached_binary_path()
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(extract_dir / GATE_EXE, dest)
        if not IS_WIN:
            dest.chmod(dest.stat().st_mode | stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)
        return str(dest)


def resolve_native_gate_binary() -> str:
    """Resolves the native `axiom-gate` (or fallback `axiom`) executable without shim recursion."""
    env_gate = os.environ.get("AXIOM_GATE_BIN", "").strip()
    if env_gate:
        p = Path(env_gate)
        return str(p.resolve()) if p.is_file() else env_gate

    ws_gate = _find_in_workspace_release(GATE_EXE)
    if ws_gate:
        return ws_gate

    path_gate = _find_native_on_path(GATE_EXE)
    if path_gate:
        return path_gate

    env_axiom = os.environ.get("AXIOM_BIN", "").strip()
    if env_axiom:
        p = Path(env_axiom)
        return str(p.resolve()) if p.is_file() else env_axiom

    ws_axiom = _find_in_workspace_release(AXIOM_EXE)
    if ws_axiom:
        return ws_axiom

    path_axiom = _find_native_on_path(AXIOM_EXE)
    if path_axiom:
        return path_axiom

    cached = _cached_binary_path()
    if cached.is_file():
        return str(cached)

    if os.environ.get("AXIOM_GATE_AUTO_DOWNLOAD", "1").strip() != "0":
        return _download_verified_binary()

    raise FileNotFoundError(
        "Could not locate native 'axiom-gate' binary. Set AXIOM_GATE_BIN or install from https://axiom-gate-site.weight-space-engineering.workers.dev."
    )


def main(argv: Sequence[str] | None = None) -> int:
    """Forwards CLI arguments directly to the native `axiom-gate` executable."""
    raw_args = list(sys.argv[1:] if argv is None else argv)
    try:
        bin_path = resolve_native_gate_binary()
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
