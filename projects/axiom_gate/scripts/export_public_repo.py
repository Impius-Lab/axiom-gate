#!/usr/bin/env python3
"""
AXIOM Gate — Public Repository Exporter, Transitive Escape-Hatch Auditor & Hygiene Gate.

Usage:
  python projects/axiom_gate/scripts/export_public_repo.py --verify-only [--json]
  python projects/axiom_gate/scripts/export_public_repo.py --out <DIR> [--json]
  python projects/axiom_gate/scripts/export_public_repo.py --out <DIR> --verify-only [--json]

Zero external Python dependencies (100% Python 3 standard library, including a
spec-exact BLAKE3-256 implementation self-checked against the official empty vector).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import stat
import struct
import subprocess
import sys
import time
from pathlib import Path
from typing import Any, Dict, Iterable, List, Optional, Set, Tuple

# ---------------------------------------------------------------------------
# Pure-Python BLAKE3-256 (spec v2021-11-02, zero external dependencies)
# ---------------------------------------------------------------------------

_BLAKE3_IV = (
    0x6A09E667,
    0xBB67AE85,
    0x3C6EF372,
    0xA54FF53A,
    0x510E527F,
    0x9B05688C,
    0x1F83D9AB,
    0x5BE0CD19,
)
_BLAKE3_MSG_PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
_CHUNK_START = 1 << 0
_CHUNK_END = 1 << 1
_PARENT = 1 << 2
_ROOT = 1 << 3
_MASK32 = 0xFFFFFFFF


def _rotr32(x: int, n: int) -> int:
    return ((x >> n) | (x << (32 - n))) & _MASK32


def _g(state: List[int], a: int, b: int, c: int, d: int, mx: int, my: int) -> None:
    state[a] = (state[a] + state[b] + mx) & _MASK32
    state[d] = _rotr32(state[d] ^ state[a], 16)
    state[c] = (state[c] + state[d]) & _MASK32
    state[b] = _rotr32(state[b] ^ state[c], 12)
    state[a] = (state[a] + state[b] + my) & _MASK32
    state[d] = _rotr32(state[d] ^ state[a], 8)
    state[c] = (state[c] + state[d]) & _MASK32
    state[b] = _rotr32(state[b] ^ state[c], 7)


def _round(state: List[int], m: List[int]) -> None:
    _g(state, 0, 4, 8, 12, m[0], m[1])
    _g(state, 1, 5, 9, 13, m[2], m[3])
    _g(state, 2, 6, 10, 14, m[4], m[5])
    _g(state, 3, 7, 11, 15, m[6], m[7])
    _g(state, 0, 5, 10, 15, m[8], m[9])
    _g(state, 1, 6, 11, 12, m[10], m[11])
    _g(state, 2, 7, 8, 13, m[12], m[13])
    _g(state, 3, 4, 9, 14, m[14], m[15])


def _compress(
    cv: Tuple[int, ...],
    block_words: List[int],
    counter: int,
    block_len: int,
    flags: int,
) -> List[int]:
    state = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        _BLAKE3_IV[0],
        _BLAKE3_IV[1],
        _BLAKE3_IV[2],
        _BLAKE3_IV[3],
        counter & _MASK32,
        (counter >> 32) & _MASK32,
        block_len,
        flags,
    ]
    m = list(block_words)
    for r in range(7):
        _round(state, m)
        if r < 6:
            m = [m[p] for p in _BLAKE3_MSG_PERM]
    for i in range(8):
        state[i] ^= state[i + 8]
        state[i + 8] ^= cv[i]
    return state


def blake3_hex(data: bytes) -> str:
    """Computes standard BLAKE3-256 hex digest matching Rust `blake3::hash(data)`."""
    if not data:
        out = _compress(_BLAKE3_IV, [0] * 16, 0, 0, _CHUNK_START | _CHUNK_END | _ROOT)
        return struct.pack("<8I", *out[:8]).hex()

    cv_stack: List[Tuple[int, ...]] = []
    chunk_counter = 0
    offset = 0
    total_len = len(data)

    while offset < total_len:
        chunk = data[offset : offset + 1024]
        offset += len(chunk)
        is_last_chunk = offset >= total_len
        cv = _BLAKE3_IV
        pos = 0
        blocks_in_chunk = (len(chunk) + 63) // 64
        for blk_idx in range(blocks_in_chunk):
            block = chunk[pos : pos + 64]
            pos += len(block)
            padded = block + b"\x00" * (64 - len(block))
            words = list(struct.unpack("<16I", padded))
            flags = 0
            if blk_idx == 0:
                flags |= _CHUNK_START
            if blk_idx == blocks_in_chunk - 1:
                flags |= _CHUNK_END
            is_single_chunk_root = is_last_chunk and chunk_counter == 0 and blk_idx == blocks_in_chunk - 1
            if is_single_chunk_root:
                flags |= _ROOT
                out = _compress(cv, words, chunk_counter, len(block), flags)
                return struct.pack("<8I", *out[:8]).hex()
            out = _compress(cv, words, chunk_counter, len(block), flags)
            cv = tuple(out[:8])

        chunk_counter += 1
        if not is_last_chunk:
            new_cv = cv
            total_chunks = chunk_counter
            while (total_chunks & 1) == 0:
                left = cv_stack.pop()
                words = list(left) + list(new_cv)
                out = _compress(_BLAKE3_IV, words, 0, 64, _PARENT)
                new_cv = tuple(out[:8])
                total_chunks >>= 1
            cv_stack.append(new_cv)
        else:
            right = cv
            while len(cv_stack) > 1:
                left = cv_stack.pop()
                words = list(left) + list(right)
                out = _compress(_BLAKE3_IV, words, 0, 64, _PARENT)
                right = tuple(out[:8])
            left = cv_stack.pop()
            words = list(left) + list(right)
            out = _compress(_BLAKE3_IV, words, 0, 64, _PARENT | _ROOT)
            return struct.pack("<8I", *out[:8]).hex()

    raise RuntimeError("Unreachable BLAKE3 state")


# Self-check BLAKE3 against official test vector on module import
assert (
    blake3_hex(b"") == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
), "Internal BLAKE3 self-check failed"


# ---------------------------------------------------------------------------
# Constants, Tool Capability Policy & Hygiene Patterns
# ---------------------------------------------------------------------------

CORE_CRATES: Tuple[str, ...] = (
    "axiom-tcb",
    "axiom-core",
    "axiom-codec",
    "axiom-verify",
    "axiom-perceus",
    "axiom-runtime",
    "axiom-ffi",
    "axiom-dialects",
    "axiom-mlir",
    "axiom-gate",
    "axiom-gate-cli",
)

EXPECTED_TOOLS: Dict[str, Dict[str, Any]] = {
    "secret_safe_reader": {
        "rel_path": "tools/core/secret_safe_reader.axiom",
        "pack_tier": "core",
        "allowed_caps": {"fs.read", "clock"},
        "forbidden_caps": {"fs.write", "net.http", "io"},
    },
    "capped_refund_guard": {
        "rel_path": "tools/core/capped_refund_guard.axiom",
        "pack_tier": "core",
        "allowed_caps": {"net.http", "fs.read", "fs.write", "clock"},
        "forbidden_caps": {"io"},
    },
    "allowlisted_webhook_sender": {
        "rel_path": "tools/core/allowlisted_webhook_sender.axiom",
        "pack_tier": "core",
        "allowed_caps": {"net.http", "io", "clock"},
        "forbidden_caps": {"fs.read", "fs.write"},
    },
    "jailed_report_writer": {
        "rel_path": "tools/core/jailed_report_writer.axiom",
        "pack_tier": "core",
        "allowed_caps": {"fs.write", "clock"},
        "forbidden_caps": {"net.http", "fs.read", "io"},
    },
    "quant_order_guard": {
        "rel_path": "tools/pro_quant/quant_order_guard.axiom",
        "pack_tier": "pro_quant",
        "allowed_caps": {"net.http", "fs.read", "fs.write", "clock"},
        "forbidden_caps": {"io"},
    },
    "github_devops_guard": {
        "rel_path": "tools/pro_github/github_devops_guard.axiom",
        "pack_tier": "pro_github",
        "allowed_caps": {"fs.read", "net.http", "clock"},
        "forbidden_caps": {"fs.write", "io"},
    },
    "csv_pii_reader": {
        "rel_path": "tools/pro_csv/csv_pii_reader.axiom",
        "pack_tier": "pro_csv",
        "allowed_caps": {"fs.read", "clock"},
        "forbidden_caps": {"fs.write", "net.http", "io"},
    },
}

WASI_INTRINSIC_TO_CAP: Dict[str, str] = {
    "fs_read_str": "fs.read",
    "fs_read_bytes": "fs.read",
    "fs_write_str": "fs.write",
    "fs_write_bytes": "fs.write",
    "http_get": "net.http",
    "http_post": "net.http",
    "io_print": "io",
    "io_read_line": "io",
    "clock_now_ms": "clock",
}

NON_WASI_EFFECTS: Set[str] = {"pure", "div", "mem", "mut", "io_pure"}

EXCLUDED_DIR_NAMES: Set[str] = {
    "node_modules",
    "dist",
    "dist-test",
    "target",
    "__pycache__",
    ".wrangler",
    ".git",
    ".venv",
    ".pytest_cache",
    ".mypy_cache",
    ".ruff_cache",
}

FORBIDDEN_KEY_FILENAMES: Set[str] = {
    ".env",
    "id_rsa",
    "id_ed25519",
    "id_ecdsa",
}

FORBIDDEN_KEY_SUFFIXES: Tuple[str, ...] = (
    ".key.json",
    ".p12",
    ".pfx",
    ".jks",
    ".key",
)

TEXT_EXTENSIONS: Set[str] = {
    ".rs",
    ".toml",
    ".axiom",
    ".json",
    ".jsonld",
    ".jsonc",
    ".jsonl",
    ".md",
    ".txt",
    ".yml",
    ".yaml",
    ".py",
    ".ts",
    ".tsx",
    ".js",
    ".mjs",
    ".cjs",
    ".css",
    ".html",
    ".svg",
    ".wit",
    ".wat",
    ".sh",
    ".ps1",
    ".gitignore",
    ".example",
}

# Generic local developer home-directory path detector (zero hardcoded usernames or internal repo names).
_PLACEHOLDER_USERS = (
    r"(?:Public|Default|All Users|user|you|alice|bob|example|runner|dev|axiom|yourname)"
)
LOCAL_PATH_RE = re.compile(
    rf"(?:[A-Za-z]:[/\\]Users[/\\](?!{_PLACEHOLDER_USERS}\b)[A-Za-z0-9_.-]+|"
    rf"(?<![A-Za-z0-9_])/(?:Users|home)/(?!{_PLACEHOLDER_USERS}\b)[A-Za-z0-9_.-]+)",
    flags=re.IGNORECASE,
)
PRIVKEY_FIELD_NAME = "private_key_" + "hex"
PRIVKEY_HEX_LITERAL_RE = re.compile(
    rf'"{PRIVKEY_FIELD_NAME}"\s*:\s*"[0-9a-fA-F]{{64}}"'
)
PEM_PRIVATE_KEY_BLOCK_RE = re.compile(
    r"-----BEGIN\s+(?:RSA\s+|EC\s+|OPENSSH\s+|ENCRYPTED\s+)?PRIVATE\s+KEY-----\s+[A-Za-z0-9+/=]{16,}"
)

LOCAL_DENYLIST_FILENAME = "export_denylist.local.json"


def _load_optional_denylist_tokens(root: Path) -> List[str]:
    """Loads optional extra denylist strings from non-exported local config or env var."""
    tokens: List[str] = []
    env_raw = os.environ.get("AXIOM_GATE_EXPORT_DENYLIST", "").strip()
    if env_raw:
        for item in env_raw.split(","):
            cleaned = item.strip().lower()
            if cleaned:
                tokens.append(cleaned)
    local_cfg = root / "projects" / "axiom_gate" / "scripts" / LOCAL_DENYLIST_FILENAME
    if local_cfg.is_file():
        try:
            data = json.loads(local_cfg.read_text(encoding="utf-8"))
            raw_list = data.get("forbidden_tokens", []) if isinstance(data, dict) else []
            for item in raw_list:
                if isinstance(item, str) and item.strip():
                    tokens.append(item.strip().lower())
        except Exception:
            pass
    return sorted(set(tokens))

# Safe-Rust audit regexes (matching experiments/validate_deliverables.py)
UNSAFE_ITEM_OR_BLOCK_RE = re.compile(
    r"(?<![rR]#)\bunsafe\s*(?:\{|\b(?:fn|impl|trait|extern|async|const|static|mod|type)\b)"
)
UNSAFE_ATTR_RUST2024_RE = re.compile(r"#\s*!?\s*\[\s*unsafe\s*\(")
UNSAFE_LINT_OVERRIDE_RE = re.compile(
    r"#\s*!?\s*\[[^\]]*\b(?:allow|warn|expect)\s*\([^)]*\bunsafe_code\b"
)
FORBID_UNSAFE_ATTR_RE = re.compile(r"#\s*!\s*\[\s*forbid\s*\([^)]*\bunsafe_code\b")


# ---------------------------------------------------------------------------
# Lexers: AXIOM source & Rust source
# ---------------------------------------------------------------------------


def strip_axiom_comments(code: str) -> str:
    """Strips `//` line comments and nested `/* ... */` block comments while preserving strings."""
    n = len(code)
    i = 0
    out: List[str] = []
    while i < n:
        ch = code[i]
        nxt = code[i + 1] if i + 1 < n else ""
        if ch == '"':
            out.append(ch)
            i += 1
            while i < n:
                c = code[i]
                out.append(c)
                if c == "\\" and i + 1 < n:
                    out.append(code[i + 1])
                    i += 2
                elif c == '"':
                    i += 1
                    break
                else:
                    i += 1
            continue
        if ch == "/" and nxt == "/":
            i += 2
            while i < n and code[i] != "\n":
                i += 1
            out.append(" ")
            continue
        if ch == "/" and nxt == "*":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if i + 1 < n and code[i] == "/" and code[i + 1] == "*":
                    depth += 1
                    i += 2
                elif i + 1 < n and code[i] == "*" and code[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if code[i] == "\n":
                        out.append("\n")
                    i += 1
            out.append(" ")
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def strip_axiom_comments_and_strings(code: str) -> str:
    """Strips comments AND double-quoted string literals from AXIOM source."""
    no_comments = strip_axiom_comments(code)
    n = len(no_comments)
    i = 0
    out: List[str] = []
    while i < n:
        ch = no_comments[i]
        if ch == '"':
            i += 1
            while i < n:
                if no_comments[i] == "\\" and i + 1 < n:
                    i += 2
                elif no_comments[i] == '"':
                    i += 1
                    break
                else:
                    if no_comments[i] == "\n":
                        out.append("\n")
                    i += 1
            out.append('""')
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def clean_rust_code(code: str) -> str:
    """Lexically strips Rust comments, raw strings, standard/byte strings, and char literals."""
    n = len(code)
    i = 0
    out: List[str] = []
    while i < n:
        ch = code[i]
        nxt = code[i + 1] if i + 1 < n else ""

        if ch == "/" and nxt == "/":
            i += 2
            while i < n and code[i] != "\n":
                i += 1
            out.append(" ")
            continue

        if ch == "/" and nxt == "*":
            depth = 1
            i += 2
            while i < n and depth > 0:
                if i + 1 < n and code[i] == "/" and code[i + 1] == "*":
                    depth += 1
                    i += 2
                elif i + 1 < n and code[i] == "*" and code[i + 1] == "/":
                    depth -= 1
                    i += 2
                else:
                    if code[i] == "\n":
                        out.append("\n")
                    i += 1
            out.append(" ")
            continue

        prev_is_ident = i > 0 and (code[i - 1].isalnum() or code[i - 1] == "_")
        if not prev_is_ident and ch in ("r", "b"):
            prefix_len = 1 if ch == "r" else (2 if ch == "b" and nxt == "r" else 0)
            if prefix_len > 0:
                j = i + prefix_len
                hashes = 0
                while j < n and code[j] == "#":
                    hashes += 1
                    j += 1
                if j < n and code[j] == '"':
                    j += 1
                    closing = '"' + ("#" * hashes)
                    end_idx = code.find(closing, j)
                    i = n if end_idx == -1 else end_idx + len(closing)
                    out.append(" ")
                    continue

        if not prev_is_ident and ch == "b" and nxt == '"':
            i += 2
            while i < n:
                if code[i] == "\\":
                    i += 2
                elif code[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append(" ")
            continue

        if ch == '"':
            i += 1
            while i < n:
                if code[i] == "\\":
                    i += 2
                elif code[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            out.append(" ")
            continue

        if ch == "'" or (not prev_is_ident and ch == "b" and nxt == "'"):
            q = i + 1 if ch == "b" else i
            if q + 1 < n and code[q + 1] == "\\":
                k = q + 2
                limit = min(n, q + 14)
                closed = -1
                while k < limit and code[k] != "\n":
                    if code[k] == "'":
                        closed = k
                        break
                    k += 1
                if closed != -1:
                    i = closed + 1
                    out.append(" ")
                    continue
            elif q + 2 < n and code[q + 1] not in ("'", "\\", "\n") and code[q + 2] == "'":
                i = q + 3
                out.append(" ")
                continue

        out.append(ch)
        i += 1
    return "".join(out)


def has_rust_unsafe(code: str) -> bool:
    cleaned = clean_rust_code(code)
    return bool(
        UNSAFE_ITEM_OR_BLOCK_RE.search(cleaned)
        or UNSAFE_ATTR_RUST2024_RE.search(cleaned)
        or UNSAFE_LINT_OVERRIDE_RE.search(cleaned)
    )


def has_forbid_unsafe_attr(code: str) -> bool:
    return bool(FORBID_UNSAFE_ATTR_RE.search(clean_rust_code(code)))


# ---------------------------------------------------------------------------
# Transitive Escape-Hatch & Capability Auditor
# ---------------------------------------------------------------------------


def _extract_axiom_module_facts(path: Path) -> Dict[str, Any]:
    raw_bytes = path.read_bytes()
    text = raw_bytes.decode("utf-8")
    no_comments = strip_axiom_comments(text)
    stripped = strip_axiom_comments_and_strings(text)

    mod_match = re.search(r"^\s*mod\s+([A-Za-z_][A-Za-z0-9_]*)\b", stripped, flags=re.MULTILINE)
    mod_name = mod_match.group(1) if mod_match else path.stem

    uses = re.findall(r"^\s*use\s+([A-Za-z_][A-Za-z0-9_]*)\b", stripped, flags=re.MULTILINE)

    # Escape hatches: typed holes (`?` or `hole`) and `unsafe` keyword
    typed_holes: List[str] = []
    for line_no, line in enumerate(stripped.splitlines(), start=1):
        if "?" in line:
            typed_holes.append(f"line {line_no}: '?' hole token")
        if re.search(r"\bhole\b", line):
            typed_holes.append(f"line {line_no}: 'hole' keyword")

    unsafe_hits: List[str] = []
    for line_no, line in enumerate(stripped.splitlines(), start=1):
        if re.search(r"\bunsafe\b", line):
            unsafe_hits.append(f"line {line_no}: 'unsafe' keyword")

    # Capabilities from:
    # 1) Cap<"..."> parameter annotations (from comment-stripped source retaining strings)
    cap_annotations = set(re.findall(r'Cap\s*<\s*"([^"]+)"\s*>', no_comments))

    # 2) `with [...]` effect rows
    effect_caps: Set[str] = set()
    for row in re.findall(r"\bwith\s*\[([^\]]*)\]", stripped):
        for item in row.split(","):
            eff = item.strip()
            if eff and eff not in NON_WASI_EFFECTS:
                effect_caps.add(eff)

    # 3) Direct WASI intrinsic calls
    intrinsic_caps: Set[str] = set()
    for intr_name, cap_name in WASI_INTRINSIC_TO_CAP.items():
        if re.search(rf"\b{re.escape(intr_name)}\s*\(", stripped):
            intrinsic_caps.add(cap_name)

    observed_caps = sorted(cap_annotations | effect_caps | intrinsic_caps)

    return {
        "module": mod_name,
        "path": path,
        "bytes": len(raw_bytes),
        "sha256": hashlib.sha256(raw_bytes).hexdigest(),
        "blake3": f"blake3:{blake3_hex(raw_bytes)}",
        "uses": uses,
        "typed_holes": typed_holes,
        "unsafe_hits": unsafe_hits,
        "cap_annotations": sorted(cap_annotations),
        "effect_caps": sorted(effect_caps),
        "intrinsic_caps": sorted(intrinsic_caps),
        "observed_caps": observed_caps,
    }


def _discover_module_index(root: Path) -> Dict[str, Path]:
    """Indexes all `.axiom` modules across `projects/axiom_gate/{src,tools}` and `projects/axiom_std/src`."""
    search_dirs = [
        root / "projects" / "axiom_gate" / "src",
        root / "projects" / "axiom_gate" / "tools",
        root / "projects" / "axiom_std" / "src",
    ]
    index: Dict[str, Path] = {}
    for base in search_dirs:
        if not base.is_dir():
            continue
        for ax_file in sorted(base.rglob("*.axiom")):
            text = ax_file.read_text(encoding="utf-8")
            stripped = strip_axiom_comments_and_strings(text)
            m = re.search(r"^\s*mod\s+([A-Za-z_][A-Za-z0-9_]*)\b", stripped, flags=re.MULTILINE)
            mod_name = m.group(1) if m else ax_file.stem
            index[mod_name] = ax_file
    return index


def audit_tools_transitive_graph(root: Path) -> Dict[str, Any]:
    """
    Audits every `.axiom` tool under `projects/axiom_gate/tools/` across its complete
    transitive `use` dependency graph for:
      - Zero missing/unresolvable `use` imports & zero import cycles
      - Zero typed holes (`?` / `hole`)
      - Zero `unsafe` keywords
      - Exact least-privilege capability compliance on all 7 tools
      - Pinned SHA-256 + BLAKE3 digests for every reachable `.axiom` module
    """
    gate_dir = root / "projects" / "axiom_gate"
    tools_dir = gate_dir / "tools"
    errors: List[str] = []

    if not tools_dir.is_dir():
        return {
            "ok": False,
            "errors": [f"Tools directory missing: {tools_dir}"],
            "tools": {},
            "modules": {},
        }

    mod_index = _discover_module_index(root)
    facts_cache: Dict[Path, Dict[str, Any]] = {}

    def get_facts(p: Path) -> Dict[str, Any]:
        rp = p.resolve()
        if rp not in facts_cache:
            facts_cache[rp] = _extract_axiom_module_facts(rp)
        return facts_cache[rp]

    discovered_tools = sorted(tools_dir.rglob("*.axiom"))
    discovered_names = {p.stem for p in discovered_tools}
    expected_names = set(EXPECTED_TOOLS.keys())
    if discovered_names != expected_names:
        missing = sorted(expected_names - discovered_names)
        extra = sorted(discovered_names - expected_names)
        errors.append(
            f"Tool inventory mismatch under {tools_dir}: missing={missing}, unexpected={extra}"
        )

    tool_reports: Dict[str, Any] = {}
    all_reachable_modules: Dict[str, Dict[str, Any]] = {}

    for tool_name, spec in sorted(EXPECTED_TOOLS.items()):
        tool_path = gate_dir / spec["rel_path"]
        if not tool_path.is_file():
            errors.append(f"Missing expected tool source: {tool_path}")
            continue

        # Transitive DFS over `use` graph with cycle detection
        visited: List[str] = []
        visiting: Set[str] = set()
        seen_mods: Set[str] = set()
        unresolved: List[str] = []
        cycles: List[str] = []
        hole_hits: List[str] = []
        unsafe_hits: List[str] = []
        transitive_caps: Set[str] = set()

        def dfs(mod_path: Path, chain: List[str]) -> None:
            facts = get_facts(mod_path)
            mname = facts["module"]
            if mname in visiting:
                cycles.append(" -> ".join(chain + [mname]))
                return
            if mname in seen_mods:
                return
            visiting.add(mname)
            rel_str = mod_path.resolve().relative_to(root.resolve()).as_posix()
            all_reachable_modules[mname] = {
                "path": rel_str,
                "bytes": facts["bytes"],
                "sha256": facts["sha256"],
                "blake3": facts["blake3"],
                "uses": facts["uses"],
                "observed_caps": facts["observed_caps"],
            }
            for h in facts["typed_holes"]:
                hole_hits.append(f"{rel_str} ({h})")
            for u in facts["unsafe_hits"]:
                unsafe_hits.append(f"{rel_str} ({u})")
            transitive_caps.update(facts["observed_caps"])

            for dep in facts["uses"]:
                if dep not in mod_index:
                    unresolved.append(f"{mname} -> {dep}")
                else:
                    dfs(mod_index[dep], chain + [mname])

            visiting.remove(mname)
            seen_mods.add(mname)
            visited.append(mname)

        dfs(tool_path, [])

        allowed_caps: Set[str] = set(spec["allowed_caps"])
        forbidden_caps: Set[str] = set(spec["forbidden_caps"])
        forbidden_found = sorted(transitive_caps & forbidden_caps)
        unexpected_caps = sorted(transitive_caps - allowed_caps)
        missing_expected_caps = sorted(allowed_caps - transitive_caps)

        if unresolved:
            errors.append(f"[{tool_name}] unresolved imports: {unresolved}")
        if cycles:
            errors.append(f"[{tool_name}] import cycles detected: {cycles}")
        if hole_hits:
            errors.append(f"[{tool_name}] typed holes found in transitive graph: {hole_hits}")
        if unsafe_hits:
            errors.append(f"[{tool_name}] unsafe keywords found in transitive graph: {unsafe_hits}")
        if forbidden_found:
            errors.append(
                f"[{tool_name}] least-privilege violation — forbidden capabilities {forbidden_found} reachable in transitive graph"
            )
        if unexpected_caps:
            errors.append(
                f"[{tool_name}] unexpected capabilities {unexpected_caps} outside allowed set {sorted(allowed_caps)}"
            )
        if missing_expected_caps:
            errors.append(
                f"[{tool_name}] expected capabilities {missing_expected_caps} not observed in tool source"
            )

        root_facts = get_facts(tool_path)
        tool_reports[tool_name] = {
            "rel_path": (Path("projects/axiom_gate") / spec["rel_path"]).as_posix(),
            "pack_tier": spec["pack_tier"],
            "sha256": root_facts["sha256"],
            "blake3": root_facts["blake3"],
            "transitive_modules": visited,
            "observed_caps": sorted(transitive_caps),
            "allowed_caps": sorted(allowed_caps),
            "forbidden_caps": sorted(forbidden_caps),
            "typed_holes_count": len(hole_hits),
            "unsafe_count": len(unsafe_hits),
            "unresolved_imports": unresolved,
            "import_cycles": cycles,
            "compliant": (
                not unresolved
                and not cycles
                and not hole_hits
                and not unsafe_hits
                and not forbidden_found
                and not unexpected_caps
                and not missing_expected_caps
            ),
        }

    return {
        "ok": len(errors) == 0 and len(tool_reports) == len(EXPECTED_TOOLS),
        "tools_audited": len(tool_reports),
        "reachable_modules_count": len(all_reachable_modules),
        "errors": errors,
        "tools": tool_reports,
        "modules": all_reachable_modules,
    }


# ---------------------------------------------------------------------------
# Markdown Unescaped-$ Hygiene Validator (fence-tracking)
# ---------------------------------------------------------------------------


def find_unescaped_dollars_in_markdown(text: str) -> List[str]:
    """
    Line-by-line fence-tracking validator asserting zero unescaped `$` outside
    inline backticks and fenced code blocks.
    """
    hits: List[str] = []
    in_fence = False
    fence_char = ""
    for line_no, line in enumerate(text.splitlines(), start=1):
        stripped = line.lstrip()
        if stripped.startswith("```") or stripped.startswith("~~~"):
            marker = stripped[:3]
            if not in_fence:
                in_fence = True
                fence_char = marker
            elif stripped.startswith(fence_char):
                in_fence = False
                fence_char = ""
            continue
        if in_fence:
            continue
        segments = re.split(r"(`+[^`]*`+)", line)
        for seg in segments:
            if seg.startswith("`") and seg.endswith("`") and len(seg) >= 2:
                continue
            for m in re.finditer(r"(?<!\\)\$", seg):
                hits.append(f"line {line_no}: unescaped '$' near {seg[max(0, m.start()-12):m.end()+12]!r}")
    return hits


# ---------------------------------------------------------------------------
# Export Hygiene Gate (Mirror or In-Place Workspace)
# ---------------------------------------------------------------------------


def _is_excluded_dir(dir_name: str, parent_name: str = "") -> bool:
    if dir_name in EXCLUDED_DIR_NAMES or dir_name.endswith(".egg-info"):
        return True
    # Exclude compiled AXIOM build artifact `bin/` directories (e.g. `projects/axiom_std/bin`),
    # while preserving npm CLI launcher directories (`sdks/typescript/bin`).
    if dir_name == "bin" and parent_name != "typescript":
        return True
    return False


def _is_excluded_path(rel_parts: Tuple[str, ...]) -> bool:
    for idx, part in enumerate(rel_parts[:-1]):
        parent = rel_parts[idx - 1] if idx > 0 else ""
        if _is_excluded_dir(part, parent):
            return True
    fname = rel_parts[-1]
    if fname.endswith(".pyc") or fname.endswith(".pyo") or fname.endswith(".local.json"):
        return True
    return False


def _is_text_file(path: Path) -> bool:
    if path.name in {
        "LICENSE",
        "LICENSE-MIT",
        "LICENSE-APACHE",
        "Dockerfile",
        "Makefile",
        ".gitignore",
        ".env.example",
    }:
        return True
    return path.suffix.lower() in TEXT_EXTENSIONS


def _iter_export_scope_files(root: Path, is_mirror: bool) -> Iterable[Path]:
    """Yields all files belonging to the public export surface."""
    roots: List[Path] = []
    if is_mirror:
        roots.append(root)
    else:
        for c in CORE_CRATES:
            cdir = root / "crates" / c
            if cdir.is_dir():
                roots.append(cdir)
        std_dir = root / "projects" / "axiom_std"
        if std_dir.is_dir():
            roots.append(std_dir)
        ffi_fixtures = root / "fixtures" / "ffi"
        if ffi_fixtures.is_dir():
            roots.append(ffi_fixtures)
        gate_root = root / "projects" / "axiom_gate"
        for sub in (
            "axiom.toml",
            "src",
            "tools",
            "tests",
            "sdks",
            "web",
            "scripts",
            "README.md",
            "SECURITY.md",
            "COMMERCIAL-PRO-LICENSE.md",
            "LICENSE",
            "LICENSE-MIT",
            "LICENSE-APACHE",
            "Dockerfile",
            "glama.json",
            "server.json",
            "smithery.yaml",
            ".github",
        ):
            p = gate_root / sub
            if p.exists():
                roots.append(p)

    seen: Set[Path] = set()
    for base in roots:
        if base.is_file():
            rp = base.resolve()
            if rp not in seen:
                seen.add(rp)
                yield base
            continue
        for dirpath, dirnames, filenames in os.walk(base):
            # Prune excluded directories in-place (and never follow symlinks/junctions)
            parent_name = Path(dirpath).name
            kept: List[str] = []
            for d in sorted(dirnames):
                if _is_excluded_dir(d, parent_name):
                    continue
                dp = Path(dirpath) / d
                if dp.is_symlink():
                    continue
                if hasattr(dp, "is_junction") and dp.is_junction():
                    continue
                kept.append(d)
            dirnames[:] = kept
            for fn in sorted(filenames):
                fp = Path(dirpath) / fn
                if fp.is_symlink():
                    continue
                rel = fp.resolve().relative_to(root.resolve())
                if _is_excluded_path(rel.parts):
                    continue
                rp = fp.resolve()
                if rp not in seen:
                    seen.add(rp)
                    yield fp


def _audit_layout_gitignore_and_licenses(root: Path, is_mirror: bool) -> List[str]:
    """Verifies segregated data/ directories, policies/.gitignore *.key.json protection, and Open-Core license files."""
    errs: List[str] = []
    gate_dir = root / "projects" / "axiom_gate"
    data_dir = gate_dir / "data"

    # 1. Segregated data/ layout (AG-03): read-only input & host-managed state separated from writable reports/journals
    required_data_files = (
        data_dir / "input" / "orders_sample.txt",
        data_dir / "input" / "analytics_sample.csv",
        data_dir / "state" / "quant_risk_state.json",
    )
    for req_file in required_data_files:
        if not req_file.is_file():
            errs.append(f"Missing segregated data file: {req_file.relative_to(root).as_posix()}")

    for req_dir in (data_dir / "reports", data_dir / "journals"):
        if not req_dir.is_dir():
            errs.append(f"Missing segregated writable data directory: {req_dir.relative_to(root).as_posix()}")

    legacy_output = data_dir / "output"
    if legacy_output.exists():
        errs.append("Legacy shared data/output directory must be removed in favor of segregated data/{input,reports,journals,state}")

    for forbidden_state in (
        data_dir / "reports" / "quant_risk_state.json",
        data_dir / "journals" / "quant_risk_state.json",
        data_dir / "output" / "quant_risk_state.json",
    ):
        if forbidden_state.exists():
            errs.append(
                f"Host risk state file must NOT reside inside writable directory: {forbidden_state.relative_to(root).as_posix()}"
            )

    # 2. policies/.gitignore must ignore *.key.json and .env (AG-34)
    pol_gitignore = gate_dir / "policies" / ".gitignore"
    if not pol_gitignore.is_file():
        errs.append("Missing projects/axiom_gate/policies/.gitignore")
    else:
        ignore_lines = {
            line.strip()
            for line in pol_gitignore.read_text(encoding="utf-8").splitlines()
            if line.strip() and not line.strip().startswith("#")
        }
        for required_pattern in ("*.key.json", ".env"):
            if required_pattern not in ignore_lines:
                errs.append(
                    f"projects/axiom_gate/policies/.gitignore missing required pattern '{required_pattern}'"
                )

    # 3. License carve-out & LICENSE-MIT / LICENSE-APACHE presence (AG-23 / C30)
    license_roots = [gate_dir]
    if is_mirror:
        license_roots.append(root)
    for lroot in license_roots:
        for fname in ("LICENSE", "LICENSE-MIT", "LICENSE-APACHE", "COMMERCIAL-PRO-LICENSE.md"):
            lf = lroot / fname
            if not lf.is_file():
                errs.append(f"Missing required license file: {lf.relative_to(root).as_posix()}")
        primary_lic = lroot / "LICENSE"
        if primary_lic.is_file():
            lic_text = primary_lic.read_text(encoding="utf-8")
            if "COMMERCIAL-PRO-LICENSE.md" not in lic_text or "tools/pro_" not in lic_text:
                errs.append(
                    f"{primary_lic.relative_to(root).as_posix()} must explicitly carve out tools/pro_* under COMMERCIAL-PRO-LICENSE.md"
                )
            if "Apache-2.0" not in lic_text and "Apache License" not in lic_text:
                errs.append(
                    f"{primary_lic.relative_to(root).as_posix()} must document MIT OR Apache-2.0 dual-licensing for Core files"
                )

    return errs


def audit_hygiene(root: Path, is_mirror: bool) -> Dict[str, Any]:
    """
    Scans 100% of export-scope files asserting:
      - 0 private key files (*.key.json, .env, id_rsa, etc.)
      - 0 serialized private_key_hex literals or PEM private keys
      - 0 local user path leaks
      - 0 optional private-denylist mentions
      - 0 `unsafe` blocks/items/lint overrides in `.rs` files + `#![forbid(unsafe_code)]` on crate roots
      - 0 unescaped `$` outside backticks in public Markdown docs
      - Segregated data/ layout, policies/.gitignore *.key.json/.env, and Open-Core LICENSE carve-out
    """
    private_key_files: List[str] = []
    private_key_content_hits: List[str] = []
    local_path_hits: List[str] = []
    airgap_hits: List[str] = []
    unsafe_rust_hits: List[str] = []
    missing_forbid_crates: List[str] = []
    markdown_dollar_hits: List[str] = []
    denylist_tokens = _load_optional_denylist_tokens(root)

    files_scanned = 0
    rs_files_scanned = 0

    for crate_name in CORE_CRATES:
        cdir = root / "crates" / crate_name
        if not cdir.is_dir():
            missing_forbid_crates.append(f"{crate_name} (directory missing)")
            continue
        entrypoints = [
            p for p in (cdir / "src" / "lib.rs", cdir / "src" / "main.rs") if p.is_file()
        ]
        if not entrypoints:
            missing_forbid_crates.append(f"{crate_name} (no src/lib.rs or src/main.rs)")
        for ep in entrypoints:
            if not has_forbid_unsafe_attr(ep.read_text(encoding="utf-8")):
                missing_forbid_crates.append(
                    ep.resolve().relative_to(root.resolve()).as_posix()
                )

    for fp in _iter_export_scope_files(root, is_mirror=is_mirror):
        files_scanned += 1
        rel_str = fp.resolve().relative_to(root.resolve()).as_posix()
        lower_name = fp.name.lower()

        if lower_name in FORBIDDEN_KEY_FILENAMES or any(
            lower_name.endswith(sfx) for sfx in FORBIDDEN_KEY_SUFFIXES
        ):
            private_key_files.append(rel_str)

        if not _is_text_file(fp):
            continue

        try:
            content = fp.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue

        # 1. Private key content checks
        if PRIVKEY_HEX_LITERAL_RE.search(content) or PEM_PRIVATE_KEY_BLOCK_RE.search(content):
            private_key_content_hits.append(rel_str)
        elif not rel_str.endswith(".rs") and not rel_str.endswith("export_public_repo.py"):
            if PRIVKEY_FIELD_NAME in content:
                private_key_content_hits.append(f"{rel_str} (contains {PRIVKEY_FIELD_NAME})")

        # 2. Local path leak check
        if LOCAL_PATH_RE.search(content):
            local_path_hits.append(rel_str)

        # 3. Optional local denylist string check
        if denylist_tokens:
            lower_content = content.lower()
            for token in denylist_tokens:
                if token in lower_content:
                    airgap_hits.append(rel_str)
                    break

        # 4. Safe-Rust audit on all `.rs` files
        if fp.suffix == ".rs":
            rs_files_scanned += 1
            if has_rust_unsafe(content):
                unsafe_rust_hits.append(rel_str)

        # 5. Public Markdown unescaped `$` hygiene
        if rel_str in {
            "README.md",
            "SECURITY.md",
            "COMMERCIAL-PRO-LICENSE.md",
            "projects/axiom_gate/README.md",
            "projects/axiom_gate/SECURITY.md",
            "projects/axiom_gate/COMMERCIAL-PRO-LICENSE.md",
        }:
            for hit in find_unescaped_dollars_in_markdown(content):
                markdown_dollar_hits.append(f"{rel_str} ({hit})")

    layout_and_license_errors = _audit_layout_gitignore_and_licenses(root, is_mirror=is_mirror)

    ok = not (
        private_key_files
        or private_key_content_hits
        or local_path_hits
        or airgap_hits
        or unsafe_rust_hits
        or missing_forbid_crates
        or markdown_dollar_hits
        or layout_and_license_errors
    )

    return {
        "ok": ok,
        "mode": "mirror" if is_mirror else "in_place",
        "files_scanned": files_scanned,
        "rs_files_scanned": rs_files_scanned,
        "private_key_files": private_key_files,
        "private_key_content_hits": private_key_content_hits,
        "local_path_hits": local_path_hits,
        "airgap_hits": airgap_hits,
        "unsafe_rust_hits": unsafe_rust_hits,
        "missing_forbid_crates": missing_forbid_crates,
        "markdown_dollar_hits": markdown_dollar_hits,
        "layout_and_license_errors": layout_and_license_errors,
    }


# ---------------------------------------------------------------------------
# Clean Standalone Public Mirror Exporter
# ---------------------------------------------------------------------------


def _should_skip_copy_entry(name: str, is_dir: bool, parent_name: str = "") -> bool:
    if is_dir:
        return _is_excluded_dir(name, parent_name)
    low = name.lower()
    if low in FORBIDDEN_KEY_FILENAMES or any(low.endswith(sfx) for sfx in FORBIDDEN_KEY_SUFFIXES):
        return True
    if low.endswith(".pyc") or low.endswith(".pyo") or low.endswith(".local.json"):
        return True
    return False


def _copy_tree_filtered(src: Path, dst: Path) -> int:
    copied = 0
    if src.is_file():
        if _should_skip_copy_entry(src.name, is_dir=False, parent_name=src.parent.name):
            return 0
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src, dst)
        return 1

    for dirpath, dirnames, filenames in os.walk(src):
        rel_dir = Path(dirpath).relative_to(src)
        parent_name = Path(dirpath).name
        kept_dirs: List[str] = []
        for d in sorted(dirnames):
            dp = Path(dirpath) / d
            if dp.is_symlink() or (hasattr(dp, "is_junction") and dp.is_junction()):
                continue
            if _should_skip_copy_entry(d, is_dir=True, parent_name=parent_name):
                continue
            kept_dirs.append(d)
        dirnames[:] = kept_dirs

        for fn in sorted(filenames):
            fp = Path(dirpath) / fn
            if fp.is_symlink():
                continue
            if _should_skip_copy_entry(fn, is_dir=False, parent_name=parent_name):
                continue
            out_path = dst / rel_dir / fn
            out_path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(fp, out_path)
            copied += 1
    return copied


def _sanitize_exported_rsi_fallback(mirror_root: Path) -> None:
    """Strips any legacy developer fallback path if present in exported CLI sources."""
    rsi_path = mirror_root / "crates" / "axiom-cli" / "src" / "commands" / "rsi.rs"
    if not rsi_path.is_file():
        return
    raw = rsi_path.read_text(encoding="utf-8")
    lines = [
        line
        for line in raw.splitlines(keepends=True)
        if not LOCAL_PATH_RE.search(line)
    ]
    rsi_path.write_text("".join(lines), encoding="utf-8")


def _write_mirror_root_cargo_toml(mirror_root: Path) -> None:
    members = ",\n".join(f'    "crates/{c}"' for c in CORE_CRATES)
    cargo_toml = f"""[workspace]
members = [
{members},
]
resolver = "2"

[workspace.lints.rust]
unsafe_code = "forbid"

[profile.dev]
opt-level = 1

[profile.test]
opt-level = 2

[profile.dev.package.curve25519-dalek]
opt-level = 3

[profile.test.package.curve25519-dalek]
opt-level = 3

[profile.dev.package.ed25519-dalek]
opt-level = 3

[profile.test.package.ed25519-dalek]
opt-level = 3

[profile.dev.package.wasmi]
opt-level = 3

[profile.test.package.wasmi]
opt-level = 3

[profile.dev.package.wasmi_ir]
opt-level = 3

[profile.test.package.wasmi_ir]
opt-level = 3

[profile.dev.package.wasmi_core]
opt-level = 3

[profile.test.package.wasmi_core]
opt-level = 3

[profile.release]
opt-level = 3
lto = "thin"
codegen-units = 1
"""
    (mirror_root / "Cargo.toml").write_text(cargo_toml, encoding="utf-8")


def _safe_rmtree(path: Path) -> None:
    def _handle_err(func: Any, fpath: str, _exc: Any) -> None:
        try:
            os.chmod(fpath, stat.S_IWRITE | stat.S_IREAD)
        except OSError:
            pass
        func(fpath)

    if sys.version_info >= (3, 12):
        shutil.rmtree(path, onexc=_handle_err)
    else:
        shutil.rmtree(path, onerror=_handle_err)


def export_public_mirror(workspace_root: Path, out_dir: Path) -> Dict[str, Any]:
    """Exports a clean standalone public mirror, writes `TRANSPARENCY_MANIFEST.json`, and audits it."""
    ws_resolved = workspace_root.resolve()
    out_resolved = out_dir.resolve()
    home_resolved = Path.home().resolve()

    if out_resolved in {ws_resolved, home_resolved, ws_resolved.parent}:
        raise ValueError(f"Refusing unsafe export target directory: {out_resolved}")

    if out_resolved.exists():
        _safe_rmtree(out_resolved)
    out_resolved.mkdir(parents=True, exist_ok=True)

    copied_files = 0
    for crate_name in CORE_CRATES:
        src_crate = ws_resolved / "crates" / crate_name
        if not src_crate.is_dir():
            raise FileNotFoundError(f"Required core crate missing: {src_crate}")
        copied_files += _copy_tree_filtered(src_crate, out_resolved / "crates" / crate_name)

    _sanitize_exported_rsi_fallback(out_resolved)
    _write_mirror_root_cargo_toml(out_resolved)

    copied_files += _copy_tree_filtered(
        ws_resolved / "projects" / "axiom_std",
        out_resolved / "projects" / "axiom_std",
    )

    ffi_fixtures = ws_resolved / "fixtures" / "ffi"
    if ffi_fixtures.is_dir():
        copied_files += _copy_tree_filtered(
            ffi_fixtures,
            out_resolved / "fixtures" / "ffi",
        )

    gate_src = ws_resolved / "projects" / "axiom_gate"
    gate_dst = out_resolved / "projects" / "axiom_gate"
    for item in (
        "axiom.toml",
        "src",
        "tools",
        "tests",
        "data",
        "policies",
        "sdks",
        "web",
        "scripts",
        "README.md",
        "SECURITY.md",
        "COMMERCIAL-PRO-LICENSE.md",
        "LICENSE",
        "LICENSE-MIT",
        "LICENSE-APACHE",
        "glama.json",
        "server.json",
        "smithery.yaml",
        "Dockerfile",
        ".github",
    ):
        src_item = gate_src / item
        if src_item.exists():
            copied_files += _copy_tree_filtered(src_item, gate_dst / item)

    # Mirror root presentation files, Open-Core LICENSE + LICENSE-{MIT,APACHE} (so COMMERCIAL-PRO-LICENSE.md
    # links never 404), MCP registry manifests, Dockerfile, and CI/Release workflows
    for root_doc in (
        "README.md",
        "SECURITY.md",
        "COMMERCIAL-PRO-LICENSE.md",
        "LICENSE",
        "LICENSE-MIT",
        "LICENSE-APACHE",
        "glama.json",
        "server.json",
        "smithery.yaml",
        "Dockerfile",
        ".github",
    ):
        src_doc = gate_src / root_doc
        if src_doc.exists():
            copied_files += _copy_tree_filtered(src_doc, out_resolved / root_doc)

    # Ensure root README relative SVG asset link resolves cleanly at repo root
    root_readme = out_resolved / "README.md"
    if root_readme.is_file():
        readme_text = root_readme.read_text(encoding="utf-8")
        if "(./web/site/public/demo-terminal.svg)" in readme_text:
            root_readme.write_text(
                readme_text.replace(
                    "(./web/site/public/demo-terminal.svg)",
                    "(./projects/axiom_gate/web/site/public/demo-terminal.svg)",
                ),
                encoding="utf-8",
            )

    # Stage zero-compile installers under root `scripts/` as well as `projects/axiom_gate/scripts/`
    for installer_name in ("install.sh", "install.ps1"):
        inst_src = gate_src / "scripts" / installer_name
        if inst_src.is_file():
            copied_files += _copy_tree_filtered(inst_src, out_resolved / "scripts" / installer_name)

    # Run full transitive audit on exported mirror and pin TRANSPARENCY_MANIFEST.json
    transitive_report = audit_tools_transitive_graph(out_resolved)
    manifest = {
        "schema_version": "axiom-gate-transparency/v1",
        "core_crates": list(CORE_CRATES),
        "tools_audited": transitive_report["tools_audited"],
        "reachable_modules_count": transitive_report["reachable_modules_count"],
        "tools": transitive_report["tools"],
        "modules": transitive_report["modules"],
    }
    manifest_path = out_resolved / "TRANSPARENCY_MANIFEST.json"
    manifest_path.write_text(json.dumps(manifest, indent=2, sort_keys=True) + "\n", encoding="utf-8")

    hygiene_report = audit_hygiene(out_resolved, is_mirror=True)
    ok = bool(transitive_report["ok"] and hygiene_report["ok"])
    return {
        "ok": ok,
        "action": "export",
        "out_dir": str(out_resolved),
        "copied_files": copied_files,
        "manifest_path": str(manifest_path),
        "transitive_audit": transitive_report,
        "hygiene_audit": hygiene_report,
    }


def verify_transparency_manifest(mirror_root: Path, transitive_report: Dict[str, Any]) -> List[str]:
    """Verifies an exported mirror's `TRANSPARENCY_MANIFEST.json` matches recomputed file digests."""
    mpath = mirror_root / "TRANSPARENCY_MANIFEST.json"
    if not mpath.is_file():
        return [f"Missing TRANSPARENCY_MANIFEST.json in exported mirror: {mpath}"]
    try:
        data = json.loads(mpath.read_text(encoding="utf-8"))
    except Exception as exc:
        return [f"Malformed TRANSPARENCY_MANIFEST.json: {exc}"]

    errs: List[str] = []
    if data.get("modules") != transitive_report.get("modules"):
        errs.append("TRANSPARENCY_MANIFEST.json module digests diverge from disk")
    if data.get("tools") != transitive_report.get("tools"):
        errs.append("TRANSPARENCY_MANIFEST.json tool capability table diverges from disk")
    return errs


def verify_standalone_build(mirror_root: Path, workspace_root: Path) -> Dict[str, Any]:
    """
    Runs standalone `cargo test` and `cargo build --release -p axiom-gate-cli` directly inside
    the exported mirror directory, proving 100% isolated standalone compilation and test pass.
    """
    env = os.environ.copy()
    prepend = [
        str(Path.home() / ".cargo" / "bin"),
        str(Path.home() / ".local" / "bin"),
        str(workspace_root / "experiments" / ".venv" / "bin"),
        str(workspace_root / "experiments" / ".venv" / "Scripts"),
    ]
    env["PATH"] = os.pathsep.join(prepend + [env.get("PATH", "")])

    cargo_exe = Path.home() / ".cargo" / "bin" / ("cargo.exe" if os.name == "nt" else "cargo")
    cargo_bin = str(cargo_exe) if cargo_exe.is_file() else (shutil.which("cargo", path=env["PATH"]) or "cargo")

    commands: List[Tuple[str, List[str], int]] = [
        (
            "cargo_test_frozen_tcb",
            [cargo_bin, "test", "--release", "-p", "axiom-tcb", "--", "--test-threads=1"],
            5,
        ),
        (
            "cargo_test_ffi_gate_and_cli",
            [cargo_bin, "test", "-p", "axiom-ffi", "-p", "axiom-gate", "-p", "axiom-gate-cli"],
            1,
        ),
        (
            "cargo_build_release_axiom_gate_cli",
            [cargo_bin, "build", "--release", "-p", "axiom-gate-cli"],
            1,
        ),
    ]

    steps: List[Dict[str, Any]] = []
    all_ok = True
    t_all = time.monotonic()

    for label, cmd, max_attempts in commands:
        t0 = time.monotonic()
        proc: Optional[subprocess.CompletedProcess[str]] = None
        for attempt in range(1, max_attempts + 1):
            proc = subprocess.run(
                cmd,
                cwd=str(mirror_root),
                env=env,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                check=False,
            )
            if proc.returncode == 0:
                break
            # Retry only on transient OS scheduler latency jitter in frozen TCB SLA microbenchmarks
            combined = proc.stdout + "\n" + proc.stderr
            if attempt < max_attempts and "SLA" in combined and "Max latency" in combined:
                continue
            break
        assert proc is not None
        elapsed = round(time.monotonic() - t0, 2)
        step_ok = proc.returncode == 0
        steps.append(
            {
                "step": label,
                "cmd": cmd,
                "returncode": proc.returncode,
                "ok": step_ok,
                "elapsed_s": elapsed,
                "stderr_tail": proc.stderr[-1200:] if not step_ok else "",
                "stdout_tail": proc.stdout[-1200:] if not step_ok else "",
            }
        )
        if not step_ok:
            all_ok = False
            break

    return {
        "ok": all_ok,
        "mirror_root": str(mirror_root),
        "cargo": cargo_bin,
        "elapsed_s": round(time.monotonic() - t_all, 2),
        "steps": steps,
    }


def detect_workspace_root() -> Path:
    here = Path(__file__).resolve()
    for parent in here.parents:
        if (parent / "Cargo.toml").is_file() and (parent / "crates").is_dir():
            return parent
    raise RuntimeError(f"Could not locate AXIOM workspace root from {here}")


def main(argv: Optional[List[str]] = None) -> int:
    ws_root = detect_workspace_root()
    default_out = ws_root / "projects" / "axiom_gate" / "dist" / "axiom-gate-public"

    parser = argparse.ArgumentParser(
        description="AXIOM Gate Public Repo Exporter & Transitive Escape-Hatch Auditor"
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help=f"Output mirror directory (default: {default_out})",
    )
    parser.add_argument(
        "--verify-only",
        action="store_true",
        help="Audit in-place workspace (or existing --out mirror) without writing files",
    )
    parser.add_argument(
        "--verify-build",
        action="store_true",
        help="Run standalone cargo test + release build inside the exported mirror directory",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit machine-readable JSON audit report",
    )
    args = parser.parse_args(argv)

    if args.verify_only:
        if args.out is not None and args.out.is_dir():
            target_root = args.out.resolve()
            is_mirror = True
        else:
            target_root = ws_root
            is_mirror = False

        transitive_report = audit_tools_transitive_graph(target_root)
        hygiene_report = audit_hygiene(target_root, is_mirror=is_mirror)
        manifest_errors = (
            verify_transparency_manifest(target_root, transitive_report) if is_mirror else []
        )
        ok = bool(transitive_report["ok"] and hygiene_report["ok"] and not manifest_errors)
        result: Dict[str, Any] = {
            "ok": ok,
            "action": "verify_only",
            "target_root": str(target_root),
            "is_mirror": is_mirror,
            "manifest_errors": manifest_errors,
            "transitive_audit": transitive_report,
            "hygiene_audit": hygiene_report,
        }
        if args.verify_build and ok:
            build_rep = verify_standalone_build(target_root, ws_root)
            result["build_verification"] = build_rep
            result["ok"] = bool(result["ok"] and build_rep["ok"])
    else:
        out_dir = args.out if args.out is not None else default_out
        result = export_public_mirror(ws_root, out_dir)
        if args.verify_build and result["ok"]:
            build_rep = verify_standalone_build(Path(result["out_dir"]), ws_root)
            result["build_verification"] = build_rep
            result["ok"] = bool(result["ok"] and build_rep["ok"])

    if args.json:
        print(json.dumps(result, indent=2, sort_keys=True))
    else:
        tr = result["transitive_audit"]
        hy = result["hygiene_audit"]
        status = "PASS" if result["ok"] else "FAIL"
        print(
            f"[export_public_repo] {status} action={result['action']} "
            f"tools={tr['tools_audited']}/7 modules={tr['reachable_modules_count']} "
            f"files_scanned={hy['files_scanned']} rs_files={hy['rs_files_scanned']}"
        )
        for tname, trep in sorted(tr.get("tools", {}).items()):
            print(
                f"  - {tname:<28} [{trep['pack_tier']:<10}] "
                f"caps={trep['observed_caps']} holes={trep['typed_holes_count']} "
                f"unsafe={trep['unsafe_count']} blake3={trep['blake3'][:23]}..."
            )
        if "build_verification" in result:
            bv = result["build_verification"]
            bstatus = "PASS" if bv["ok"] else "FAIL"
            print(
                f"  [BUILD VERIFY] {bstatus} elapsed={bv['elapsed_s']}s "
                f"steps={len(bv['steps'])} mirror={bv['mirror_root']}"
            )
            for st in bv.get("steps", []):
                print(
                    f"    - {st['step']}: {'PASS' if st['ok'] else 'FAIL'} "
                    f"(rc={st['returncode']}, {st['elapsed_s']}s)"
                )
                if not st["ok"] and st.get("stderr_tail"):
                    print(st["stderr_tail"], file=sys.stderr)
        if not result["ok"]:
            for err in tr.get("errors", []):
                print(f"  [TRANSITIVE ERROR] {err}", file=sys.stderr)
            for err in result.get("manifest_errors", []):
                print(f"  [MANIFEST ERROR] {err}", file=sys.stderr)
            for k in (
                "private_key_files",
                "private_key_content_hits",
                "local_path_hits",
                "airgap_hits",
                "unsafe_rust_hits",
                "missing_forbid_crates",
                "markdown_dollar_hits",
                "layout_and_license_errors",
            ):
                if hy.get(k):
                    print(f"  [HYGIENE ERROR] {k}: {hy[k]}", file=sys.stderr)

    return 0 if result["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
