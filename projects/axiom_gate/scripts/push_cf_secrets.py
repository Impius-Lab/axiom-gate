#!/usr/bin/env python3
"""
Clipboard-safe, zero-echo Cloudflare Worker secret pusher for AXIOM Gate.

Safely reads RESEND_API_KEY (re_...) and/or WHOP_WEBHOOK_SECRET (ws_...) via
interactive getpass prompts and pipes them straight into `wrangler secret put`
without ever echoing them to stdout, logs, or chat history.

Run from ANY directory:
  python <REPO_ROOT>/projects/axiom_gate/scripts/push_cf_secrets.py
"""

from __future__ import annotations

import getpass
import subprocess
import sys
from pathlib import Path

SITE_DIR = Path(__file__).resolve().parent.parent / "web" / "site"
WRANGLER_CMD = SITE_DIR / "node_modules" / ".bin" / ("wrangler.cmd" if sys.platform == "win32" else "wrangler")


def _push_secret(name: str, expected_prefix: str) -> bool:
    print(f"\n--- {name} ---")
    print(f"Step 1: Copy your {name} (starts with '{expected_prefix}') to clipboard.")
    print("Step 2: Right-click inside this terminal to paste, then press Enter (leave blank to skip).")
    raw = getpass.getpass(f"Enter {name}: ").strip()
    if not raw:
        print(f"[SKIP] {name} left unchanged.")
        return True
    if not raw.startswith(expected_prefix) or len(raw) < 12:
        print(f"[ERROR] {name} failed format check (expected prefix '{expected_prefix}', len >= 12). Aborted.")
        return False
    proc = subprocess.run(
        [str(WRANGLER_CMD), "secret", "put", name],
        cwd=str(SITE_DIR),
        input=raw + "\n",
        text=True,
        encoding="utf-8",
        errors="replace",
        capture_output=True,
        timeout=60,
    )
    if proc.returncode != 0:
        print(f"[FAIL] wrangler secret put {name} exited {proc.returncode}")
        for line in (proc.stdout + "\n" + proc.stderr).splitlines():
            if raw not in line and line.strip():
                print("  ", line)
        return False
    print(f"[OK] Uploaded encrypted Cloudflare Worker secret '{name}' (len={len(raw)}).")
    return True


def main() -> int:
    if not WRANGLER_CMD.is_file():
        print(f"[ERROR] wrangler CLI not found at {WRANGLER_CMD}", file=sys.stderr)
        return 1
    print("AXIOM Gate Cloudflare Worker Secret Setup (zero-echo mode)")
    print(f"Target Worker directory: {SITE_DIR}")
    ok1 = _push_secret("RESEND_API_KEY", "re_")
    ok2 = _push_secret("WHOP_WEBHOOK_SECRET", "ws_")
    if ok1 and ok2:
        print("\nDone. Verify live worker health with /api/health or wrangler secret list.")
        return 0
    return 1


if __name__ == "__main__":
    raise SystemExit(main())
