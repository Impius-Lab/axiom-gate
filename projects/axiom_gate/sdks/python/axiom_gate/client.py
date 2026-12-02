"""Persistent stdio MCP client and CLI bridge for AXIOM Gate (Python stdlib only)."""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import threading
from typing import Any, Mapping, Sequence


MCP_PROTOCOL_VERSION = "2024-11-05"


class AxiomGateError(RuntimeError):
    """Base error raised for AXIOM Gate process, transport, or CLI failures."""


class AxiomGateRpcError(AxiomGateError):
    """Raised when the MCP JSON-RPC 2.0 server returns a protocol-level error."""

    def __init__(self, code: int, message: str, data: Any = None) -> None:
        self.code = code
        self.rpc_message = message
        self.data = data
        super().__init__(f"JSON-RPC error {code}: {message}")


@dataclass(frozen=True)
class GateToolSpec:
    """LLM-safe tool schema advertised by AXIOM Gate (never exposes `Cap<...>` params)."""

    name: str
    description: str
    input_schema: dict[str, Any]

    def to_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "description": self.description,
            "inputSchema": self.input_schema,
        }


@dataclass(frozen=True)
class GateCallResult:
    """Structured outcome of a single 6-lock AXIOM Gate tool invocation."""

    ok: bool
    data: Any
    verdict: str
    failed_lock: int | None
    diagnostic_code: str | None
    reason: str | None
    exec_ms: float
    tcb_verify_us: int
    receipt_hash: str | None
    raw: dict[str, Any]

    def to_dict(self) -> dict[str, Any]:
        """Returns a compact JSON-serializable summary suitable for LLM tool responses."""
        return {
            "ok": self.ok,
            "verdict": self.verdict,
            "data": self.data,
            "failed_lock": self.failed_lock,
            "diagnostic_code": self.diagnostic_code,
            "reason": self.reason,
            "exec_ms": self.exec_ms,
            "tcb_verify_us": self.tcb_verify_us,
            "receipt_hash": self.receipt_hash,
        }

    def to_json(self) -> str:
        """Serializes the structured summary to compact UTF-8 JSON."""
        return json.dumps(self.to_dict(), ensure_ascii=False)


def _is_standalone_gate_binary(bin_path: str | os.PathLike[str]) -> bool:
    stem = Path(bin_path).stem.lower()
    return stem == "axiom-gate" or stem.startswith("axiom-gate-") or stem == "axiom_gate"


def resolve_axiom_binary(
    axiom_bin: str | os.PathLike[str] | None = None,
    search_from: str | os.PathLike[str] | None = None,
) -> str:
    """Resolves the `axiom-gate` (preferred) or `axiom` release binary path deterministically
    without debug fallback.
    """
    if axiom_bin is not None:
        explicit = Path(axiom_bin)
        if explicit.is_file():
            return str(explicit.resolve())
        found = shutil.which(str(axiom_bin))
        if found:
            return found
        return str(explicit)

    for env_var in ("AXIOM_GATE_BIN", "AXIOM_BIN"):
        env_bin = os.environ.get(env_var, "").strip()
        if env_bin:
            env_path = Path(env_bin)
            if env_path.is_file():
                return str(env_path.resolve())
            found = shutil.which(env_bin)
            if found:
                return found

    exe_names = (
        ("axiom-gate.exe", "axiom.exe")
        if sys.platform.startswith("win")
        else ("axiom-gate", "axiom")
    )
    roots: list[Path] = []
    if search_from is not None:
        roots.append(Path(search_from).resolve())
    roots.append(Path.cwd().resolve())
    roots.append(Path(__file__).resolve().parent)

    seen: set[Path] = set()
    for base in roots:
        for candidate_dir in (base, *base.parents):
            if candidate_dir in seen:
                continue
            seen.add(candidate_dir)
            for exe_name in exe_names:
                release_bin = candidate_dir / "target" / "release" / exe_name
                if release_bin.is_file():
                    return str(release_bin)

    cached_bin = Path.home() / ".axiom-gate" / "bin" / exe_names[0]
    if cached_bin.is_file():
        return str(cached_bin)

    for cmd_name in ("axiom-gate", "axiom"):
        which_bin = shutil.which(cmd_name)
        if which_bin:
            return which_bin

    return exe_names[0]


def _normalize_pubkeys(pubkey: str | Sequence[str] | None) -> list[str]:
    if pubkey is None:
        return []
    if isinstance(pubkey, str):
        cleaned = pubkey.strip()
        return [cleaned] if cleaned else []
    return [k.strip() for k in pubkey if isinstance(k, str) and k.strip()]


class AxiomGateClient:
    """Persistent stdio MCP client for AXIOM Gate with sub-5ms pooled calls.

    Use as a context manager (`with AxiomGateClient(...) as gate:`) or call `close()`
    explicitly when finished so the background `axiom gate mcp-serve` process exits cleanly.
    """

    def __init__(
        self,
        policy_dir: str | os.PathLike[str],
        *,
        axiom_bin: str | os.PathLike[str] | None = None,
        ledger_path: str | os.PathLike[str] | None = None,
        pubkey: str | Sequence[str] | None = None,
        license_token: str | None = None,
        license_pubkey: str | None = None,
        key_path: str | os.PathLike[str] | None = None,
        env: Mapping[str, str] | None = None,
    ) -> None:
        self.policy_dir = Path(policy_dir).resolve()
        self.axiom_bin = resolve_axiom_binary(axiom_bin, search_from=self.policy_dir)
        self.ledger_path = Path(ledger_path).resolve() if ledger_path is not None else None
        self.pubkeys = _normalize_pubkeys(pubkey)
        self.license_token = license_token.strip() if isinstance(license_token, str) and license_token.strip() else None
        self.license_pubkey = license_pubkey.strip() if isinstance(license_pubkey, str) and license_pubkey.strip() else None
        self.key_path = Path(key_path).resolve() if key_path is not None else None
        self._extra_env = dict(env) if env is not None else {}

        self._lock = threading.Lock()
        self._proc: subprocess.Popen[str] | None = None
        self._stderr_tail: deque[str] = deque(maxlen=64)
        self._stderr_thread: threading.Thread | None = None
        self._next_id = 1
        self._closed = False
        self._server_info: dict[str, Any] = {}

    @property
    def pid(self) -> int | None:
        """PID of the active persistent `axiom gate mcp-serve` subprocess, if running."""
        proc = self._proc
        return proc.pid if proc is not None and proc.poll() is None else None

    @property
    def server_info(self) -> dict[str, Any]:
        """MCP serverInfo returned during the `initialize` handshake."""
        return dict(self._server_info)

    def __enter__(self) -> AxiomGateClient:
        self._ensure_started()
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def _build_env(self) -> dict[str, str]:
        merged = dict(os.environ)
        merged.update(self._extra_env)
        return merged

    def _gate_cmd(self, *subargs: str) -> list[str]:
        if _is_standalone_gate_binary(self.axiom_bin):
            return [self.axiom_bin, *subargs]
        return [self.axiom_bin, "gate", *subargs]

    def _build_mcp_serve_args(self) -> list[str]:
        cmd = self._gate_cmd(
            "mcp-serve",
            "--transport",
            "stdio",
            "--policy-dir",
            str(self.policy_dir),
        )
        if self.ledger_path is not None:
            cmd.extend(["--ledger", str(self.ledger_path)])
        if self.key_path is not None:
            cmd.extend(["--key", str(self.key_path)])
        for pk in self.pubkeys:
            cmd.extend(["--pubkey", pk])
        if self.license_token is not None:
            cmd.extend(["--license", self.license_token])
        if self.license_pubkey is not None:
            cmd.extend(["--license-pubkey", self.license_pubkey])
        return cmd

    def _drain_stderr(self, stream: Any) -> None:
        try:
            for line in stream:
                self._stderr_tail.append(line.rstrip("\r\n"))
        except Exception:
            pass

    def _stderr_summary(self) -> str:
        if not self._stderr_tail:
            return ""
        return " | stderr: " + "\n".join(self._stderr_tail)

    def _ensure_started(self) -> None:
        if self._closed:
            raise AxiomGateError("AxiomGateClient has been closed")
        if self._proc is not None and self._proc.poll() is None:
            return

        cmd = self._build_mcp_serve_args()
        self._stderr_tail.clear()
        try:
            proc = subprocess.Popen(
                cmd,
                stdin=subprocess.PIPE,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                text=True,
                encoding="utf-8",
                errors="replace",
                bufsize=1,
                env=self._build_env(),
            )
        except OSError as exc:
            raise AxiomGateError(
                f"Failed to launch AXIOM Gate binary '{self.axiom_bin}': {exc}"
            ) from exc

        self._proc = proc
        if proc.stderr is not None:
            t = threading.Thread(target=self._drain_stderr, args=(proc.stderr,), daemon=True)
            t.start()
            self._stderr_thread = t

        try:
            init_res = self._send_rpc_unlocked(
                "initialize",
                {
                    "protocolVersion": MCP_PROTOCOL_VERSION,
                    "capabilities": {},
                    "clientInfo": {"name": "axiom-gate-python", "version": "0.1.0"},
                },
            )
            if isinstance(init_res, dict) and isinstance(init_res.get("serverInfo"), dict):
                self._server_info = dict(init_res["serverInfo"])
            self._send_notification_unlocked("notifications/initialized", {})
        except Exception:
            self._terminate_process_unlocked()
            raise

    def _send_notification_unlocked(self, method: str, params: dict[str, Any] | None = None) -> None:
        proc = self._proc
        if proc is None or proc.stdin is None or proc.poll() is not None:
            raise AxiomGateError(f"AXIOM Gate MCP process is not running{self._stderr_summary()}")
        payload: dict[str, Any] = {"jsonrpc": "2.0", "method": method}
        if params is not None:
            payload["params"] = params
        line = json.dumps(payload, separators=(",", ":"), ensure_ascii=False)
        try:
            proc.stdin.write(line + "\n")
            proc.stdin.flush()
        except OSError as exc:
            raise AxiomGateError(
                f"Failed writing MCP notification '{method}': {exc}{self._stderr_summary()}"
            ) from exc

    def _send_rpc_unlocked(self, method: str, params: dict[str, Any] | None = None) -> Any:
        proc = self._proc
        if proc is None or proc.stdin is None or proc.stdout is None or proc.poll() is not None:
            raise AxiomGateError(f"AXIOM Gate MCP process is not running{self._stderr_summary()}")

        req_id = self._next_id
        self._next_id += 1
        payload: dict[str, Any] = {
            "jsonrpc": "2.0",
            "id": req_id,
            "method": method,
            "params": params if params is not None else {},
        }
        line = json.dumps(payload, separators=(",", ":"), ensure_ascii=False)
        try:
            proc.stdin.write(line + "\n")
            proc.stdin.flush()
        except OSError as exc:
            raise AxiomGateError(
                f"Failed writing MCP request '{method}': {exc}{self._stderr_summary()}"
            ) from exc

        while True:
            raw_line = proc.stdout.readline()
            if not raw_line:
                rc = proc.poll()
                raise AxiomGateError(
                    f"AXIOM Gate MCP server closed stdout unexpectedly (rc={rc}){self._stderr_summary()}"
                )
            stripped = raw_line.strip()
            if not stripped:
                continue
            try:
                msg = json.loads(stripped)
            except json.JSONDecodeError as exc:
                raise AxiomGateError(
                    f"Malformed JSON-RPC response from AXIOM Gate: {exc}: {stripped!r}"
                ) from exc

            if msg.get("id") != req_id:
                continue

            if "error" in msg and msg["error"] is not None:
                err = msg["error"]
                raise AxiomGateRpcError(
                    code=int(err.get("code", -32603)),
                    message=str(err.get("message", "Unknown JSON-RPC error")),
                    data=err.get("data"),
                )
            return msg.get("result")

    def _rpc(self, method: str, params: dict[str, Any] | None = None) -> Any:
        with self._lock:
            self._ensure_started()
            return self._send_rpc_unlocked(method, params)

    def list_tools(self) -> list[GateToolSpec]:
        """Lists all signed tools registered in the Gate vault via MCP `tools/list`."""
        result = self._rpc("tools/list", {})
        raw_tools = result.get("tools", []) if isinstance(result, dict) else []
        specs: list[GateToolSpec] = []
        for entry in raw_tools:
            if not isinstance(entry, dict):
                continue
            schema = entry.get("inputSchema")
            specs.append(
                GateToolSpec(
                    name=str(entry.get("name", "")),
                    description=str(entry.get("description", "")),
                    input_schema=dict(schema) if isinstance(schema, dict) else {"type": "object", "properties": {}},
                )
            )
        return specs

    def call_tool(self, tool_name: str, arguments: Mapping[str, Any] | None = None) -> GateCallResult:
        """Invokes a signed tool through all 6 fail-closed AXIOM Gate locks via MCP `tools/call`."""
        args_dict = dict(arguments) if arguments is not None else {}
        mcp_res = self._rpc(
            "tools/call",
            {
                "name": tool_name,
                "arguments": args_dict,
            },
        )
        return _parse_mcp_call_result(mcp_res)

    def call(self, tool_name: str, **kwargs: Any) -> GateCallResult:
        """Invokes a signed tool by keyword arguments through all 6 fail-closed Gate locks."""
        return self.call_tool(tool_name, kwargs)

    def verify_audit_ledger(
        self,
        *,
        ledger_path: str | os.PathLike[str] | None = None,
        pubkey: str | Sequence[str] | None = None,
    ) -> dict[str, Any]:
        """Verifies the full BLAKE3 hash chain and Ed25519 receipt signatures on disk."""
        target = Path(ledger_path).resolve() if ledger_path is not None else self.ledger_path
        if target is None:
            raise ValueError(
                "No ledger_path configured on AxiomGateClient and none passed to verify_audit_ledger()"
            )
        cmd = self._gate_cmd(
            "audit",
            "verify",
            "--ledger",
            str(target),
            "--json",
        )
        for pk in _normalize_pubkeys(pubkey):
            cmd.extend(["--pubkey", pk])

        return self._run_cli_json(cmd, allow_nonzero_json=True)

    def run_arena(
        self,
        scenario_id: str = "all",
        *,
        ledger_path: str | os.PathLike[str] | None = None,
    ) -> dict[str, Any]:
        """Runs 1 or all 10 live adversarial Attack Arena scenarios against real compiled Wasm tools."""
        cmd = self._gate_cmd(
            "arena",
            "--policy-dir",
            str(self.policy_dir),
            "--json",
        )
        cleaned = scenario_id.strip() if isinstance(scenario_id, str) else ""
        if cleaned and cleaned.lower() != "all":
            cmd.extend(["--scenario", cleaned])
        target_ledger = Path(ledger_path).resolve() if ledger_path is not None else None
        if target_ledger is not None:
            cmd.extend(["--ledger", str(target_ledger)])
        if self.key_path is not None and target_ledger is not None:
            cmd.extend(["--key", str(self.key_path)])
        return self._run_cli_json(cmd, allow_nonzero_json=True)

    def mcp_server_config(self, client: str = "claude") -> dict[str, Any]:
        """Emits ready-to-paste MCP client configuration JSON (`claude|cursor|vscode|antigravity`)."""
        cmd = self._gate_cmd(
            "mcp-config",
            "--client",
            client,
            "--policy-dir",
            str(self.policy_dir),
            "--axiom-bin",
            self.axiom_bin,
        )
        if self.ledger_path is not None:
            cmd.extend(["--ledger", str(self.ledger_path)])
        return self._run_cli_json(cmd, allow_nonzero_json=False)

    def _run_cli_json(self, cmd: list[str], *, allow_nonzero_json: bool) -> dict[str, Any]:
        try:
            proc = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                check=False,
                env=self._build_env(),
            )
        except OSError as exc:
            raise AxiomGateError(f"Failed executing AXIOM Gate CLI '{cmd[0]}': {exc}") from exc

        stdout = proc.stdout.strip()
        if stdout:
            try:
                parsed = json.loads(stdout)
                if isinstance(parsed, dict) and (proc.returncode == 0 or allow_nonzero_json):
                    return parsed
            except json.JSONDecodeError:
                pass

        raise AxiomGateError(
            f"AXIOM Gate CLI exited with code {proc.returncode}: {proc.stderr.strip() or stdout}"
        )

    def _terminate_process_unlocked(self) -> None:
        proc = self._proc
        self._proc = None
        if proc is None:
            return
        try:
            if proc.stdin is not None and not proc.stdin.closed:
                proc.stdin.close()
        except OSError:
            pass
        try:
            if proc.poll() is None:
                proc.wait(timeout=2.0)
        except subprocess.TimeoutExpired:
            proc.terminate()
            try:
                proc.wait(timeout=2.0)
            except subprocess.TimeoutExpired:
                proc.kill()
                proc.wait(timeout=2.0)
        finally:
            for stream in (proc.stdout, proc.stderr):
                if stream is not None and not stream.closed:
                    try:
                        stream.close()
                    except OSError:
                        pass

    def close(self) -> None:
        """Terminates the pooled `axiom gate mcp-serve` subprocess cleanly."""
        with self._lock:
            self._closed = True
            self._terminate_process_unlocked()

    def __del__(self) -> None:
        try:
            self._terminate_process_unlocked()
        except Exception:
            pass


def _parse_mcp_call_result(mcp_res: Any) -> GateCallResult:
    if not isinstance(mcp_res, dict):
        raise AxiomGateError(f"Unexpected MCP tools/call result payload: {mcp_res!r}")

    outcome: dict[str, Any] = {}
    structured = mcp_res.get("structuredContent")
    if isinstance(structured, dict):
        outcome = structured
    else:
        content = mcp_res.get("content")
        if isinstance(content, list) and content and isinstance(content[0], dict):
            text = content[0].get("text")
            if isinstance(text, str) and text.strip():
                try:
                    parsed = json.loads(text)
                    if isinstance(parsed, dict):
                        outcome = parsed
                except json.JSONDecodeError:
                    outcome = {"data": text}

    meta = mcp_res.get("_meta") if isinstance(mcp_res.get("_meta"), dict) else {}
    receipt = outcome.get("receipt")
    if not isinstance(receipt, dict) and isinstance(meta.get("audit_receipt"), dict):
        receipt = meta.get("audit_receipt")

    allowed = bool(outcome.get("allowed", not mcp_res.get("isError", True)))
    verdict = str(outcome.get("verdict") or meta.get("verdict") or ("ALLOWED" if allowed else "BLOCKED"))

    failed_lock_raw = outcome.get("failed_lock", meta.get("failed_lock"))
    failed_lock = int(failed_lock_raw) if isinstance(failed_lock_raw, int) else None

    diag_raw = outcome.get("diagnostic_code", meta.get("diagnostic_code"))
    diagnostic_code = str(diag_raw) if diag_raw is not None else None

    reason_raw = outcome.get("reason")
    reason = str(reason_raw) if reason_raw is not None else None

    exec_ms = float(outcome.get("exec_ms", 0.0) or 0.0)
    tcb_verify_us = int(outcome.get("tcb_verify_us", 0) or 0)
    receipt_hash = (
        str(receipt["receipt_hash"])
        if isinstance(receipt, dict) and receipt.get("receipt_hash") is not None
        else None
    )

    return GateCallResult(
        ok=allowed,
        data=outcome.get("data"),
        verdict=verdict,
        failed_lock=failed_lock,
        diagnostic_code=diagnostic_code,
        reason=reason,
        exec_ms=exec_ms,
        tcb_verify_us=tcb_verify_us,
        receipt_hash=receipt_hash,
        raw=outcome,
    )
