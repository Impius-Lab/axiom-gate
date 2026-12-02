"""Persistent stdio MCP client and CLI bridge for AXIOM Gate (Python stdlib only)."""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
import json
import os
from pathlib import Path
import queue
import subprocess
import threading
import time
from typing import Any, Mapping, Sequence

from .cli import GATE_EXE, resolve_native_gate_binary


MCP_PROTOCOL_VERSION = "2024-11-05"
DEFAULT_RPC_TIMEOUT_S = 30.0
CLIENT_VERSION = "0.1.1"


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
    """Resolves the native `axiom-gate` (preferred) or `axiom` binary path deterministically
    without untrusted CWD/ancestor hijacking or shim recursion.

    Resolution order:
      1. Explicit `axiom_bin` argument
      2. `AXIOM_GATE_BIN` / `AXIOM_BIN` environment variable
      3. Local workspace `target/release` ONLY when `AXIOM_GATE_DEV_WORKSPACE=1`
      4. `~/.axiom-gate/bin/axiom-gate(.exe)`
      5. Native executable on `PATH` (skipping Python/npm/shell shims)
    """
    try:
        return resolve_native_gate_binary(
            axiom_bin=axiom_bin,
            search_from=search_from,
            allow_auto_download=False,
        )
    except FileNotFoundError:
        return GATE_EXE


def _normalize_pubkeys(pubkey: str | Sequence[str] | None) -> list[str]:
    if pubkey is None:
        return []
    if isinstance(pubkey, str):
        cleaned = pubkey.strip()
        return [cleaned] if cleaned else []
    return [k.strip() for k in pubkey if isinstance(k, str) and k.strip()]


class AxiomGateClient:
    """Persistent stdio MCP client for AXIOM Gate.

    Use as a context manager (`with AxiomGateClient(...) as gate:`) or call `close()`
    explicitly when finished so the background `axiom-gate mcp-serve` process exits cleanly.
    """

    def __init__(
        self,
        policy_dir: str | os.PathLike[str],
        *,
        axiom_bin: str | os.PathLike[str] | None = None,
        ledger_path: str | os.PathLike[str] | None = None,
        pubkey: str | Sequence[str] | None = None,
        allow_unpinned_dev: bool = False,
        license_token: str | None = None,
        license_pubkey: str | None = None,
        key_path: str | os.PathLike[str] | None = None,
        rpc_timeout_s: float = DEFAULT_RPC_TIMEOUT_S,
        env: Mapping[str, str] | None = None,
    ) -> None:
        if rpc_timeout_s <= 0:
            raise ValueError(f"rpc_timeout_s must be positive, got {rpc_timeout_s!r}")
        self.policy_dir = Path(policy_dir).resolve()
        self.axiom_bin = resolve_axiom_binary(axiom_bin, search_from=self.policy_dir)
        self.ledger_path = Path(ledger_path).resolve() if ledger_path is not None else None
        self.pubkeys = _normalize_pubkeys(pubkey)
        self.allow_unpinned_dev = bool(allow_unpinned_dev)
        self.license_token = (
            license_token.strip() if isinstance(license_token, str) and license_token.strip() else None
        )
        self.license_pubkey = (
            license_pubkey.strip() if isinstance(license_pubkey, str) and license_pubkey.strip() else None
        )
        self.key_path = Path(key_path).resolve() if key_path is not None else None
        self.rpc_timeout_s = float(rpc_timeout_s)
        self._extra_env = dict(env) if env is not None else {}

        self._lock = threading.Lock()
        self._proc: subprocess.Popen[str] | None = None
        self._stdout_queue: queue.Queue[str | None] = queue.Queue()
        self._stdout_thread: threading.Thread | None = None
        self._stderr_tail: deque[str] = deque(maxlen=64)
        self._stderr_thread: threading.Thread | None = None
        self._next_id = 1
        self._closed = False
        self._server_info: dict[str, Any] = {}

    @property
    def pid(self) -> int | None:
        """PID of the active persistent `axiom-gate mcp-serve` subprocess, if running."""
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
        if self.license_token is not None:
            merged["AXIOM_GATE_LICENSE"] = self.license_token
        if self.license_pubkey is not None:
            merged["AXIOM_GATE_LICENSE_PUBKEY"] = self.license_pubkey
        if self.allow_unpinned_dev:
            merged["AXIOM_GATE_ALLOW_UNPINNED_DEV"] = "1"
        return merged

    def _gate_cmd(self, *subargs: str) -> list[str]:
        if _is_standalone_gate_binary(self.axiom_bin):
            return [self.axiom_bin, *subargs]
        return [self.axiom_bin, "gate", *subargs]

    def _build_mcp_serve_args(self) -> list[str]:
        cmd = self._gate_cmd(
            "mcp-serve",
            "--transport=stdio",
            f"--policy-dir={self.policy_dir}",
        )
        if self.ledger_path is not None:
            cmd.append(f"--ledger={self.ledger_path}")
        if self.key_path is not None:
            cmd.append(f"--key={self.key_path}")
        for pk in self.pubkeys:
            cmd.append(f"--pubkey={pk}")
        return cmd

    def _drain_stdout(self, stream: Any, target_queue: queue.Queue[str | None]) -> None:
        try:
            for line in stream:
                target_queue.put(line)
        except Exception:
            pass
        finally:
            target_queue.put(None)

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
        self._stdout_queue = queue.Queue()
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
        if proc.stdout is not None:
            t_out = threading.Thread(
                target=self._drain_stdout,
                args=(proc.stdout, self._stdout_queue),
                daemon=True,
            )
            t_out.start()
            self._stdout_thread = t_out
        if proc.stderr is not None:
            t_err = threading.Thread(target=self._drain_stderr, args=(proc.stderr,), daemon=True)
            t_err.start()
            self._stderr_thread = t_err

        try:
            init_res = self._send_rpc_unlocked(
                "initialize",
                {
                    "protocolVersion": MCP_PROTOCOL_VERSION,
                    "capabilities": {},
                    "clientInfo": {"name": "axiom-gate-python", "version": CLIENT_VERSION},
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

        deadline = time.monotonic() + self.rpc_timeout_s
        while True:
            remaining = deadline - time.monotonic()
            if remaining <= 0:
                self._terminate_process_unlocked()
                raise AxiomGateError(
                    f"AXIOM Gate MCP request '{method}' timed out after {self.rpc_timeout_s:.1f}s{self._stderr_summary()}"
                )
            try:
                raw_line = self._stdout_queue.get(timeout=remaining)
            except queue.Empty:
                self._terminate_process_unlocked()
                raise AxiomGateError(
                    f"AXIOM Gate MCP request '{method}' timed out after {self.rpc_timeout_s:.1f}s{self._stderr_summary()}"
                ) from None

            if raw_line is None or raw_line == "":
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
                self._terminate_process_unlocked()
                raise AxiomGateError(
                    f"Malformed JSON-RPC response from AXIOM Gate: {exc}: {stripped!r}"
                ) from exc

            if not isinstance(msg, dict):
                self._terminate_process_unlocked()
                raise AxiomGateError(
                    f"Unexpected non-object JSON-RPC frame from AXIOM Gate: {stripped!r}"
                )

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
                    input_schema=dict(schema)
                    if isinstance(schema, dict)
                    else {"type": "object", "properties": {}},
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
            f"--ledger={target}",
            "--json",
        )
        for pk in _normalize_pubkeys(pubkey):
            cmd.append(f"--pubkey={pk}")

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
            f"--policy-dir={self.policy_dir}",
            "--json",
        )
        cleaned = scenario_id.strip() if isinstance(scenario_id, str) else ""
        if cleaned and cleaned.lower() != "all":
            cmd.append(f"--scenario={cleaned}")
        target_ledger = Path(ledger_path).resolve() if ledger_path is not None else None
        if target_ledger is not None:
            cmd.append(f"--ledger={target_ledger}")
        if self.key_path is not None and target_ledger is not None:
            cmd.append(f"--key={self.key_path}")
        return self._run_cli_json(cmd, allow_nonzero_json=True)

    def mcp_server_config(self, client: str = "claude") -> dict[str, Any]:
        """Emits ready-to-paste MCP client configuration JSON (`claude|cursor|vscode|antigravity`)."""
        cmd = self._gate_cmd(
            "mcp-config",
            f"--client={client}",
            f"--policy-dir={self.policy_dir}",
            f"--axiom-bin={self.axiom_bin}",
        )
        if self.ledger_path is not None:
            cmd.append(f"--ledger={self.ledger_path}")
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
                timeout=self.rpc_timeout_s,
                env=self._build_env(),
            )
        except subprocess.TimeoutExpired as exc:
            raise AxiomGateError(
                f"AXIOM Gate CLI command timed out after {self.rpc_timeout_s:.1f}s"
            ) from exc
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
        """Terminates the pooled `axiom-gate mcp-serve` subprocess cleanly."""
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
    verdict = str(
        outcome.get("verdict") or meta.get("verdict") or ("ALLOWED" if allowed else "BLOCKED")
    )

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
