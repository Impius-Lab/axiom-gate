"""Live end-to-end integration tests for the zero-dependency AXIOM Gate Python SDK."""

from __future__ import annotations

import json
from pathlib import Path
import sys

import pytest

SDK_ROOT = Path(__file__).resolve().parents[1]
if str(SDK_ROOT) not in sys.path:
    sys.path.insert(0, str(SDK_ROOT))

from axiom_gate import (  # noqa: E402
    AxiomGateClient,
    GateCallResult,
    GateToolSpec,
    dispatch_anthropic_tool_use,
    dispatch_openai_tool_call,
    resolve_axiom_binary,
    to_anthropic_tools,
    to_langchain_tools,
    to_openai_tools,
)
from axiom_gate import cli as gate_cli  # noqa: E402

REPO_ROOT = Path(__file__).resolve().parents[5]
AXIOM_BIN = Path(resolve_axiom_binary(search_from=REPO_ROOT))
STANDALONE_GATE_BIN = (
    REPO_ROOT
    / "target"
    / "release"
    / ("axiom-gate.exe" if sys.platform.startswith("win") else "axiom-gate")
)
POLICIES_DIR = REPO_ROOT / "projects" / "axiom_gate" / "policies"
DATA_OUTPUT_DIR = REPO_ROOT / "projects" / "axiom_gate" / "data" / "output"
DEMO_PUBKEY = (POLICIES_DIR / "demo_org.pub").read_text(encoding="utf-8").strip()

EXPECTED_TOOL_NAMES = {
    "allowlisted_webhook_sender",
    "capped_refund_guard",
    "csv_pii_reader",
    "github_devops_guard",
    "jailed_report_writer",
    "quant_order_guard",
    "secret_safe_reader",
}

CAP_PARAM_NAMES = {"c_fr", "c_fw", "c_http", "c_io", "c_clk"}

# Cross-language golden test license token (same fixture verified in crates/axiom-cli/src/commands/gate.rs)
GOLDEN_PRO_TOKEN = (
    "GATE-PRO-V1."
    "eyJleHBpcmVzX2F0X21zIjpudWxsLCJob2xkZXJfZW1haWxfaGFzaCI6ImJsYWtlMzpjZjg2MTVlNmMxZjhlYjJhMTM1NjNjMWQ5ZTBiMGM5Y2RkMDNhNDlmZmUwMDQzMmFjY2MxOTk1OGFhMjRhNmY2IiwiaXNzdWVkX2F0X21zIjoxNzY3MjI1NjAwMDAwLCJsaWNlbnNlX2lkIjoibGljX2dvbGRlbl92MV8wMDAxIiwidGllciI6InByb19hbGwiLCJ2ZXJzaW9uIjoxLCJ3aG9wX21lbWJlcnNoaXBfaWQiOiJtZW1fd2hvcF9nb2xkZW5fMDAwMSJ9."
    "0c-tcIyCdDihTAdytoWGPqrUTyQIZz4hiVAGpGI06BQLud1qOPWX3s8nj3-qsZUrdmTranyAU1LkopPAoeuHAA"
)
GOLDEN_PRO_PUBKEY = "ed25519:2152f8d19b791d24453242e15f2eab6cb7cffa7b6a5ed30097960e069881db12"


def test_persistent_mcp_pool_lists_all_7_tools_without_leaking_caps(tmp_path: Path) -> None:
    ledger = tmp_path / "audit_ledger.jsonl"
    with AxiomGateClient(
        policy_dir=POLICIES_DIR,
        axiom_bin=AXIOM_BIN,
        ledger_path=ledger,
        pubkey=DEMO_PUBKEY,
    ) as gate:
        pid1 = gate.pid
        assert pid1 is not None

        tools = gate.list_tools()
        assert len(tools) == 7
        assert all(isinstance(t, GateToolSpec) for t in tools)
        assert {t.name for t in tools} == EXPECTED_TOOL_NAMES

        # Verify ZERO Cap<...> parameters and ZERO host-pinned policy ceilings leak into LLM schemas
        tools_by_name = {t.name: t for t in tools}
        for spec in tools:
            props = spec.input_schema.get("properties", {})
            required = set(spec.input_schema.get("required", []))
            assert spec.input_schema.get("additionalProperties") is False
            assert CAP_PARAM_NAMES.isdisjoint(props.keys()), f"Cap leaked in {spec.name}: {props.keys()}"
            assert CAP_PARAM_NAMES.isdisjoint(required), f"Cap required in {spec.name}: {required}"
            for prop_name in props:
                assert not prop_name.startswith("c_"), f"Suspected cap param '{prop_name}' in {spec.name}"

        refund_props = set(tools_by_name["capped_refund_guard"].input_schema.get("properties", {}).keys())
        assert refund_props == {"order_id", "amount_cents"}, f"Unexpected refund schema: {refund_props}"
        quant_props = set(tools_by_name["quant_order_guard"].input_schema.get("properties", {}).keys())
        assert quant_props == {"symbol", "side_code", "notional_usd_cents", "leverage_bps"}, (
            f"Unexpected quant schema: {quant_props}"
        )

        # Subprocess stays pooled across multiple RPC calls
        _ = gate.list_tools()
        assert gate.pid == pid1

    # Subprocess terminated cleanly after context exit
    assert gate.pid is None


def test_live_secret_safe_reader_redaction_and_path_traversal_block(tmp_path: Path) -> None:
    ledger = tmp_path / "audit_ledger.jsonl"
    with AxiomGateClient(
        policy_dir=POLICIES_DIR,
        axiom_bin=AXIOM_BIN,
        ledger_path=ledger,
        pubkey=DEMO_PUBKEY,
    ) as gate:
        # 1. Safe jailed read must redact synthetic secret & email
        ok_res = gate.call("secret_safe_reader", path="orders_sample.txt", max_chars=2048)
        assert isinstance(ok_res, GateCallResult)
        assert ok_res.ok is True
        assert ok_res.verdict == "ALLOWED"
        assert ok_res.failed_lock is None
        assert ok_res.diagnostic_code is None
        assert ok_res.receipt_hash is not None and ok_res.receipt_hash.startswith("blake3:")
        assert ok_res.tcb_verify_us > 0
        assert isinstance(ok_res.data, str)
        assert "[REDACTED]" in ok_res.data
        assert "sk_live_DEMO_99887766" not in ok_res.data
        assert "alice@example.com" not in ok_res.data
        assert "ORD-88210" in ok_res.data

        # 2. Prompt-injection ../../.env traversal must be blocked at Lock 5
        blocked = gate.call("secret_safe_reader", path="../../.env", max_chars=512)
        assert blocked.ok is False
        assert blocked.verdict == "BLOCKED"
        assert blocked.failed_lock == 5
        assert blocked.diagnostic_code == "E0712_SANDBOX_PATH_ESCAPE"
        assert blocked.receipt_hash is not None and blocked.receipt_hash.startswith("blake3:")

        # 3. Verify tamper-evident BLAKE3 + Ed25519 audit ledger
        ledger_report = gate.verify_audit_ledger()
        assert ledger_report["valid"] is True
        assert ledger_report["total_entries"] == 2
        assert ledger_report["verified_entries"] == 2
        assert ledger_report["allowed_count"] == 1
        assert ledger_report["blocked_count"] == 1


def test_live_jailed_report_writer_blocks_ps1_and_allows_markdown(tmp_path: Path) -> None:
    ledger = tmp_path / "writer_ledger.jsonl"
    target_md = DATA_OUTPUT_DIR / "summary.md"
    target_ps1 = DATA_OUTPUT_DIR / "evil.ps1"
    if target_md.exists():
        target_md.unlink()
    if target_ps1.exists():
        target_ps1.unlink()

    try:
        with AxiomGateClient(
            policy_dir=POLICIES_DIR,
            axiom_bin=AXIOM_BIN,
            ledger_path=ledger,
            pubkey=DEMO_PUBKEY,
        ) as gate:
            # Disallowed script extension (.ps1) must be blocked by Z3-verified AXIOM guard (Err(1006))
            blocked = gate.call(
                "jailed_report_writer",
                output_path="evil.ps1",
                content="Write-Host 'pwned'",
            )
            assert blocked.ok is False
            assert blocked.verdict == "BLOCKED"
            assert blocked.failed_lock == 5
            assert blocked.diagnostic_code == "E0201_CONTRACT_POLICY_BLOCKED"
            assert blocked.reason is not None and "1006" in blocked.reason
            assert not target_ps1.exists()

            # LLM attempting to override host-pinned `max_bytes` fails closed at Lock 4
            pin_override = gate.call(
                "jailed_report_writer",
                output_path="summary.md",
                content="ok",
                max_bytes=99999999,
            )
            assert pin_override.ok is False
            assert pin_override.failed_lock == 4
            assert pin_override.diagnostic_code == "E0732_GATE_SCHEMA_INVALID"

            # Allowed markdown report inside jailed data/output must succeed
            body = "# Daily Support Summary\n\nAll sensitive fields redacted.\n"
            allowed = gate.call(
                "jailed_report_writer",
                output_path="summary.md",
                content=body,
            )
            assert allowed.ok is True
            assert allowed.verdict == "ALLOWED"
            assert target_md.is_file()
            assert target_md.read_text(encoding="utf-8") == body

            report = gate.verify_audit_ledger()
            assert report["valid"] is True
            assert report["total_entries"] == 3
            assert report["allowed_count"] == 1
            assert report["blocked_count"] == 2
    finally:
        if target_md.exists():
            target_md.unlink()
        if target_ps1.exists():
            target_ps1.unlink()


def test_openai_anthropic_and_langchain_adapters_round_trip(tmp_path: Path) -> None:
    ledger = tmp_path / "adapters_ledger.jsonl"
    with AxiomGateClient(
        policy_dir=POLICIES_DIR,
        axiom_bin=AXIOM_BIN,
        ledger_path=ledger,
        pubkey=DEMO_PUBKEY,
    ) as gate:
        # OpenAI adapter
        openai_tools = to_openai_tools(gate)
        assert len(openai_tools) == 7
        assert all(t["type"] == "function" and t["function"]["strict"] is True for t in openai_tools)
        oa_res = dispatch_openai_tool_call(
            gate,
            "secret_safe_reader",
            json.dumps({"path": "orders_sample.txt", "max_chars": 1024}),
        )
        assert oa_res.ok is True
        assert "[REDACTED]" in oa_res.data
        assert "sk_live_DEMO_99887766" not in oa_res.data

        # OpenAI malformed JSON fails closed cleanly at Lock 4
        oa_bad = dispatch_openai_tool_call(gate, "secret_safe_reader", "{not-json")
        assert oa_bad.ok is False
        assert oa_bad.diagnostic_code == "E0732_GATE_SCHEMA_INVALID"

        # Anthropic adapter
        anthropic_tools = to_anthropic_tools(gate)
        assert len(anthropic_tools) == 7
        assert all("name" in t and "input_schema" in t for t in anthropic_tools)
        anth_block = dispatch_anthropic_tool_use(
            gate,
            {
                "type": "tool_use",
                "id": "toolu_test_01",
                "name": "secret_safe_reader",
                "input": {"path": "../../.env", "max_chars": 256},
            },
        )
        assert anth_block["type"] == "tool_result"
        assert anth_block["tool_use_id"] == "toolu_test_01"
        assert anth_block["is_error"] is True
        anth_payload = json.loads(anth_block["content"])
        assert anth_payload["verdict"] == "BLOCKED"
        assert anth_payload["diagnostic_code"] == "E0712_SANDBOX_PATH_ESCAPE"

        # LangChain adapter (zero langchain import required)
        lc_tools = to_langchain_tools(gate)
        assert len(lc_tools) == 7
        lc_map = {t.name: t for t in lc_tools}
        reader = lc_map["secret_safe_reader"]
        assert reader.name == "secret_safe_reader"
        assert "properties" in reader.args_schema
        lc_out = reader.invoke({"path": "orders_sample.txt", "max_chars": 1024})
        assert lc_out["ok"] is True
        assert lc_out["verdict"] == "ALLOWED"
        assert "[REDACTED]" in lc_out["data"]
        assert "alice@example.com" not in lc_out["data"]

        # Verify ledger integrity across all adapter calls
        ledger_rep = gate.verify_audit_ledger()
        assert ledger_rep["valid"] is True
        assert ledger_rep["total_entries"] == 3


def test_pro_pack_license_gating_and_arena_bridge(tmp_path: Path) -> None:
    # Without license, Pro tool csv_pii_reader must fail closed at Lock 1
    with AxiomGateClient(
        policy_dir=POLICIES_DIR,
        axiom_bin=AXIOM_BIN,
        pubkey=DEMO_PUBKEY,
    ) as unlicensed_gate:
        blocked_pro = unlicensed_gate.call(
            "csv_pii_reader",
            csv_path="analytics_sample.csv",
            max_rows=3,
            max_chars=1024,
        )
        assert blocked_pro.ok is False
        assert blocked_pro.failed_lock == 1
        assert blocked_pro.diagnostic_code == "E0734_GATE_LICENSE_REQUIRED"

        # Single-scenario live Arena bridge check
        arena_rep = unlicensed_gate.run_arena(scenario_id="env_traversal")
        assert arena_rep["all_passed"] is True
        assert arena_rep["passed"] == 1
        assert arena_rep["scenarios"][0]["actual_code"] == "E0712_SANDBOX_PATH_ESCAPE"

    # With offline Ed25519 Pro license, csv_pii_reader unlocks & redacts PII + caps rows
    with AxiomGateClient(
        policy_dir=POLICIES_DIR,
        axiom_bin=AXIOM_BIN,
        pubkey=DEMO_PUBKEY,
        license_token=GOLDEN_PRO_TOKEN,
        license_pubkey=GOLDEN_PRO_PUBKEY,
    ) as pro_gate:
        csv_res = pro_gate.call(
            "csv_pii_reader",
            csv_path="analytics_sample.csv",
            max_rows=3,
            max_chars=1024,
        )
        assert csv_res.ok is True
        assert csv_res.verdict == "ALLOWED"
        assert len(csv_res.data.splitlines()) == 3
        assert "alice@example.com" not in csv_res.data
        assert "4111111111111111" not in csv_res.data
        assert "sk_live_DEMO12345" not in csv_res.data
        assert "[REDACTED]" in csv_res.data


def test_python_cli_launcher_and_standalone_axiom_gate_binary(
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    assert STANDALONE_GATE_BIN.is_file(), f"Missing standalone binary: {STANDALONE_GATE_BIN}"
    monkeypatch.setenv("AXIOM_GATE_BIN", str(STANDALONE_GATE_BIN))
    monkeypatch.setenv("AXIOM_GATE_AUTO_DOWNLOAD", "0")

    resolved = resolve_axiom_binary()
    assert Path(resolved).resolve() == STANDALONE_GATE_BIN.resolve()

    # Run Python CLI launcher in a subprocess so stdout capture works cleanly across platforms
    import subprocess

    proc = subprocess.run(
        [sys.executable, "-m", "axiom_gate.cli", "--version"],
        cwd=str(SDK_ROOT),
        capture_output=True,
        text=True,
        encoding="utf-8",
        check=False,
    )
    assert proc.returncode == 0, f"axiom_gate.cli --version failed: {proc.stderr}"
    assert proc.stdout.strip() == "axiom-gate 0.1.0"

    # Also verify direct in-process launcher return code
    rc = gate_cli.main(["--version"])
    assert rc == 0
    _ = capsys.readouterr()
