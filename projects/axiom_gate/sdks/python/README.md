# `axiom-gate` Python SDK

Zero-dependency Python SDK and LLM framework adapters (OpenAI, Anthropic, LangChain) for **AXIOM Gate** — the Proof-Carrying AI Agent Tool Firewall.

- **Zero external runtime dependencies**: pure Python 3.10+ standard library.
- **Persistent stdio MCP pool**: keeps a single `axiom-gate mcp-serve --transport stdio` subprocess pooled across calls to avoid per-call startup overhead.
- **Fail-closed 6-lock enforcement**: Ed25519 policy signatures against a pinned keyring (`pubkey`), frozen `axiom-tcb` PCC verification, BLAKE3 source pinning, strict schema + anti-`Cap<...>` spoofing, fuel-metered `wasmi` sandbox, and BLAKE3 + Ed25519 hash-chained audit ledgers.
- **Trusted binary resolution**: resolves `axiom_bin` -> `AXIOM_GATE_BIN` -> `~/.axiom-gate/bin/axiom-gate` -> native `axiom-gate` on `PATH` (skipping shims). Local workspace `target/release` discovery is opt-in via `AXIOM_GATE_DEV_WORKSPACE=1`.

## Installation

Install directly from a local checkout or GitHub (the Python package is currently distributed via source/git rather than PyPI):

```bash
# From a local checkout
pip install ./projects/axiom_gate/sdks/python

# Or directly from GitHub
pip install "git+https://github.com/Impius-Lab/axiom-gate.git#subdirectory=projects/axiom_gate/sdks/python"
```

Install the native `axiom-gate` binary (`macOS arm64/x86_64`, `Linux x86_64`, `Windows x86_64`) via the release installer or set `AXIOM_GATE_BIN`.

## Quickstart

```python
from pathlib import Path
from axiom_gate import AxiomGateClient

demo_pubkey = Path("projects/axiom_gate/policies/demo_org.pub").read_text(encoding="utf-8").strip()

with AxiomGateClient(
    policy_dir="projects/axiom_gate/policies",
    pubkey=demo_pubkey,
    ledger_path="audit_ledger.jsonl",
) as gate:
    tools = gate.list_tools()
    print([t.name for t in tools])

    # Safe read inside jailed data dir — API keys & emails are auto-redacted
    res = gate.call("secret_safe_reader", path="orders_sample.txt", max_chars=2048)
    print(res.ok, res.verdict, res.data)

    # Prompt-injection escape attempt — fail-closed at Lock 5
    blocked = gate.call("secret_safe_reader", path="../../.env", max_chars=256)
    assert not blocked.ok
    assert blocked.diagnostic_code == "E0712_SANDBOX_PATH_ESCAPE"

    # Cryptographic ledger verification
    report = gate.verify_audit_ledger()
    assert report["valid"] is True
```

## Framework Adapters

### OpenAI Chat Completions / Responses API

```python
from axiom_gate import AxiomGateClient, to_openai_tools, dispatch_openai_tool_call

with AxiomGateClient("projects/axiom_gate/policies", pubkey=demo_pubkey) as gate:
    openai_tools = to_openai_tools(gate)
    result = dispatch_openai_tool_call(
        gate,
        name="secret_safe_reader",
        arguments_json='{"path":"orders_sample.txt","max_chars":512}',
    )
    tool_message = {"role": "tool", "tool_call_id": "call_1", "content": result.to_json()}
```

### Anthropic Messages API

```python
from axiom_gate import AxiomGateClient, to_anthropic_tools, dispatch_anthropic_tool_use

with AxiomGateClient("projects/axiom_gate/policies", pubkey=demo_pubkey) as gate:
    anthropic_tools = to_anthropic_tools(gate)
    tool_result_block = dispatch_anthropic_tool_use(
        gate,
        {
            "type": "tool_use",
            "id": "toolu_01",
            "name": "secret_safe_reader",
            "input": {"path": "orders_sample.txt", "max_chars": 512},
        },
    )
    # Compliant Anthropic block keys: {"type", "tool_use_id", "is_error", "content"}
```

### LangChain Protocol (Zero LangChain Dependency)

```python
from axiom_gate import AxiomGateClient, to_langchain_tools

with AxiomGateClient("projects/axiom_gate/policies", pubkey=demo_pubkey) as gate:
    lc_tools = {t.name: t for t in to_langchain_tools(gate)}
    out = lc_tools["secret_safe_reader"].invoke({"path": "orders_sample.txt", "max_chars": 512})
```

## Running Tests

```bash
AXIOM_GATE_DEV_WORKSPACE=1 python -m pytest projects/axiom_gate/sdks/python/tests -q
```
