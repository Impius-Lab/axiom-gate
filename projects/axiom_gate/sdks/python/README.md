# `axiom-gate` Python SDK

Zero-dependency Python SDK and LLM framework adapters (OpenAI, Anthropic, LangChain) for **AXIOM Gate** — the Proof-Carrying AI Agent Tool Firewall.

- **Zero external runtime dependencies**: pure Python 3.10+ standard library.
- **Sub-5ms warm calls**: keeps a persistent `axiom gate mcp-serve --transport stdio` subprocess pooled across calls.
- **Fail-closed 6-lock enforcement**: Ed25519 policy signatures, frozen `axiom-tcb` PCC verification, BLAKE3 source pinning, strict schema + anti-`Cap<...>` spoofing, fuel-metered `wasmi` sandbox, and BLAKE3 + Ed25519 hash-chained audit ledgers.

## Quickstart

```python
from axiom_gate import AxiomGateClient

with AxiomGateClient(
    policy_dir="projects/axiom_gate/policies",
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

with AxiomGateClient("projects/axiom_gate/policies") as gate:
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

with AxiomGateClient("projects/axiom_gate/policies") as gate:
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
```

### LangChain Protocol (Zero LangChain Dependency)

```python
from axiom_gate import AxiomGateClient, to_langchain_tools

with AxiomGateClient("projects/axiom_gate/policies") as gate:
    lc_tools = {t.name: t for t in to_langchain_tools(gate)}
    out = lc_tools["secret_safe_reader"].invoke({"path": "orders_sample.txt", "max_chars": 512})
```

## Running Tests

```bash
python -m pytest projects/axiom_gate/sdks/python/tests -q
```
