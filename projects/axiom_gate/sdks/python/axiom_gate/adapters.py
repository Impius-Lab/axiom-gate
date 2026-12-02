"""Zero-dependency OpenAI, Anthropic, and LangChain adapters for AXIOM Gate."""

from __future__ import annotations

import copy
import json
from typing import Any, Mapping

from .client import AxiomGateClient, GateCallResult, GateToolSpec


def _strict_parameters_schema(spec: GateToolSpec) -> dict[str, Any]:
    schema = copy.deepcopy(spec.input_schema)
    schema.setdefault("type", "object")
    schema.setdefault("properties", {})
    schema.setdefault("required", list(schema["properties"].keys()))
    schema["additionalProperties"] = False
    return schema


def to_openai_tools(gate: AxiomGateClient) -> list[dict[str, Any]]:
    """Exports registered AXIOM Gate tools as OpenAI Chat Completions / Responses function tools."""
    tools: list[dict[str, Any]] = []
    for spec in gate.list_tools():
        tools.append(
            {
                "type": "function",
                "function": {
                    "name": spec.name,
                    "description": spec.description,
                    "parameters": _strict_parameters_schema(spec),
                    "strict": True,
                },
            }
        )
    return tools


def dispatch_openai_tool_call(
    gate: AxiomGateClient,
    name: str,
    arguments_json: str | Mapping[str, Any],
) -> GateCallResult:
    """Executes an OpenAI `tool_call` payload (`name`, `arguments_json`) through AXIOM Gate."""
    if isinstance(arguments_json, Mapping):
        args: dict[str, Any] = dict(arguments_json)
    elif isinstance(arguments_json, str):
        raw_str = arguments_json.strip() or "{}"
        try:
            parsed = json.loads(raw_str)
        except json.JSONDecodeError as exc:
            return GateCallResult(
                ok=False,
                data=None,
                verdict="BLOCKED",
                failed_lock=4,
                diagnostic_code="E0732_GATE_SCHEMA_INVALID",
                reason=f"Invalid JSON arguments for tool '{name}': {exc}",
                exec_ms=0.0,
                tcb_verify_us=0,
                receipt_hash=None,
                raw={"tool_name": name, "error": str(exc)},
            )
        if not isinstance(parsed, dict):
            return GateCallResult(
                ok=False,
                data=None,
                verdict="BLOCKED",
                failed_lock=4,
                diagnostic_code="E0732_GATE_SCHEMA_INVALID",
                reason=f"Tool '{name}' arguments must decode to a JSON object",
                exec_ms=0.0,
                tcb_verify_us=0,
                receipt_hash=None,
                raw={"tool_name": name, "parsed_type": type(parsed).__name__},
            )
        args = parsed
    else:
        return GateCallResult(
            ok=False,
            data=None,
            verdict="BLOCKED",
            failed_lock=4,
            diagnostic_code="E0732_GATE_SCHEMA_INVALID",
            reason=f"Unsupported arguments_json type '{type(arguments_json).__name__}'",
            exec_ms=0.0,
            tcb_verify_us=0,
            receipt_hash=None,
            raw={"tool_name": name},
        )

    return gate.call_tool(name, args)


def to_anthropic_tools(gate: AxiomGateClient) -> list[dict[str, Any]]:
    """Exports registered AXIOM Gate tools in Anthropic Messages API `tools` format."""
    tools: list[dict[str, Any]] = []
    for spec in gate.list_tools():
        tools.append(
            {
                "name": spec.name,
                "description": spec.description,
                "input_schema": _strict_parameters_schema(spec),
            }
        )
    return tools


def dispatch_anthropic_tool_use(
    gate: AxiomGateClient,
    tool_use_block: Mapping[str, Any],
) -> dict[str, Any]:
    """Executes an Anthropic `tool_use` block and returns a compliant `tool_result` content block."""
    tool_use_id = str(tool_use_block.get("id", ""))
    name = str(tool_use_block.get("name", ""))
    tool_input = tool_use_block.get("input", {})
    if not isinstance(tool_input, Mapping):
        result = GateCallResult(
            ok=False,
            data=None,
            verdict="BLOCKED",
            failed_lock=4,
            diagnostic_code="E0732_GATE_SCHEMA_INVALID",
            reason=f"Anthropic tool_use 'input' for '{name}' must be an object",
            exec_ms=0.0,
            tcb_verify_us=0,
            receipt_hash=None,
            raw={"tool_name": name},
        )
    else:
        result = gate.call_tool(name, tool_input)

    return {
        "type": "tool_result",
        "tool_use_id": tool_use_id,
        "is_error": not result.ok,
        "content": result.to_json(),
        "gate_result": result.to_dict(),
    }


class AxiomGateLangChainTool:
    """Lightweight LangChain-compatible callable tool wrapper (`name`/`description`/`args_schema`/`invoke`).

    Requires zero LangChain runtime imports while conforming to LangChain's Runnable/Tool protocol.
    """

    def __init__(self, gate: AxiomGateClient, spec: GateToolSpec) -> None:
        self._gate = gate
        self.name: str = spec.name
        self.description: str = spec.description
        self.args_schema: dict[str, Any] = _strict_parameters_schema(spec)

    def invoke(
        self,
        tool_input: Mapping[str, Any] | str,
        config: Mapping[str, Any] | None = None,
    ) -> dict[str, Any]:
        """Invokes the guarded AXIOM Gate tool and returns a JSON-serializable verdict dictionary."""
        _ = config
        if isinstance(tool_input, str):
            res = dispatch_openai_tool_call(self._gate, self.name, tool_input)
            return res.to_dict()

        if isinstance(tool_input, Mapping):
            # Support LangChain ToolCall envelopes: {"name": ..., "args": {...}, "id": ...}
            if (
                "args" in tool_input
                and isinstance(tool_input["args"], Mapping)
                and "args" not in self.args_schema.get("properties", {})
            ):
                args: Mapping[str, Any] = tool_input["args"]
            else:
                args = tool_input
            return self._gate.call_tool(self.name, args).to_dict()

        return GateCallResult(
            ok=False,
            data=None,
            verdict="BLOCKED",
            failed_lock=4,
            diagnostic_code="E0732_GATE_SCHEMA_INVALID",
            reason=f"Unsupported LangChain tool input type '{type(tool_input).__name__}'",
            exec_ms=0.0,
            tcb_verify_us=0,
            receipt_hash=None,
            raw={"tool_name": self.name},
        ).to_dict()

    def run(self, tool_input: Mapping[str, Any] | str, **kwargs: Any) -> dict[str, Any]:
        """Alias matching LangChain `BaseTool.run`."""
        if isinstance(tool_input, Mapping):
            merged = dict(tool_input)
            merged.update(kwargs)
            return self.invoke(merged)
        return self.invoke(tool_input)

    def __call__(self, **kwargs: Any) -> dict[str, Any]:
        return self.invoke(kwargs)

    def __repr__(self) -> str:
        return f"AxiomGateLangChainTool(name={self.name!r})"


def to_langchain_tools(gate: AxiomGateClient) -> list[AxiomGateLangChainTool]:
    """Exports all registered AXIOM Gate tools as zero-dependency LangChain-compatible wrappers."""
    return [AxiomGateLangChainTool(gate, spec) for spec in gate.list_tools()]
