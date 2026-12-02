"""Zero-dependency Python SDK for AXIOM Gate (Proof-Carrying AI Agent Tool Firewall)."""

from .adapters import (
    AxiomGateLangChainTool,
    dispatch_anthropic_tool_use,
    dispatch_openai_tool_call,
    to_anthropic_tools,
    to_langchain_tools,
    to_openai_tools,
)
from .client import (
    AxiomGateClient,
    AxiomGateError,
    AxiomGateRpcError,
    GateCallResult,
    GateToolSpec,
    resolve_axiom_binary,
)

__all__ = [
    "AxiomGateClient",
    "AxiomGateError",
    "AxiomGateLangChainTool",
    "AxiomGateRpcError",
    "GateCallResult",
    "GateToolSpec",
    "dispatch_anthropic_tool_use",
    "dispatch_openai_tool_call",
    "resolve_axiom_binary",
    "to_anthropic_tools",
    "to_langchain_tools",
    "to_openai_tools",
]

__version__ = "0.1.1"
