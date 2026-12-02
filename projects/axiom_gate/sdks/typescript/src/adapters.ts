import type { AxiomGate, GateCallResult, GateToolSpec, JsonSchemaObject } from "./client.js";

export interface OpenAiFunctionTool {
  type: "function";
  function: {
    name: string;
    description: string;
    parameters: JsonSchemaObject;
    strict: true;
  };
}

export interface VercelAiTool {
  description: string;
  parameters: JsonSchemaObject;
  execute: (args: Record<string, unknown>) => Promise<GateCallResult>;
}

function strictParametersSchema(spec: GateToolSpec): JsonSchemaObject {
  const cloned = JSON.parse(JSON.stringify(spec.inputSchema ?? {})) as JsonSchemaObject;
  if (typeof cloned.type !== "string") {
    cloned.type = "object";
  }
  if (!cloned.properties || typeof cloned.properties !== "object") {
    cloned.properties = {};
  }
  if (!Array.isArray(cloned.required)) {
    cloned.required = Object.keys(cloned.properties as Record<string, unknown>);
  }
  cloned.additionalProperties = false;
  return cloned;
}

/**
 * Exports all signed AXIOM Gate tools as OpenAI Chat Completions / Responses API function tools.
 */
export async function asOpenAiTools(gate: AxiomGate): Promise<OpenAiFunctionTool[]> {
  const specs = await gate.listTools();
  return specs.map((spec) => ({
    type: "function",
    function: {
      name: spec.name,
      description: spec.description,
      parameters: strictParametersSchema(spec),
      strict: true,
    },
  }));
}

/**
 * Dispatches an OpenAI function tool call (`name`, `argumentsJson`) through AXIOM Gate,
 * failing closed with `E0732_GATE_SCHEMA_INVALID` if the JSON payload is malformed.
 */
export async function dispatchOpenAiToolCall(
  gate: AxiomGate,
  name: string,
  argumentsJson: string | Record<string, unknown>,
): Promise<GateCallResult> {
  let args: Record<string, unknown>;
  if (typeof argumentsJson === "string") {
    const trimmed = argumentsJson.trim() || "{}";
    try {
      const parsed: unknown = JSON.parse(trimmed);
      if (!parsed || typeof parsed !== "object" || Array.isArray(parsed)) {
        return {
          ok: false,
          data: null,
          verdict: "BLOCKED",
          failedLock: 4,
          diagnosticCode: "E0732_GATE_SCHEMA_INVALID",
          reason: `Tool '${name}' arguments must decode to a JSON object`,
          execMs: 0,
          tcbVerifyUs: 0,
          receiptHash: null,
          raw: { tool_name: name },
        };
      }
      args = parsed as Record<string, unknown>;
    } catch (err) {
      const message = err instanceof Error ? err.message : String(err);
      return {
        ok: false,
        data: null,
        verdict: "BLOCKED",
        failedLock: 4,
        diagnosticCode: "E0732_GATE_SCHEMA_INVALID",
        reason: `Invalid JSON arguments for tool '${name}': ${message}`,
        execMs: 0,
        tcbVerifyUs: 0,
        receiptHash: null,
        raw: { tool_name: name, error: message },
      };
    }
  } else {
    args = argumentsJson;
  }

  return gate.callTool(name, args);
}

/**
 * Exports all signed AXIOM Gate tools as a Vercel AI SDK compatible tool map
 * (`{ [toolName]: { description, parameters, execute } }`) with zero runtime dependencies.
 */
export async function asVercelAiTools(gate: AxiomGate): Promise<Record<string, VercelAiTool>> {
  const specs = await gate.listTools();
  const tools: Record<string, VercelAiTool> = {};
  for (const spec of specs) {
    tools[spec.name] = {
      description: spec.description,
      parameters: strictParametersSchema(spec),
      execute: async (args: Record<string, unknown>) => gate.callTool(spec.name, args),
    };
  }
  return tools;
}
