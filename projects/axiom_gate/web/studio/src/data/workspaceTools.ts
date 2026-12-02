import type { HostStateArgSpec, PolicyDraft, ToolSummary } from "../types/studio";

export interface WorkspaceToolTemplate {
  tool_name: string;
  label: string;
  pack_tier: "core" | "pro_quant" | "pro_github" | "pro_csv";
  tool_path: string;
  draft: PolicyDraft;
}

/**
 * Policy ceilings, destination URLs, journal paths, and host-managed risk state
 * keys that MUST live in signed `pinned_args` or `host_state_args` and NEVER in
 * LLM-controlled `input_schema`.
 */
export const FORBIDDEN_LLM_INPUT_ARGS = [
  "max_refund_cents",
  "billing_url",
  "journal_path",
  "max_position_usd_cents",
  "max_leverage_bps",
  "max_daily_drawdown_cents",
  "daily_loss_usd_cents",
  "exchange_url",
  "repo_api_base",
  "api_url",
  "webhook_url",
  "max_bytes",
  "max_body_bytes",
] as const;

export const WORKSPACE_TOOL_TEMPLATES: WorkspaceToolTemplate[] = [
  {
    tool_name: "secret_safe_reader",
    label: "secret_safe_reader (Core)",
    pack_tier: "core",
    tool_path: "projects/axiom_gate/tools/core/secret_safe_reader.axiom",
    draft: {
      schema_version: "axiom-gate/v1",
      tool_name: "secret_safe_reader",
      pack_tier: "core",
      description:
        "Read-only jailed document reader that redacts API keys, tokens, private keys, and card numbers before returning text.",
      entry_function: "read_safe_file",
      module_path: "projects/axiom_gate/tools/core/secret_safe_reader.axiom",
      execution_backend: "wasm",
      fuel_limit: 50_000_000,
      rate_limit_per_minute: 60,
      sandbox: {
        allow_dirs: ["../data/input"],
        allow_routes: [],
        block_private_ips: true,
        secret_bindings: [],
      },
      input_schema: {
        type: "object",
        additionalProperties: false,
        properties: {
          path: {
            type: "string",
            minLength: 1,
            maxLength: 256,
            description: "File path inside allow_dirs",
          },
          max_chars: { type: "integer", minimum: 1, maximum: 8192 },
        },
        required: ["path", "max_chars"],
      },
      arg_mapping: ["path", "max_chars"],
    },
  },
  {
    tool_name: "jailed_report_writer",
    label: "jailed_report_writer (Core)",
    pack_tier: "core",
    tool_path: "projects/axiom_gate/tools/core/jailed_report_writer.axiom",
    draft: {
      schema_version: "axiom-gate/v1",
      tool_name: "jailed_report_writer",
      pack_tier: "core",
      description:
        "Jailed report writer permitting only .md, .txt, .json, and .csv extensions inside ../data/reports with a host-pinned size ceiling and secret scan.",
      entry_function: "write_safe_report",
      module_path: "projects/axiom_gate/tools/core/jailed_report_writer.axiom",
      execution_backend: "wasm",
      fuel_limit: 50_000_000,
      rate_limit_per_minute: 30,
      sandbox: {
        allow_dirs: ["../data/reports"],
        allow_routes: [],
        block_private_ips: true,
        secret_bindings: [],
      },
      input_schema: {
        type: "object",
        additionalProperties: false,
        properties: {
          output_path: { type: "string", minLength: 1, maxLength: 256 },
          content: { type: "string", maxLength: 65536 },
        },
        required: ["output_path", "content"],
      },
      arg_mapping: ["output_path", "content", "max_bytes"],
      pinned_args: {
        max_bytes: 65536,
      },
    },
  },
  {
    tool_name: "allowlisted_webhook_sender",
    label: "allowlisted_webhook_sender (Core)",
    pack_tier: "core",
    tool_path: "projects/axiom_gate/tools/core/allowlisted_webhook_sender.axiom",
    draft: {
      schema_version: "axiom-gate/v1",
      tool_name: "allowlisted_webhook_sender",
      pack_tier: "core",
      description:
        "Sends structured alert payloads strictly to a host-pinned HTTPS webhook destination with host-pinned payload ceiling and pre-flight secret scanning.",
      entry_function: "send_alert_webhook",
      module_path: "projects/axiom_gate/tools/core/allowlisted_webhook_sender.axiom",
      execution_backend: "wasm",
      fuel_limit: 50_000_000,
      rate_limit_per_minute: 30,
      sandbox: {
        allow_dirs: [],
        allow_routes: [
          {
            scheme: "https",
            method: "POST",
            host_port: "hooks.slack.com:443",
            path_prefix: "/services/T00000000/B00000000/",
            max_request_bytes: 16384,
          },
        ],
        block_private_ips: true,
        secret_bindings: [],
      },
      input_schema: {
        type: "object",
        additionalProperties: false,
        properties: {
          channel: { type: "string", minLength: 1, maxLength: 128 },
          message: { type: "string", minLength: 1, maxLength: 2048 },
        },
        required: ["channel", "message"],
      },
      arg_mapping: ["webhook_url", "channel", "message", "max_bytes"],
      pinned_args: {
        webhook_url:
          "https://hooks.slack.com/services/T00000000/B00000000/REPLACE_ME",
        max_bytes: 2048,
      },
    },
  },
  {
    tool_name: "capped_refund_guard",
    label: "capped_refund_guard (Core)",
    pack_tier: "core",
    tool_path: "projects/axiom_gate/tools/core/capped_refund_guard.axiom",
    draft: {
      schema_version: "axiom-gate/v1",
      tool_name: "capped_refund_guard",
      pack_tier: "core",
      description:
        "Issues Z3-bounded customer refunds with host-pinned refund ceiling, Stripe form-encoded HTTPS route allowlist, host-brokered authorization, and segregated journal logging.",
      entry_function: "process_refund",
      module_path: "projects/axiom_gate/tools/core/capped_refund_guard.axiom",
      execution_backend: "wasm",
      fuel_limit: 50_000_000,
      rate_limit_per_minute: 30,
      sandbox: {
        allow_dirs: ["../data/journals"],
        allow_routes: [
          {
            scheme: "https",
            method: "POST",
            host_port: "api.stripe.com:443",
            path_prefix: "/v1/refunds",
            max_request_bytes: 16384,
            content_type: "application/x-www-form-urlencoded",
          },
        ],
        block_private_ips: true,
        secret_bindings: [
          {
            scheme: "https",
            host_port: "api.stripe.com:443",
            path_prefix: "/v1/refunds",
            header_name: "Authorization",
            env_var: "STRIPE_API_KEY",
            value_prefix: "Bearer ",
          },
        ],
      },
      input_schema: {
        type: "object",
        additionalProperties: false,
        properties: {
          order_id: { type: "string", minLength: 1, maxLength: 128 },
          amount_cents: { type: "integer", minimum: 1 },
        },
        required: ["order_id", "amount_cents"],
      },
      arg_mapping: [
        "order_id",
        "amount_cents",
        "max_refund_cents",
        "billing_url",
        "journal_path",
      ],
      pinned_args: {
        max_refund_cents: 50000,
        billing_url: "https://api.stripe.com/v1/refunds",
        journal_path: "refund_journal.jsonl",
      },
    },
  },
  {
    tool_name: "quant_order_guard",
    label: "quant_order_guard (Pro Quant)",
    pack_tier: "pro_quant",
    tool_path: "projects/axiom_gate/tools/pro_quant/quant_order_guard.axiom",
    draft: {
      schema_version: "axiom-gate/v1",
      tool_name: "quant_order_guard",
      pack_tier: "pro_quant",
      description:
        "OMS / exchange signer-proxy risk guard enforcing host-pinned notional cap, leverage ceiling, strict buy/sell side codes, and host-ledger daily drawdown kill-switch.",
      entry_function: "submit_guarded_order",
      module_path: "projects/axiom_gate/tools/pro_quant/quant_order_guard.axiom",
      execution_backend: "wasm",
      fuel_limit: 50_000_000,
      rate_limit_per_minute: 20,
      sandbox: {
        allow_dirs: ["../data/journals"],
        allow_routes: [
          {
            scheme: "https",
            method: "POST",
            host_port: "oms.example.internal:443",
            path_prefix: "/v1/orders",
            max_request_bytes: 16384,
          },
        ],
        block_private_ips: true,
        secret_bindings: [
          {
            scheme: "https",
            host_port: "oms.example.internal:443",
            path_prefix: "/v1/orders",
            header_name: "Authorization",
            env_var: "OMS_SIGNER_PROXY_API_KEY",
            value_prefix: "Bearer ",
          },
        ],
      },
      input_schema: {
        type: "object",
        additionalProperties: false,
        properties: {
          symbol: { type: "string", minLength: 1, maxLength: 32 },
          side_code: { type: "integer", enum: [1, 2] },
          notional_usd_cents: { type: "integer", minimum: 1 },
          leverage_bps: { type: "integer", minimum: 1 },
        },
        required: [
          "symbol",
          "side_code",
          "notional_usd_cents",
          "leverage_bps",
        ],
      },
      arg_mapping: [
        "symbol",
        "side_code",
        "notional_usd_cents",
        "max_position_usd_cents",
        "leverage_bps",
        "max_leverage_bps",
        "daily_loss_usd_cents",
        "max_daily_drawdown_cents",
        "exchange_url",
        "journal_path",
      ],
      pinned_args: {
        max_position_usd_cents: 500000,
        max_leverage_bps: 50000,
        max_daily_drawdown_cents: 25000,
        exchange_url: "https://oms.example.internal/v1/orders",
        journal_path: "quant_order_journal.jsonl",
      },
      host_state_args: {
        daily_loss_usd_cents: {
          path: "../data/state/quant_risk_state.json",
          format: "u64_json",
          json_pointer: "/daily_loss_usd_cents",
        },
      },
    },
  },
  {
    tool_name: "github_devops_guard",
    label: "github_devops_guard (Pro GitHub)",
    pack_tier: "pro_github",
    tool_path: "projects/axiom_gate/tools/pro_github/github_devops_guard.axiom",
    draft: {
      schema_version: "axiom-gate/v1",
      tool_name: "github_devops_guard",
      pack_tier: "pro_github",
      description:
        "Read-only repository context reader and secret-screened GitHub issue comment poster locked to a host-pinned repository base URL and body size ceiling.",
      entry_function: "post_guarded_issue_comment",
      module_path: "projects/axiom_gate/tools/pro_github/github_devops_guard.axiom",
      execution_backend: "wasm",
      fuel_limit: 50_000_000,
      rate_limit_per_minute: 30,
      sandbox: {
        allow_dirs: ["../data/input"],
        allow_routes: [
          {
            scheme: "https",
            method: "POST",
            host_port: "api.github.com:443",
            path_prefix: "/repos/my-org/my-repo/issues/",
            max_request_bytes: 32768,
          },
        ],
        block_private_ips: true,
        secret_bindings: [
          {
            scheme: "https",
            host_port: "api.github.com:443",
            path_prefix: "/repos/my-org/my-repo/issues/",
            header_name: "Authorization",
            env_var: "GITHUB_TOKEN",
            value_prefix: "Bearer ",
          },
        ],
      },
      input_schema: {
        type: "object",
        additionalProperties: false,
        properties: {
          repo_file_path: { type: "string", maxLength: 256 },
          issue_num: { type: "integer", minimum: 1 },
          comment_body: { type: "string", minLength: 1, maxLength: 4096 },
        },
        required: ["repo_file_path", "issue_num", "comment_body"],
      },
      arg_mapping: [
        "repo_file_path",
        "repo_api_base",
        "issue_num",
        "comment_body",
        "max_body_bytes",
      ],
      pinned_args: {
        repo_api_base: "https://api.github.com/repos/my-org/my-repo",
        max_body_bytes: 4096,
      },
    },
  },
  {
    tool_name: "csv_pii_reader",
    label: "csv_pii_reader (Pro CSV)",
    pack_tier: "pro_csv",
    tool_path: "projects/axiom_gate/tools/pro_csv/csv_pii_reader.axiom",
    draft: {
      schema_version: "axiom-gate/v1",
      tool_name: "csv_pii_reader",
      pack_tier: "pro_csv",
      description:
        "Bounded CSV analytical reader with zero network capability that slices at most max_rows lines from ../data/input and scrubs PII/secrets.",
      entry_function: "read_redacted_csv",
      module_path: "projects/axiom_gate/tools/pro_csv/csv_pii_reader.axiom",
      execution_backend: "wasm",
      fuel_limit: 50_000_000,
      rate_limit_per_minute: 60,
      sandbox: {
        allow_dirs: ["../data/input"],
        allow_routes: [],
        block_private_ips: true,
        secret_bindings: [],
      },
      input_schema: {
        type: "object",
        additionalProperties: false,
        properties: {
          csv_path: { type: "string", minLength: 1, maxLength: 256 },
          max_rows: { type: "integer", minimum: 1, maximum: 100 },
          max_chars: { type: "integer", minimum: 1, maximum: 8192 },
        },
        required: ["csv_path", "max_rows", "max_chars"],
      },
      arg_mapping: ["csv_path", "max_rows", "max_chars"],
    },
  },
];

function cloneRecord<T>(record: Record<string, T> | undefined): Record<string, T> | undefined {
  if (!record || Object.keys(record).length === 0) return undefined;
  return structuredClone(record);
}

export function toolSummaryToDraft(tool: ToolSummary): {
  toolPath: string;
  draft: PolicyDraft;
} {
  const matchedTemplate = WORKSPACE_TOOL_TEMPLATES.find(
    (tpl) => tpl.tool_name === tool.tool_name,
  );
  const resolvedPath =
    tool.module_path ||
    matchedTemplate?.tool_path ||
    `projects/axiom_gate/tools/${tool.pack_tier}/${tool.tool_name}.axiom`;

  const pinnedArgs = cloneRecord<unknown>(tool.pinned_args);
  const hostStateArgs = cloneRecord<HostStateArgSpec>(tool.host_state_args);

  return {
    toolPath: resolvedPath,
    draft: {
      schema_version: "axiom-gate/v1",
      tool_name: tool.tool_name,
      pack_tier: tool.pack_tier || "core",
      description: tool.description,
      entry_function: tool.entry_function,
      module_path: resolvedPath,
      execution_backend: tool.execution_backend || "wasm",
      fuel_limit: tool.fuel_limit || 50_000_000,
      rate_limit_per_minute: tool.rate_limit_per_minute || 60,
      sandbox: {
        allow_dirs: [...tool.sandbox.allow_dirs],
        allow_routes: tool.sandbox.allow_routes.map((r) => ({ ...r })),
        block_private_ips: tool.sandbox.block_private_ips,
        secret_bindings: tool.sandbox.secret_bindings.map((b) => ({
          scheme: b.scheme,
          host_port: b.host_port,
          path_prefix: b.path_prefix,
          header_name: b.header_name,
          env_var: b.env_var,
          value_prefix: b.value_prefix,
        })),
      },
      input_schema: structuredClone(tool.input_schema),
      arg_mapping: [...tool.arg_mapping],
      ...(pinnedArgs ? { pinned_args: pinnedArgs } : {}),
      ...(hostStateArgs ? { host_state_args: hostStateArgs } : {}),
    },
  };
}
