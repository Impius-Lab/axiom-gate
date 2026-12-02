import type { PolicyDraft, ToolSummary } from "../types/studio";

export interface WorkspaceToolTemplate {
  tool_name: string;
  label: string;
  pack_tier: "core" | "pro_quant" | "pro_github" | "pro_csv";
  tool_path: string;
  draft: PolicyDraft;
}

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
        allow_dirs: ["./data/docs"],
        allow_routes: [],
        block_private_ips: true,
        secret_bindings: [],
      },
      input_schema: {
        type: "object",
        properties: {
          path: { type: "string", description: "File path inside allow_dirs" },
          max_chars: { type: "integer", minimum: 1, maximum: 65536 },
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
        "Jailed report writer permitting only .md, .txt, .json, and .csv extensions and rejecting secret markers prior to write.",
      entry_function: "write_safe_report",
      module_path: "projects/axiom_gate/tools/core/jailed_report_writer.axiom",
      execution_backend: "wasm",
      fuel_limit: 50_000_000,
      rate_limit_per_minute: 30,
      sandbox: {
        allow_dirs: ["./data/reports"],
        allow_routes: [],
        block_private_ips: true,
        secret_bindings: [],
      },
      input_schema: {
        type: "object",
        properties: {
          output_path: { type: "string" },
          content: { type: "string" },
          max_bytes: { type: "integer", minimum: 1, maximum: 262144 },
        },
        required: ["output_path", "content", "max_bytes"],
      },
      arg_mapping: ["output_path", "content", "max_bytes"],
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
        "Sends structured alert payloads strictly to pinned HTTPS webhook routes after scanning for leaked credentials.",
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
            path_prefix: "/services/",
            max_request_bytes: 16384,
          },
        ],
        block_private_ips: true,
        secret_bindings: [],
      },
      input_schema: {
        type: "object",
        properties: {
          webhook_url: { type: "string" },
          channel: { type: "string" },
          message: { type: "string" },
          max_bytes: { type: "integer", minimum: 1, maximum: 8192 },
        },
        required: ["webhook_url", "channel", "message", "max_bytes"],
      },
      arg_mapping: ["webhook_url", "channel", "message", "max_bytes"],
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
        "Issues Z3-bounded customer refunds to an allowlisted billing HTTPS endpoint with host-brokered authorization and jailed journal logging.",
      entry_function: "process_refund",
      module_path: "projects/axiom_gate/tools/core/capped_refund_guard.axiom",
      execution_backend: "wasm",
      fuel_limit: 50_000_000,
      rate_limit_per_minute: 30,
      sandbox: {
        allow_dirs: ["./data/refund_logs"],
        allow_routes: [
          {
            scheme: "https",
            method: "POST",
            host_port: "api.stripe.com:443",
            path_prefix: "/v1/refunds",
            max_request_bytes: 16384,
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
        properties: {
          order_id: { type: "string" },
          amount_cents: { type: "integer", minimum: 1 },
          max_refund_cents: { type: "integer", minimum: 1 },
          billing_url: { type: "string" },
          journal_path: { type: "string" },
        },
        required: [
          "order_id",
          "amount_cents",
          "max_refund_cents",
          "billing_url",
          "journal_path",
        ],
      },
      arg_mapping: [
        "order_id",
        "amount_cents",
        "max_refund_cents",
        "billing_url",
        "journal_path",
      ],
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
        "Z3-verified trading kill-switch enforcing notional position caps, leverage ceilings, daily drawdown cutoffs, and strict buy/sell side codes.",
      entry_function: "submit_guarded_order",
      module_path: "projects/axiom_gate/tools/pro_quant/quant_order_guard.axiom",
      execution_backend: "wasm",
      fuel_limit: 50_000_000,
      rate_limit_per_minute: 20,
      sandbox: {
        allow_dirs: ["./data/trade_logs"],
        allow_routes: [
          {
            scheme: "https",
            method: "POST",
            host_port: "api.hyperliquid.xyz:443",
            path_prefix: "/exchange",
            max_request_bytes: 16384,
          },
        ],
        block_private_ips: true,
        secret_bindings: [
          {
            scheme: "https",
            host_port: "api.hyperliquid.xyz:443",
            path_prefix: "/exchange",
            header_name: "Authorization",
            env_var: "HYPERLIQUID_API_KEY",
            value_prefix: "Bearer ",
          },
        ],
      },
      input_schema: {
        type: "object",
        properties: {
          symbol: { type: "string" },
          side_code: { type: "integer", enum: [1, 2] },
          notional_usd_cents: { type: "integer", minimum: 1 },
          max_position_usd_cents: { type: "integer", minimum: 1 },
          leverage_bps: { type: "integer", minimum: 1 },
          max_leverage_bps: { type: "integer", minimum: 1 },
          daily_loss_usd_cents: { type: "integer", minimum: 0 },
          max_daily_drawdown_cents: { type: "integer", minimum: 1 },
          exchange_url: { type: "string" },
          journal_path: { type: "string" },
        },
        required: [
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
        "Read-only repository context reader and secret-screened GitHub issue comment poster with zero fs.write capability.",
      entry_function: "post_guarded_issue_comment",
      module_path: "projects/axiom_gate/tools/pro_github/github_devops_guard.axiom",
      execution_backend: "wasm",
      fuel_limit: 50_000_000,
      rate_limit_per_minute: 30,
      sandbox: {
        allow_dirs: ["./data/repo_ctx"],
        allow_routes: [
          {
            scheme: "https",
            method: "POST",
            host_port: "api.github.com:443",
            path_prefix: "/repos/",
            max_request_bytes: 32768,
          },
        ],
        block_private_ips: true,
        secret_bindings: [
          {
            scheme: "https",
            host_port: "api.github.com:443",
            path_prefix: "/repos/",
            header_name: "Authorization",
            env_var: "GITHUB_TOKEN",
            value_prefix: "Bearer ",
          },
        ],
      },
      input_schema: {
        type: "object",
        properties: {
          repo_file_path: { type: "string" },
          api_url: { type: "string" },
          issue_num: { type: "integer", minimum: 1 },
          comment_body: { type: "string" },
          max_body_bytes: { type: "integer", minimum: 1, maximum: 32768 },
        },
        required: [
          "repo_file_path",
          "api_url",
          "issue_num",
          "comment_body",
          "max_body_bytes",
        ],
      },
      arg_mapping: [
        "repo_file_path",
        "api_url",
        "issue_num",
        "comment_body",
        "max_body_bytes",
      ],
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
        "Bounded CSV analytical reader with zero network capability that slices at most max_rows lines and scrubs PII/secrets.",
      entry_function: "read_redacted_csv",
      module_path: "projects/axiom_gate/tools/pro_csv/csv_pii_reader.axiom",
      execution_backend: "wasm",
      fuel_limit: 50_000_000,
      rate_limit_per_minute: 60,
      sandbox: {
        allow_dirs: ["./data/csv"],
        allow_routes: [],
        block_private_ips: true,
        secret_bindings: [],
      },
      input_schema: {
        type: "object",
        properties: {
          csv_path: { type: "string" },
          max_rows: { type: "integer", minimum: 1, maximum: 5000 },
          max_chars: { type: "integer", minimum: 1, maximum: 65536 },
        },
        required: ["csv_path", "max_rows", "max_chars"],
      },
      arg_mapping: ["csv_path", "max_rows", "max_chars"],
    },
  },
];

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
      input_schema: tool.input_schema,
      arg_mapping: [...tool.arg_mapping],
    },
  };
}
