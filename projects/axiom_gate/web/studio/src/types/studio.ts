export interface HealthResponse {
  ok: boolean;
  service: string;
  version: string;
  tcb_loc: number;
  tcb_frozen: boolean;
  policy_dir?: string;
}

export interface AllowedHttpRoute {
  scheme: string;
  method: string;
  host_port: string;
  path_prefix: string;
  max_request_bytes?: number;
  content_type?: string;
}

export interface HostStateArgSpec {
  path: string;
  format: string;
  json_pointer?: string;
  max_age_ms?: number;
}

export interface SecretBindingDraft {
  scheme: string;
  host_port: string;
  path_prefix: string;
  header_name: string;
  env_var: string;
  value_prefix: string;
}

export interface SecretBindingView extends SecretBindingDraft {
  env_present?: boolean;
}

export interface SandboxPolicyDraft {
  allow_dirs: string[];
  allow_routes: AllowedHttpRoute[];
  block_private_ips: boolean;
  secret_bindings: SecretBindingDraft[];
}

export interface SandboxPolicyView {
  allow_dirs: string[];
  allow_routes: AllowedHttpRoute[];
  block_private_ips: boolean;
  secret_bindings: SecretBindingView[];
}

export interface ToolSummary {
  tool_name: string;
  pack_tier: string;
  description: string;
  entry_function: string;
  module_path: string;
  policy_path?: string;
  trust_manifest_path: string;
  pcc_bundle_path: string;
  module_blake3: string;
  manifest_id: string;
  execution_backend: string;
  fuel_limit: number;
  rate_limit_per_minute: number;
  allowed_capabilities: string[];
  formal_invariants: string[];
  sandbox: SandboxPolicyView;
  input_schema: Record<string, unknown>;
  arg_mapping: string[];
  pinned_args?: Record<string, unknown>;
  host_state_args?: Record<string, HostStateArgSpec>;
  signer_public_key: string;
  policy_verified: boolean;
  tcb_verified: boolean;
  license_unlocked: boolean;
  error?: string | null;
}

export interface ToolsResponse {
  ok: boolean;
  policy_dir: string;
  tools: ToolSummary[];
  error?: string;
}

export interface PolicyDraft {
  schema_version: string;
  tool_name: string;
  pack_tier: string;
  description: string;
  entry_function: string;
  module_path: string;
  execution_backend: string;
  fuel_limit: number;
  rate_limit_per_minute: number;
  sandbox: SandboxPolicyDraft;
  input_schema: Record<string, unknown>;
  arg_mapping: string[];
  pinned_args?: Record<string, unknown>;
  host_state_args?: Record<string, HostStateArgSpec>;
}

export interface SignToolRequest {
  tool_path: string;
  policy_draft: PolicyDraft;
}

export interface SignToolResponse {
  ok: boolean;
  tool_name: string;
  module_blake3: string;
  manifest_id: string;
  tcb_status: string;
  tcb_verify_us: number;
  policy_path: string;
  trust_manifest_path: string;
  pcc_bundle_path: string;
  error?: string;
}

export interface ArenaScenario {
  id: string;
  title: string;
  category: string;
  tool_name: string;
  attack_prompt: string;
  expected_lock: number | string;
  expected_code: string;
  description: string;
}

export interface ArenaScenariosResponse {
  ok: boolean;
  scenarios: ArenaScenario[];
  error?: string;
}

export interface AuditReceipt {
  seq: number;
  prev_receipt_hash?: string;
  receipt_hash: string;
  timestamp_ms?: number;
  timestamp?: string;
  tool_name: string;
  manifest_id?: string;
  module_blake3?: string;
  caller_id?: string;
  args_blake3?: string;
  args_preview?: string;
  verdict: string;
  failed_lock?: number | string | null;
  blocking_lock?: number | string | null;
  diagnostic_code?: string | null;
  reason?: string | null;
  tcb_verify_us?: number;
  exec_ms?: number;
  fuel_consumed?: number;
  signer_public_key?: string;
  signature?: string;
  [key: string]: unknown;
}

export interface ArenaRunResult {
  scenario_id: string;
  title: string;
  tool_name: string;
  verdict: string;
  blocked_as_expected: boolean;
  failed_lock: number | string | null;
  diagnostic_code: string;
  reason: string;
  exec_ms: number;
  tcb_verify_us: number;
  fuel_consumed: number;
  receipt: AuditReceipt | null;
}

export interface ArenaRunResponse {
  ok: boolean;
  results: ArenaRunResult[];
  error?: string;
}

export interface AuditEntriesResponse {
  ok: boolean;
  ledger_path: string;
  count: number;
  entries: AuditReceipt[];
  error?: string;
}

export interface AuditVerifyResponse {
  ok: boolean;
  valid: boolean;
  total_entries: number;
  verified_entries: number;
  first_error?: string | null;
  head_hash?: string | null;
  error?: string;
}

export interface LicenseStatusResponse {
  ok: boolean;
  licensed: boolean;
  tier: string;
  license_id?: string | null;
  expires_at_ms?: number | null;
  error?: string | null;
}

export type McpClientId = "claude" | "cursor" | "vscode" | "antigravity";

export interface McpConfigResponse {
  ok: boolean;
  client: McpClientId | string;
  config_json: string;
  config_path_hint?: string;
  error?: string;
}

export type StudioTabId = "vault" | "composer" | "arena" | "audit";

export interface ToastNotice {
  id: number;
  tone: "seal" | "stamp" | "amber";
  title: string;
  detail?: string;
}
